//! Rule P position-bound puncturable binary GGM tree, fixed-sum WOTS+C (`w in {32, 256}`)
//! one-time votes, atomic durable persistence (`FileDurableStore` / `MemDurableStore`),
//! closed-epoch handover erasure (`b <= kappa + q - n - 1`), and standalone `DoubleSignEvidence`.

use crate::{
    Hash, InstanceId, MemberId, MerklePath, MerkleTree, WitnessError, keccak256, shake256, take,
};
use fips204::ml_dsa_65;
use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
use std::collections::BTreeMap;
#[cfg(unix)]
use std::fs::{self, File, OpenOptions};
use std::io;
#[cfg(unix)]
use std::io::{Read, Write};
use std::marker::PhantomData;
#[cfg(unix)]
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};
use zeroize::Zeroizing;

/// Public key byte length for per-epoch ML-DSA-65 `Cut` keys.
pub const CUT_VK_LEN: usize = ml_dsa_65::PK_LEN;
/// Signature byte length for per-epoch ML-DSA-65 `Cut` signatures.
pub const CUT_SIG_LEN: usize = ml_dsa_65::SIG_LEN;

/// Domain-separated ML-DSA-65 `Cut` public key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutVerifyKey([u8; CUT_VK_LEN]);

impl CutVerifyKey {
    pub fn from_bytes(bytes: [u8; CUT_VK_LEN]) -> Result<Self, WitnessError> {
        ml_dsa_65::PublicKey::try_from_bytes(bytes)
            .map(|_| Self(bytes))
            .map_err(|_| WitnessError::InvalidEncoding)
    }

    pub fn as_bytes(&self) -> &[u8; CUT_VK_LEN] {
        &self.0
    }

    pub fn verify(&self, context: &[u8], digest: &Hash, sig: &[u8]) -> bool {
        let Ok(sig_arr) = <[u8; CUT_SIG_LEN]>::try_from(sig) else {
            return false;
        };
        let Ok(pk) = ml_dsa_65::PublicKey::try_from_bytes(self.0) else {
            return false;
        };
        pk.verify(digest, &sig_arr, context)
    }
}

/// Deterministic per-epoch ML-DSA-65 keypair derivation from a 32-byte seed.
pub fn derive_cut_verify_key(seed: &[u8; 32]) -> CutVerifyKey {
    let (pk, _sk) = ml_dsa_65::KG::keygen_from_seed(seed);
    CutVerifyKey(pk.into_bytes())
}

fn sign_cut_with_seed(seed: &[u8; 32], context: &[u8], digest: &Hash) -> Vec<u8> {
    let (_pk, sk) = ml_dsa_65::KG::keygen_from_seed(seed);
    sk.try_sign_with_seed(&[0u8; 32], digest, context)
        .expect("context length <= 255 bytes")
        .to_vec()
}

// ---------------------------------------------------------------------------
// Durable Storage (Rule P: atomic temp-file + fsync + rename + zero-scrub)
// ---------------------------------------------------------------------------

/// Typed record key mapped bijectively to a filename inside a durable directory.
pub trait RecordName: Copy + Ord + Send + 'static {
    fn record_name(&self) -> String;
    fn parse_name(name: &str) -> Option<Self>;
}

/// Crash-safe key-value record store. `put` and `delete` return `Ok(())` strictly after
/// the update has reached durable storage.
pub trait DurableStore<K: RecordName>: Send {
    fn put(&mut self, key: K, value: &[u8]) -> io::Result<()>;
    fn delete(&mut self, key: K) -> io::Result<()>;
    fn get(&self, key: K) -> io::Result<Option<Vec<u8>>>;
    fn keys(&self) -> io::Result<Vec<K>>;
}

/// Single-record persistence sink passed to [`EpochVoter`] under Rule P.
pub trait DurableSink {
    fn persist(&mut self, state: &[u8]) -> io::Result<()>;
}

/// Adapter binding one record `key` inside a [`DurableStore`] as a [`DurableSink`].
pub struct StoreSink<'a, K: RecordName, S: DurableStore<K> + ?Sized> {
    pub store: &'a mut S,
    pub key: K,
    _marker: PhantomData<K>,
}

impl<'a, K: RecordName, S: DurableStore<K> + ?Sized> StoreSink<'a, K, S> {
    pub fn new(store: &'a mut S, key: K) -> Self {
        Self {
            store,
            key,
            _marker: PhantomData,
        }
    }
}

impl<K: RecordName, S: DurableStore<K> + ?Sized> DurableSink for StoreSink<'_, K, S> {
    fn persist(&mut self, state: &[u8]) -> io::Result<()> {
        self.store.put(self.key, state)
    }
}

/// Exhaustive crash-point runner: executes `scenario(None)` to count total durable writes,
/// then re-executes `scenario(Some(k))` crashing right after write `k` for every `0..=writes`.
pub fn every_crash_point(mut scenario: impl FnMut(Option<u64>) -> u64) -> u64 {
    let writes = scenario(None);
    for k in 0..=writes {
        scenario(Some(k));
    }
    writes + 1
}

struct MemStoreInner<K> {
    records: BTreeMap<K, Vec<u8>>,
    crash_writes: Option<u64>,
    crashed: bool,
    fail: bool,
    puts: u64,
}

impl<K> Default for MemStoreInner<K> {
    fn default() -> Self {
        Self {
            records: BTreeMap::new(),
            crash_writes: None,
            crashed: false,
            fail: false,
            puts: 0,
        }
    }
}

/// Shared in-memory [`DurableStore`] supporting deterministic fault and crash injection.
pub struct MemDurableStore<K>(Arc<Mutex<MemStoreInner<K>>>);

impl<K> Clone for MemDurableStore<K> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<K: RecordName> Default for MemDurableStore<K> {
    fn default() -> Self {
        Self(Arc::new(Mutex::new(MemStoreInner::default())))
    }
}

impl<K: RecordName> MemDurableStore<K> {
    pub fn new() -> Self {
        Self::default()
    }

    fn lock(&self) -> MutexGuard<'_, MemStoreInner<K>> {
        self.0.lock().expect("MemDurableStore mutex not poisoned")
    }

    pub fn snapshot(&self) -> Self {
        let copy = MemStoreInner {
            records: self.lock().records.clone(),
            ..Default::default()
        };
        Self(Arc::new(Mutex::new(copy)))
    }

    /// Arm the store to crash after `writes` additional `put`/`delete` calls (`0` crashes before next write).
    pub fn crash_after_writes(&self, writes: u64) {
        let mut inner = self.lock();
        inner.crashed = writes == 0;
        inner.crash_writes = (writes > 0).then_some(writes);
    }

    pub fn crashed(&self) -> bool {
        self.lock().crashed
    }

    pub fn revive(&self) {
        let mut inner = self.lock();
        inner.crashed = false;
        inner.crash_writes = None;
        inner.fail = false;
    }

    pub fn fail_writes(&self) {
        self.lock().fail = true;
    }

    pub fn puts(&self) -> u64 {
        self.lock().puts
    }

    fn mutate(&self, op: impl FnOnce(&mut BTreeMap<K, Vec<u8>>)) -> io::Result<()> {
        let mut inner = self.lock();
        if inner.fail || inner.crashed {
            return Err(io::Error::other("durable store unavailable or crashed"));
        }
        op(&mut inner.records);
        inner.puts += 1;
        let next = inner.crash_writes.map(|n| n - 1);
        inner.crash_writes = next.filter(|&n| n > 0);
        if next == Some(0) {
            inner.crashed = true;
        }
        Ok(())
    }
}

impl<K: RecordName> DurableStore<K> for MemDurableStore<K> {
    fn put(&mut self, key: K, value: &[u8]) -> io::Result<()> {
        self.mutate(|m| {
            m.insert(key, value.to_vec());
        })
    }

    fn delete(&mut self, key: K) -> io::Result<()> {
        self.mutate(|m| {
            m.remove(&key);
        })
    }

    fn get(&self, key: K) -> io::Result<Option<Vec<u8>>> {
        Ok(self.lock().records.get(&key).cloned())
    }

    fn keys(&self) -> io::Result<Vec<K>> {
        Ok(self.lock().records.keys().copied().collect())
    }
}

/// Ordered stages of [`FileDurableStore`] atomic replacement for fault-injection tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum WriteStep {
    Written,
    Linked,
    Renamed,
    DirSynced,
    Scrubbed,
    Removed,
}

#[cfg(unix)]
const RECORD_MAGIC: &[u8; 8] = b"pqoisrc1";
#[cfg(unix)]
const RECORD_DOMAIN: &[u8] = b"pqois/v1/durable-record";

#[cfg(unix)]
fn frame_record(name: &str, value: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + 2 + name.len() + 8 + value.len() + 32);
    out.extend_from_slice(RECORD_MAGIC);
    out.extend_from_slice(&(name.len() as u16).to_le_bytes());
    out.extend_from_slice(name.as_bytes());
    out.extend_from_slice(&(value.len() as u64).to_le_bytes());
    out.extend_from_slice(value);
    let digest = keccak256(&[RECORD_DOMAIN, &out]);
    out.extend_from_slice(&digest);
    out
}

#[cfg(unix)]
fn unframe_record(name: &str, bytes: &[u8]) -> io::Result<Vec<u8>> {
    let invalid = |msg: &str| io::Error::new(io::ErrorKind::InvalidData, format!("{name}: {msg}"));
    if bytes.len() < 8 + 2 + 8 + 32 || &bytes[..8] != RECORD_MAGIC {
        return Err(invalid("bad record magic"));
    }
    let (body, digest) = bytes.split_at(bytes.len() - 32);
    if keccak256(&[RECORD_DOMAIN, body]) != digest {
        return Err(invalid("record checksum mismatch"));
    }
    let name_len = u16::from_le_bytes([body[8], body[9]]) as usize;
    let name_end = 10 + name_len;
    if body.len() < name_end + 8 || &body[10..name_end] != name.as_bytes() {
        return Err(invalid("record key name mismatch"));
    }
    let len = u64::from_le_bytes(body[name_end..name_end + 8].try_into().expect("8 bytes")) as usize;
    let payload = &body[name_end + 8..];
    if payload.len() != len {
        return Err(invalid("record payload length mismatch"));
    }
    Ok(payload.to_vec())
}

#[cfg(unix)]
fn scrub_file(path: &Path) -> io::Result<()> {
    let len = match fs::metadata(path) {
        Ok(m) => m.len(),
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    let mut file = OpenOptions::new().write(true).open(path)?;
    let zeros = [0u8; 16 * 1024];
    let mut remaining = len;
    while remaining > 0 {
        let chunk = remaining.min(zeros.len() as u64) as usize;
        file.write_all(&zeros[..chunk])?;
        remaining -= chunk as u64;
    }
    file.sync_all()
}

#[cfg(unix)]
fn sync_directory(dir: &Path) -> io::Result<()> {
    File::open(dir)?.sync_all()
}

/// Dispose of the `.old` link an interrupted replacement of `live_path` left behind.
/// A second link to the live inode is only unlinked (scrubbing it would zero the live record);
/// a distinct inode is the superseded record and is zero-scrubbed before it is unlinked.
#[cfg(unix)]
fn reclaim_superseded(live_path: &Path, old_path: &Path) -> io::Result<()> {
    use std::os::unix::fs::MetadataExt;
    let old_meta = match fs::metadata(old_path) {
        Ok(m) => m,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    let same_inode = fs::metadata(live_path)
        .is_ok_and(|m| m.dev() == old_meta.dev() && m.ino() == old_meta.ino());
    if !same_inode {
        scrub_file(old_path)?;
    }
    fs::remove_file(old_path)
}

#[cfg(unix)]
fn check_stop(stop: &mut Option<WriteStep>, step: WriteStep) -> io::Result<()> {
    match *stop {
        Some(target) if target == step => {
            *stop = None;
            Err(io::Error::other(format!("injected stop after {step:?}")))
        }
        _ => Ok(()),
    }
}

/// Directory-backed atomic [`DurableStore`]: writes `0o600` temp file, fsyncs, hard-links
/// previous inode to `.old`, atomically renames over live name, fsyncs directory, and
/// zero-scrubs `.old` before unlinking.
#[cfg(unix)]
pub struct FileDurableStore<K> {
    dir: PathBuf,
    stop: Option<WriteStep>,
    _marker: PhantomData<K>,
}

#[cfg(unix)]
impl<K: RecordName> FileDurableStore<K> {
    pub fn open(dir: &Path) -> io::Result<Self> {
        fs::create_dir_all(dir)?;
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let fname = entry.file_name().to_string_lossy().into_owned();
            if fname.ends_with(".tmp") {
                fs::remove_file(entry.path())?;
            } else if let Some(live) = fname.strip_suffix(".old") {
                reclaim_superseded(&dir.join(live), &entry.path())?;
            }
        }
        sync_directory(dir)?;
        Ok(Self {
            dir: dir.to_path_buf(),
            stop: None,
            _marker: PhantomData,
        })
    }

    pub fn stop_after(&mut self, step: WriteStep) {
        self.stop = Some(step);
    }

    fn path(&self, key: K) -> PathBuf {
        self.dir.join(key.record_name())
    }
}

#[cfg(unix)]
impl<K: RecordName> DurableStore<K> for FileDurableStore<K> {
    fn put(&mut self, key: K, value: &[u8]) -> io::Result<()> {
        use std::os::unix::fs::OpenOptionsExt;
        let name = key.record_name();
        let framed = frame_record(&name, value);
        let live_path = self.dir.join(&name);
        let tmp_path = self.dir.join(format!("{name}.tmp"));
        let old_path = self.dir.join(format!("{name}.old"));
        let mut stop = self.stop.take();
        let res = (|| {
            // A previous `put` that failed part-way may have left its `.old` link behind.
            reclaim_superseded(&live_path, &old_path)?;
            {
                let mut f = OpenOptions::new()
                    .write(true)
                    .create(true)
                    .truncate(true)
                    .mode(0o600)
                    .open(&tmp_path)?;
                f.write_all(&framed)?;
                f.sync_all()?;
            }
            check_stop(&mut stop, WriteStep::Written)?;
            let had_old = match fs::hard_link(&live_path, &old_path) {
                Ok(()) => true,
                Err(e) if e.kind() == io::ErrorKind::NotFound => false,
                Err(e) => return Err(e),
            };
            check_stop(&mut stop, WriteStep::Linked)?;
            fs::rename(&tmp_path, &live_path)?;
            check_stop(&mut stop, WriteStep::Renamed)?;
            sync_directory(&self.dir)?;
            check_stop(&mut stop, WriteStep::DirSynced)?;
            if had_old {
                scrub_file(&old_path)?;
                check_stop(&mut stop, WriteStep::Scrubbed)?;
                fs::remove_file(&old_path)?;
                check_stop(&mut stop, WriteStep::Removed)?;
                sync_directory(&self.dir)?;
            }
            Ok(())
        })();
        self.stop = stop;
        res
    }

    fn delete(&mut self, key: K) -> io::Result<()> {
        let name = key.record_name();
        let live_path = self.path(key);
        let old_path = self.dir.join(format!("{name}.old"));
        reclaim_superseded(&live_path, &old_path)?;
        match fs::rename(&live_path, &old_path) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(e),
        }
        sync_directory(&self.dir)?;
        scrub_file(&old_path)?;
        fs::remove_file(&old_path)?;
        sync_directory(&self.dir)
    }

    fn get(&self, key: K) -> io::Result<Option<Vec<u8>>> {
        let mut buf = Vec::new();
        match File::open(self.path(key)) {
            Ok(mut f) => {
                f.read_to_end(&mut buf)?;
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        }
        unframe_record(&key.record_name(), &buf).map(Some)
    }

    fn keys(&self) -> io::Result<Vec<K>> {
        let mut out = Vec::new();
        for entry in fs::read_dir(&self.dir)? {
            let name = entry?.file_name();
            if let Some(k) = K::parse_name(&name.to_string_lossy()) {
                out.push(k);
            }
        }
        out.sort();
        Ok(out)
    }
}

// ---------------------------------------------------------------------------
// Fixed-Sum WOTS+C One-Time Hash Signatures (`w in {32, 256}`)
// ---------------------------------------------------------------------------

const WOTS_N: usize = 24;
type ChainValue = [u8; WOTS_N];

/// Winternitz base `w` for fixed-sum WOTS+C one-time signatures (`w in {32, 256}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Winternitz {
    /// `w = 32`: 39 chains (195-bit digest), fixed digit sum 604, 968-byte signature.
    W32,
    /// `w = 256`: 24 chains (192-bit digest), fixed digit sum 3,060, 608-byte signature.
    W256,
}

impl Winternitz {
    pub const fn log_w(self) -> u32 {
        match self {
            Self::W32 => 5,
            Self::W256 => 8,
        }
    }

    pub const fn from_log_w(bits: u8) -> Option<Self> {
        match bits {
            5 => Some(Self::W32),
            8 => Some(Self::W256),
            _ => None,
        }
    }

    pub const fn chains(self) -> usize {
        192usize.div_ceil(self.log_w() as usize)
    }

    pub const fn top(self) -> u8 {
        ((1u32 << self.log_w()) - 1) as u8
    }

    pub const fn target_sum(self) -> u32 {
        (self.chains() as u32 * self.top() as u32) / 2
    }

    pub const fn signature_len(self) -> usize {
        WOTS_N + 8 + WOTS_N * self.chains()
    }

    pub const fn verify_steps(self) -> u32 {
        self.chains() as u32 * self.top() as u32 - self.target_sum()
    }
}

fn wots_step(w: Winternitz, public: &ChainValue, chain: usize, step: u8, val: &ChainValue) -> ChainValue {
    let mut out = [0u8; WOTS_N];
    shake256(
        &[
            b"pqois/v1/wots-chain",
            &[w.log_w() as u8],
            public,
            &[chain as u8, step],
            val,
        ],
        &mut out,
    );
    out
}

fn wots_walk(w: Winternitz, public: &ChainValue, chain: usize, from: u8, to: u8, start: &ChainValue) -> ChainValue {
    (from..to).fold(*start, |acc, at| wots_step(w, public, chain, at, &acc))
}

fn wots_digits(w: Winternitz, public: &ChainValue, salt: u64, msg: &Hash) -> Vec<u8> {
    let mut raw = [0u8; 25];
    let nbytes = (w.chains() * w.log_w() as usize).div_ceil(8);
    shake256(
        &[
            b"pqois/v1/wots-digest",
            &[w.log_w() as u8],
            public,
            &salt.to_le_bytes(),
            msg,
        ],
        &mut raw[..nbytes],
    );
    if w == Winternitz::W256 {
        return raw[..nbytes].to_vec();
    }
    let lw = w.log_w() as usize;
    (0..w.chains())
        .map(|c| {
            (0..lw).fold(0u8, |acc, b| {
                let bit_pos = c * lw + b;
                acc | (((raw[bit_pos / 8] >> (bit_pos % 8)) & 1) << b)
            })
        })
        .collect()
}

fn digit_sum(digits: &[u8]) -> u32 {
    digits.iter().map(|&d| u32::from(d)).sum()
}

fn wots_commit_pk(w: Winternitz, public: &ChainValue, ends: &[ChainValue]) -> Hash {
    keccak256(&[
        b"pqois/v1/wots-pk",
        &[w.log_w() as u8],
        public,
        ends.as_flattened(),
    ])
}

/// One-time WOTS+C signing key; zeroizes its 32-byte secret seed upon drop.
pub struct WotsKey {
    seed: Zeroizing<[u8; 32]>,
    public: ChainValue,
    w: Winternitz,
}

impl WotsKey {
    pub fn from_seed(seed: Zeroizing<[u8; 32]>, w: Winternitz) -> Self {
        let mut public = [0u8; WOTS_N];
        shake256(
            &[b"pqois/v1/wots-pub-seed", &[w.log_w() as u8], &*seed],
            &mut public,
        );
        Self { seed, public, w }
    }

    pub fn parameter(&self) -> Winternitz {
        self.w
    }

    fn chain_secret(&self, chain: usize) -> Zeroizing<ChainValue> {
        let mut sk = Zeroizing::new([0u8; WOTS_N]);
        shake256(
            &[
                b"pqois/v1/wots-sk",
                &[self.w.log_w() as u8],
                &*self.seed,
                &[chain as u8],
            ],
            &mut *sk,
        );
        sk
    }

    /// Reconstruct the 32-byte public key commitment (`holder`).
    pub fn holder(&self) -> Hash {
        let top = self.w.top();
        let ends: Vec<ChainValue> = (0..self.w.chains())
            .map(|c| wots_walk(self.w, &self.public, c, 0, top, &self.chain_secret(c)))
            .collect();
        wots_commit_pk(self.w, &self.public, &ends)
    }

    /// Grind a salt achieving `target_sum`, sign `msg`, and consume `self`.
    pub fn sign(self, msg: &Hash) -> WotsSignature {
        let target = self.w.target_sum();
        let salt = (0u64..)
            .find(|&s| digit_sum(&wots_digits(self.w, &self.public, s, msg)) == target)
            .expect("fixed-sum salt exists");
        self.sign_with_salt(msg, salt)
    }

    /// Internal helper used by tests to verify checksum enforcement on off-sum salts.
    pub(crate) fn sign_with_salt(&self, msg: &Hash, salt: u64) -> WotsSignature {
        let digits = wots_digits(self.w, &self.public, salt, msg);
        let chains = (0..self.w.chains())
            .map(|c| wots_walk(self.w, &self.public, c, 0, digits[c], &self.chain_secret(c)))
            .collect();
        WotsSignature {
            w: self.w,
            public: self.public,
            salt,
            chains,
        }
    }
}

/// Fixed-sum WOTS+C signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WotsSignature {
    pub w: Winternitz,
    pub public: ChainValue,
    pub salt: u64,
    pub chains: Vec<ChainValue>,
}

impl WotsSignature {
    /// Rebuild the committed 32-byte `holder` if and only if the chain count matches
    /// and the message digest's base-`w` digits satisfy the exact fixed-sum checksum.
    pub fn holder_for(&self, msg: &Hash) -> Result<Hash, WitnessError> {
        if self.chains.len() != self.w.chains() {
            return Err(WitnessError::InvalidSignature);
        }
        let digits = wots_digits(self.w, &self.public, self.salt, msg);
        if digit_sum(&digits) != self.w.target_sum() {
            return Err(WitnessError::InvalidChecksum);
        }
        let top = self.w.top();
        let ends: Vec<ChainValue> = (0..self.w.chains())
            .map(|c| wots_walk(self.w, &self.public, c, digits[c], top, &self.chains[c]))
            .collect();
        Ok(wots_commit_pk(self.w, &self.public, &ends))
    }

    pub fn verify(&self, expected_holder: &Hash, msg: &Hash) -> bool {
        self.holder_for(msg).as_ref() == Ok(expected_holder)
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.w.signature_len());
        out.extend_from_slice(&self.public);
        out.extend_from_slice(&self.salt.to_le_bytes());
        out.extend_from_slice(self.chains.as_flattened());
        out
    }

    pub fn decode_with(mut bytes: &[u8], w: Winternitz) -> Result<Self, WitnessError> {
        let sig = Self::read_with(&mut bytes, w).ok_or(WitnessError::InvalidEncoding)?;
        if !bytes.is_empty() {
            return Err(WitnessError::InvalidEncoding);
        }
        Ok(sig)
    }

    pub(crate) fn read_with(input: &mut &[u8], w: Winternitz) -> Option<Self> {
        let public = take(input)?;
        let salt = u64::from_le_bytes(take(input)?);
        let mut chains = Vec::with_capacity(w.chains());
        for _ in 0..w.chains() {
            chains.push(take(input)?);
        }
        Some(Self {
            w,
            public,
            salt,
            chains,
        })
    }
}

// ---------------------------------------------------------------------------
// Binary GGM Puncturable Epoch Tree (64-bit path: height:32 || view:24 || kind:8)
// ---------------------------------------------------------------------------

pub const GGM_DEPTH: u8 = 64;

#[derive(Clone)]
struct GgmNode {
    bits: u8,
    prefix: u64,
    secret: Zeroizing<[u8; 32]>,
}

fn path_bit(path: u64, depth: u8) -> u8 {
    ((path >> (63 - depth)) & 1) as u8
}

fn mask_prefix(path: u64, bits: u8) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        path
    } else {
        path & (!0u64 << (64 - bits))
    }
}

fn prefixes_agree(a: u64, b: u64, bits: u8) -> bool {
    mask_prefix(a, bits) == mask_prefix(b, bits)
}

fn ggm_children(parent: &[u8; 32]) -> [Zeroizing<[u8; 32]>; 2] {
    let mut both = Zeroizing::new([0u8; 64]);
    shake256(&[b"pqois/v1/ggm-expand", parent], &mut *both);
    let mut left = Zeroizing::new([0u8; 32]);
    let mut right = Zeroizing::new([0u8; 32]);
    left.copy_from_slice(&both[..32]);
    right.copy_from_slice(&both[32..]);
    [left, right]
}

fn ggm_descend(start: &[u8; 32], path: u64, from_bits: u8, to_bits: u8) -> Zeroizing<[u8; 32]> {
    let mut cur = Zeroizing::new(*start);
    for d in from_bits..to_bits {
        let [left, right] = ggm_children(&cur);
        cur = if path_bit(path, d) == 0 { left } else { right };
    }
    cur
}

/// Binary Goldreich–Goldwasser–Micali (GGM) puncturable tree over 64-bit vote positions.
/// Maintaining only disjoint sibling frontier roots ensures punctured leaves cannot be
/// re-derived even if the entire process memory and durable disk state are later compromised.
#[derive(Clone)]
pub struct GgmEpochTree {
    nodes: Vec<GgmNode>,
}

impl GgmEpochTree {
    pub fn from_root_seed(seed: Zeroizing<[u8; 32]>) -> Self {
        Self {
            nodes: vec![GgmNode {
                bits: 0,
                prefix: 0,
                secret: seed,
            }],
        }
    }

    pub fn frontier_len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Check whether `target` (at prefix length `target_bits`) is still derivable.
    pub fn covers_prefix(&self, target: u64, target_bits: u8) -> bool {
        self.nodes
            .iter()
            .any(|n| n.bits <= target_bits && prefixes_agree(n.prefix, target, n.bits))
    }

    /// Derive the 32-byte leaf secret at 64-bit `path` if not punctured.
    pub fn derive_leaf(&self, path: u64) -> Result<Zeroizing<[u8; 32]>, WitnessError> {
        let node = self
            .nodes
            .iter()
            .find(|n| n.bits <= GGM_DEPTH && prefixes_agree(n.prefix, path, n.bits))
            .ok_or(WitnessError::Punctured)?;
        Ok(ggm_descend(&node.secret, path, node.bits, GGM_DEPTH))
    }

    /// Puncture everything under `(target, target_bits <= 64)`:
    /// - any stored subtree strictly inside the punctured prefix is removed and zeroized;
    /// - any ancestor covering `(target, target_bits)` is replaced by its co-path siblings.
    pub fn puncture_prefix(&mut self, target: u64, target_bits: u8) {
        assert!(target_bits <= GGM_DEPTH);
        if target_bits == 0 {
            self.nodes.clear();
            return;
        }
        let mut next_nodes = Vec::with_capacity(self.nodes.len() + usize::from(target_bits));
        for node in self.nodes.drain(..) {
            if node.bits >= target_bits {
                // Keep iff outside the punctured prefix.
                if !prefixes_agree(node.prefix, target, target_bits) {
                    next_nodes.push(node);
                }
            } else if prefixes_agree(node.prefix, target, node.bits) {
                // `node` is an ancestor of `(target, target_bits)`: split along path.
                let mut cur = node.secret;
                for d in node.bits..target_bits {
                    let [left, right] = ggm_children(&cur);
                    let b = path_bit(target, d);
                    let sib_bit = 1 - b;
                    let sib_prefix =
                        mask_prefix(target, d) | (u64::from(sib_bit) << (63 - d));
                    let (keep_sib, descend_child) = if b == 0 {
                        (right, left)
                    } else {
                        (left, right)
                    };
                    next_nodes.push(GgmNode {
                        bits: d + 1,
                        prefix: sib_prefix,
                        secret: keep_sib,
                    });
                    cur = descend_child;
                }
                // `cur` is the target prefix root itself and drops + zeroizes here.
            } else {
                next_nodes.push(node);
            }
        }
        self.nodes = next_nodes;
    }

    /// Puncture all remaining leaves in the epoch tree (Rule P3 handover erasure).
    pub fn puncture_all(&mut self) {
        self.nodes.clear();
    }

    pub fn export_into(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&(self.nodes.len() as u32).to_le_bytes());
        for node in &self.nodes {
            out.push(node.bits);
            out.extend_from_slice(&node.prefix.to_le_bytes());
            out.extend_from_slice(&*node.secret);
        }
    }

    pub fn import_from(input: &mut &[u8]) -> Option<Self> {
        let count = u32::from_le_bytes(take(input)?) as usize;
        if count > 65_536 {
            return None;
        }
        let mut nodes = Vec::with_capacity(count);
        for _ in 0..count {
            let [bits] = take(input)?;
            let prefix = u64::from_le_bytes(take(input)?);
            if bits > GGM_DEPTH || mask_prefix(prefix, bits) != prefix {
                return None;
            }
            let secret = Zeroizing::new(take(input)?);
            nodes.push(GgmNode {
                bits,
                prefix,
                secret,
            });
        }
        Some(Self { nodes })
    }
}

// ---------------------------------------------------------------------------
// Position-Bound Epoch Votes, Rule P Voter, Closed Epochs & DoubleSignEvidence
// ---------------------------------------------------------------------------

/// Vote kinds in an epoch layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum VoteKind {
    /// Post-decision consistent-broadcast / finality message (`(instance, epoch, height, H, D)`).
    Ratify = 0,
    /// BFT view proposal notarization (signs digest).
    Notarize = 1,
    /// BFT view finalization (position-only 32-byte seed preimage).
    Finalize = 2,
    /// BFT view skip / timeout (position-only 32-byte seed preimage).
    Skip = 3,
    /// Unique epoch-closing handover vote (signs handover digest after puncturing entire epoch).
    Handover = 4,
}

impl VoteKind {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Ratify),
            1 => Some(Self::Notarize),
            2 => Some(Self::Finalize),
            3 => Some(Self::Skip),
            4 => Some(Self::Handover),
            _ => None,
        }
    }

    /// True iff this vote kind signs a 32-byte message digest with WOTS+C.
    pub const fn names_digest(self) -> bool {
        matches!(self, Self::Ratify | Self::Notarize | Self::Handover)
    }
}

/// Logical vote position within one epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VotePosition {
    pub height: u32,
    pub view: u32,
    pub kind: VoteKind,
}

impl VotePosition {
    pub const MAX_VIEW: u32 = (1 << 24) - 1;

    pub const HANDOVER: Self = Self {
        height: u32::MAX,
        view: Self::MAX_VIEW,
        kind: VoteKind::Handover,
    };

    /// Canonical 64-bit GGM path: `height (32 bits) || view (24 bits) || kind (8 bits)`.
    /// Puncturing the top 32 bits of `height` erases every `(view, kind)` at `height` in one step!
    pub const fn ggm_path(self) -> u64 {
        if matches!(self.kind, VoteKind::Handover) {
            u64::MAX
        } else {
            ((self.height as u64) << 32) | (((self.view & Self::MAX_VIEW) as u64) << 8) | (self.kind as u64)
        }
    }

    pub fn encode(self) -> [u8; 9] {
        let mut out = [0u8; 9];
        out[..4].copy_from_slice(&self.height.to_le_bytes());
        out[4..8].copy_from_slice(&self.view.to_le_bytes());
        out[8] = self.kind as u8;
        out
    }

    pub fn decode(input: &mut &[u8]) -> Option<Self> {
        let height = u32::from_le_bytes(take(input)?);
        let view = u32::from_le_bytes(take(input)?);
        let [k] = take(input)?;
        let kind = VoteKind::from_u8(k)?;
        if kind == VoteKind::Handover {
            (height == u32::MAX && view == Self::MAX_VIEW).then_some(Self::HANDOVER)
        } else {
            (height < u32::MAX && view <= Self::MAX_VIEW).then_some(Self { height, view, kind })
        }
    }
}

/// Static layout of one validator's vote positions for an epoch.
/// At each height in `first_height .. first_height + num_heights`:
/// - one `Ratify` leaf (`view == 0`), and
/// - `views_per_height` triples of `(Notarize, Finalize, Skip)` leaves (`view in 0..views_per_height`),
///
/// followed by the single epoch-closing `Handover` leaf.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EpochVoteLayout {
    pub instance_id: InstanceId,
    pub epoch: u64,
    pub first_height: u32,
    pub num_heights: u32,
    pub views_per_height: u32,
    pub w: Winternitz,
}

impl EpochVoteLayout {
    pub fn per_height_leaves(&self) -> Option<u32> {
        self.views_per_height.checked_mul(3)?.checked_add(1)
    }

    pub fn valid(&self) -> bool {
        self.num_heights >= 1
            && (1..=VotePosition::MAX_VIEW).contains(&self.views_per_height)
            && self
                .first_height
                .checked_add(self.num_heights)
                .is_some_and(|end| end < u32::MAX)
            && self.total_leaves().is_some()
    }

    pub fn total_leaves(&self) -> Option<u32> {
        let per_h = self.per_height_leaves()?;
        self.num_heights.checked_mul(per_h)?.checked_add(1)
    }

    pub fn leaf_index(&self, pos: VotePosition) -> Option<u32> {
        let total = self.total_leaves()?;
        if pos == VotePosition::HANDOVER {
            return Some(total - 1);
        }
        if pos.kind == VoteKind::Handover
            || pos.height < self.first_height
            || pos.height - self.first_height >= self.num_heights
        {
            return None;
        }
        let per_h = self.per_height_leaves()?;
        let base = (pos.height - self.first_height).checked_mul(per_h)?;
        let offset = match pos.kind {
            VoteKind::Ratify => {
                if pos.view != 0 {
                    return None;
                }
                0
            }
            VoteKind::Notarize => 1 + pos.view.checked_mul(3)?,
            VoteKind::Finalize => 2 + pos.view.checked_mul(3)?,
            VoteKind::Skip => 3 + pos.view.checked_mul(3)?,
            VoteKind::Handover => return None,
        };
        if pos.kind != VoteKind::Ratify && pos.view >= self.views_per_height {
            return None;
        }
        base.checked_add(offset)
    }

    pub fn positions(&self) -> impl Iterator<Item = VotePosition> + '_ {
        let first = self.first_height;
        let end = self.first_height + self.num_heights;
        let views = self.views_per_height;
        (first..end)
            .flat_map(move |height| {
                std::iter::once(VotePosition {
                    height,
                    view: 0,
                    kind: VoteKind::Ratify,
                })
                .chain((0..views).flat_map(move |view| {
                    [VoteKind::Notarize, VoteKind::Finalize, VoteKind::Skip]
                        .into_iter()
                        .map(move |kind| VotePosition { height, view, kind })
                }))
            })
            .chain(std::iter::once(VotePosition::HANDOVER))
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 + 8 + 4 * 3 + 1);
        out.extend_from_slice(&self.instance_id);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.first_height.to_le_bytes());
        out.extend_from_slice(&self.num_heights.to_le_bytes());
        out.extend_from_slice(&self.views_per_height.to_le_bytes());
        out.push(self.w.log_w() as u8);
        out
    }
}

fn derive_vote_wots_key(
    leaf_secret: &[u8; 32],
    member: MemberId,
    layout: &EpochVoteLayout,
    pos: VotePosition,
) -> WotsKey {
    let mut seed = Zeroizing::new([0u8; 32]);
    shake256(
        &[
            b"pqois/v1/vote-wots-seed",
            leaf_secret,
            &member.to_le_bytes(),
            &layout.instance_id,
            &layout.epoch.to_le_bytes(),
            &pos.encode(),
        ],
        &mut *seed,
    );
    WotsKey::from_seed(seed, layout.w)
}

fn derive_position_preimage(
    leaf_secret: &[u8; 32],
    member: MemberId,
    layout: &EpochVoteLayout,
    pos: VotePosition,
) -> Zeroizing<[u8; 32]> {
    let mut pre = Zeroizing::new([0u8; 32]);
    shake256(
        &[
            b"pqois/v1/vote-pos-seed",
            leaf_secret,
            &member.to_le_bytes(),
            &layout.instance_id,
            &layout.epoch.to_le_bytes(),
            &pos.encode(),
        ],
        &mut *pre,
    );
    pre
}

fn hash_position_preimage(preimage: &[u8; 32]) -> Hash {
    keccak256(&[b"pqois/v1/vote-pos-hash", preimage])
}

fn committed_vote_leaf(
    member: MemberId,
    layout: &EpochVoteLayout,
    pos: VotePosition,
    holder_or_hash: &Hash,
) -> Hash {
    keccak256(&[
        b"pqois/v1/vote-tree-leaf",
        &member.to_le_bytes(),
        &layout.instance_id,
        &layout.epoch.to_le_bytes(),
        &pos.encode(),
        holder_or_hash,
    ])
}

/// Public per-epoch commitment published by one validator in a roster:
/// binds its position-bound vote Merkle root and its per-epoch ML-DSA-65 `Cut` key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochVoteRecord {
    pub member: MemberId,
    pub layout: EpochVoteLayout,
    pub vote_merkle_root: Hash,
    pub cut_verify_key: CutVerifyKey,
}

impl EpochVoteRecord {
    pub fn digest(&self) -> Hash {
        keccak256(&[
            b"pqois/v1/epoch-vote-record",
            &self.member.to_le_bytes(),
            &self.layout.encode(),
            &self.vote_merkle_root,
            self.cut_verify_key.as_bytes(),
        ])
    }

    /// Verify an [`EpochVote`] against this validator's committed Merkle root.
    /// Returns `Ok(Some(digest))` for digest-naming votes and `Ok(None)` for position-only votes.
    pub fn verify_vote(&self, vote: &EpochVote) -> Result<Option<Hash>, WitnessError> {
        if vote.member != self.member {
            return Err(WitnessError::InvalidSignature);
        }
        let count = self
            .layout
            .total_leaves()
            .ok_or(WitnessError::InvalidEpochLayout)?;
        let expected_idx = self
            .layout
            .leaf_index(vote.position)
            .ok_or(WitnessError::InvalidSignature)?;
        if vote.merkle_path.index != expected_idx {
            return Err(WitnessError::InvalidSignature);
        }
        let (value, named_digest) = match (&vote.body, vote.position.kind.names_digest()) {
            (VoteBody::Signed { digest, signature }, true) => {
                if signature.w != self.layout.w {
                    return Err(WitnessError::InvalidSignature);
                }
                let holder = signature.holder_for(digest)?;
                (holder, Some(*digest))
            }
            (VoteBody::SeedReveal(preimage), false) => (hash_position_preimage(preimage), None),
            _ => return Err(WitnessError::InvalidSignature),
        };
        let leaf_hash = committed_vote_leaf(self.member, &self.layout, vote.position, &value);
        if !vote.merkle_path.verify(&self.vote_merkle_root, count, leaf_hash) {
            return Err(WitnessError::InvalidSignature);
        }
        Ok(named_digest)
    }
}

/// Payload carried by an [`EpochVote`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VoteBody {
    Signed {
        digest: Hash,
        signature: WotsSignature,
    },
    SeedReveal([u8; 32]),
}

/// Position-bound vote authenticated into a validator's [`EpochVoteRecord`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochVote {
    pub member: MemberId,
    pub position: VotePosition,
    pub body: VoteBody,
    pub merkle_path: MerklePath,
}

impl EpochVote {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.member.to_le_bytes());
        out.extend_from_slice(&self.position.encode());
        match &self.body {
            VoteBody::Signed { digest, signature } => {
                out.push(0);
                out.extend_from_slice(digest);
                out.extend_from_slice(&signature.encode());
            }
            VoteBody::SeedReveal(seed) => {
                out.push(1);
                out.extend_from_slice(seed);
            }
        }
        self.merkle_path.encode(&mut out);
        out
    }

    pub fn decode(mut bytes: &[u8], w: Winternitz) -> Result<Self, WitnessError> {
        let input = &mut bytes;
        let member = u32::from_le_bytes(take(input).ok_or(WitnessError::InvalidEncoding)?);
        let position = VotePosition::decode(input).ok_or(WitnessError::InvalidEncoding)?;
        let body = match take::<1>(input).ok_or(WitnessError::InvalidEncoding)? {
            [0] => {
                let digest = take(input).ok_or(WitnessError::InvalidEncoding)?;
                let signature =
                    WotsSignature::read_with(input, w).ok_or(WitnessError::InvalidEncoding)?;
                VoteBody::Signed { digest, signature }
            }
            [1] => VoteBody::SeedReveal(take(input).ok_or(WitnessError::InvalidEncoding)?),
            _ => return Err(WitnessError::InvalidEncoding),
        };
        let merkle_path = MerklePath::decode(input).ok_or(WitnessError::InvalidEncoding)?;
        if !input.is_empty() {
            return Err(WitnessError::InvalidEncoding);
        }
        Ok(Self {
            member,
            position,
            body,
            merkle_path,
        })
    }
}

/// Standalone self-verifying double-sign conviction: two valid votes by the same member
/// at the exact same `(epoch, height, view, kind)` leaf naming distinct digests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DoubleSignEvidence {
    pub vote_a: EpochVote,
    pub vote_b: EpochVote,
}

impl DoubleSignEvidence {
    pub fn verify(
        &self,
        record: &EpochVoteRecord,
    ) -> Result<(VotePosition, Hash, Hash), WitnessError> {
        if self.vote_a.member != self.vote_b.member || self.vote_a.position != self.vote_b.position {
            return Err(WitnessError::NotEquivocation);
        }
        match (
            record.verify_vote(&self.vote_a)?,
            record.verify_vote(&self.vote_b)?,
        ) {
            (Some(da), Some(db)) if da != db => Ok((self.vote_a.position, da, db)),
            _ => Err(WitnessError::NotEquivocation),
        }
    }
}

/// Compute the tight closed-epoch fault tolerance bound `b <= kappa + q - n - 1`
/// (Isabelle `closed_epoch` / Result 2). Under this bound, at least `q - b` honest
/// handover signers durably destroy their epoch keys before releasing handover signatures,
/// leaving at most `b + (n - q) <= kappa - 1` keys in existence across the universe.
pub fn closed_epoch_max_corrupt(n: usize, q: usize, kappa: usize) -> Result<usize, WitnessError> {
    if n == 0 || q > kappa || kappa > n || 2 * q <= n || kappa + q <= n {
        return Err(WitnessError::InvalidRosterThresholds);
    }
    Ok(kappa + q - n - 1)
}

/// Durable secret bundle persisted by [`EpochVoter`] before every signature emission.
#[derive(Clone)]
pub struct VoterSecretState {
    ggm: GgmEpochTree,
    cut_seed: Option<Zeroizing<[u8; 32]>>,
    epoch_closed: bool,
    last_ratified_height: Option<u32>,
}

const SECRET_STATE_MAGIC: &[u8; 8] = b"pqoisvs1";

impl VoterSecretState {
    pub fn new(ggm_root_seed: Zeroizing<[u8; 32]>, cut_seed: Zeroizing<[u8; 32]>) -> Self {
        Self {
            ggm: GgmEpochTree::from_root_seed(ggm_root_seed),
            cut_seed: Some(cut_seed),
            epoch_closed: false,
            last_ratified_height: None,
        }
    }

    pub fn export(&self) -> Zeroizing<Vec<u8>> {
        let mut out = Vec::new();
        out.extend_from_slice(SECRET_STATE_MAGIC);
        out.push(u8::from(self.epoch_closed));
        match &self.cut_seed {
            Some(seed) => {
                out.push(1);
                out.extend_from_slice(&**seed);
            }
            None => {
                out.push(0);
                out.extend_from_slice(&[0u8; 32]);
            }
        }
        match self.last_ratified_height {
            Some(h) => {
                out.push(1);
                out.extend_from_slice(&h.to_le_bytes());
            }
            None => {
                out.push(0);
                out.extend_from_slice(&0u32.to_le_bytes());
            }
        }
        self.ggm.export_into(&mut out);
        Zeroizing::new(out)
    }

    pub fn import(mut bytes: &[u8]) -> Result<Self, WitnessError> {
        let input = &mut bytes;
        let magic = take::<8>(input).ok_or(WitnessError::InvalidEncoding)?;
        if &magic != SECRET_STATE_MAGIC {
            return Err(WitnessError::InvalidEncoding);
        }
        let [closed_flag] = take(input).ok_or(WitnessError::InvalidEncoding)?;
        let epoch_closed = match closed_flag {
            0 => false,
            1 => true,
            _ => return Err(WitnessError::InvalidEncoding),
        };
        let [cut_flag] = take(input).ok_or(WitnessError::InvalidEncoding)?;
        let raw_cut = Zeroizing::new(take::<32>(input).ok_or(WitnessError::InvalidEncoding)?);
        let cut_seed = match cut_flag {
            0 => None,
            1 if !epoch_closed => Some(raw_cut),
            _ => return Err(WitnessError::InvalidEncoding),
        };
        let [rat_flag] = take(input).ok_or(WitnessError::InvalidEncoding)?;
        let rat_h = u32::from_le_bytes(take(input).ok_or(WitnessError::InvalidEncoding)?);
        let last_ratified_height = match rat_flag {
            0 => None,
            1 => Some(rat_h),
            _ => return Err(WitnessError::InvalidEncoding),
        };
        let ggm = GgmEpochTree::import_from(input).ok_or(WitnessError::InvalidEncoding)?;
        if !input.is_empty() || (epoch_closed && !ggm.is_empty()) {
            return Err(WitnessError::InvalidEncoding);
        }
        Ok(Self {
            ggm,
            cut_seed,
            epoch_closed,
            last_ratified_height,
        })
    }
}

/// Rule P validator epoch voter: enforces durable puncturing before every `Ratify`,
/// `Notarize`, `Finalize`, `Skip`, and `Handover` vote, plus per-epoch `Cut` key erasure.
pub struct EpochVoter {
    record: EpochVoteRecord,
    leaves: Vec<Hash>,
    tree: MerkleTree,
    secret: VoterSecretState,
}

impl EpochVoter {
    /// Initialize a fresh epoch voter, precomputing the public position-bound Merkle tree
    /// and persisting the initial unpunctured [`VoterSecretState`] to `store`.
    pub fn initialize(
        member: MemberId,
        layout: EpochVoteLayout,
        ggm_root_seed: Zeroizing<[u8; 32]>,
        cut_seed: Zeroizing<[u8; 32]>,
        store: &mut dyn DurableSink,
    ) -> Result<Self, WitnessError> {
        if !layout.valid() {
            return Err(WitnessError::InvalidEpochLayout);
        }
        let cut_verify_key = derive_cut_verify_key(&cut_seed);
        let secret = VoterSecretState::new(ggm_root_seed, cut_seed);
        let mut leaves = Vec::with_capacity(layout.total_leaves().unwrap_or(0) as usize);
        for pos in layout.positions() {
            let node = secret.ggm.derive_leaf(pos.ggm_path())?;
            let committed_val = if pos.kind.names_digest() {
                derive_vote_wots_key(&node, member, &layout, pos).holder()
            } else {
                let pre = derive_position_preimage(&node, member, &layout, pos);
                hash_position_preimage(&pre)
            };
            leaves.push(committed_vote_leaf(member, &layout, pos, &committed_val));
        }
        let tree = MerkleTree::new(leaves.clone()).ok_or(WitnessError::InvalidEpochLayout)?;
        let record = EpochVoteRecord {
            member,
            layout,
            vote_merkle_root: tree.root(),
            cut_verify_key,
        };
        store
            .persist(&secret.export())
            .map_err(|e| WitnessError::DurableIo(e.to_string()))?;
        Ok(Self {
            record,
            leaves,
            tree,
            secret,
        })
    }

    /// Recover a crashed or restarted voter from its public `(record, leaves)` and its
    /// last durable [`VoterSecretState`] bytes without regenerating any keys.
    pub fn resume(
        record: EpochVoteRecord,
        leaves: Vec<Hash>,
        durable_bytes: &[u8],
    ) -> Result<Self, WitnessError> {
        let expected_len = record
            .layout
            .total_leaves()
            .ok_or(WitnessError::InvalidEpochLayout)? as usize;
        if leaves.len() != expected_len {
            return Err(WitnessError::InvalidEncoding);
        }
        let tree = MerkleTree::new(leaves.clone()).ok_or(WitnessError::InvalidEncoding)?;
        if tree.root() != record.vote_merkle_root {
            return Err(WitnessError::InvalidEncoding);
        }
        let secret = VoterSecretState::import(durable_bytes)?;
        // The durable bytes must be this record's own secrets: an open epoch still holds the
        // `Cut` seed and the `Handover` leaf, and both are committed to by `record`.
        if !secret.epoch_closed {
            let cut_seed = secret.cut_seed.as_ref().ok_or(WitnessError::InvalidEncoding)?;
            if derive_cut_verify_key(cut_seed) != record.cut_verify_key {
                return Err(WitnessError::InvalidEncoding);
            }
            let pos = VotePosition::HANDOVER;
            let node = secret
                .ggm
                .derive_leaf(pos.ggm_path())
                .map_err(|_| WitnessError::InvalidEncoding)?;
            let holder = derive_vote_wots_key(&node, record.member, &record.layout, pos).holder();
            if leaves.last() != Some(&committed_vote_leaf(record.member, &record.layout, pos, &holder)) {
                return Err(WitnessError::InvalidEncoding);
            }
        }
        Ok(Self {
            record,
            leaves,
            tree,
            secret,
        })
    }

    pub fn record(&self) -> &EpochVoteRecord {
        &self.record
    }

    pub fn public_leaves(&self) -> &[Hash] {
        &self.leaves
    }

    pub fn is_epoch_closed(&self) -> bool {
        self.secret.epoch_closed
    }

    pub fn holds_position(&self, pos: VotePosition) -> bool {
        self.record.layout.leaf_index(pos).is_some()
            && self.secret.ggm.covers_prefix(pos.ggm_path(), GGM_DEPTH)
    }

    pub fn ggm_frontier_len(&self) -> usize {
        self.secret.ggm.frontier_len()
    }

    /// Persist `next` and only then make it the in-memory state. If the sink fails, `next`
    /// is dropped (its secrets zeroize) and `self.secret` is exactly what it was, so the caller
    /// may retry. The superseded state zeroizes when it is replaced.
    ///
    /// A sink error does not say whether the bytes reached the disk. Either way nothing has
    /// been signed from `next`, and every state this voter ever persists is punctured at every
    /// position it has released, so a restart from whichever record survived cannot sign a
    /// released position again.
    fn commit_durable(
        &mut self,
        next: VoterSecretState,
        store: &mut dyn DurableSink,
    ) -> Result<(), WitnessError> {
        store
            .persist(&next.export())
            .map_err(|e| WitnessError::DurableIo(e.to_string()))?;
        self.secret = next;
        Ok(())
    }

    /// Rule P1: Emit a `Ratify`, `Notarize`, `Finalize`, or `Skip` vote.
    /// Derives the volatile leaf key, punctures the leaf (and enforces strictly increasing
    /// height + full height-prefix puncturing on `Ratify`), flushes the punctured state to
    /// `store`, and ONLY THEN computes and returns the signature.
    /// A failing `store` leaves the voter exactly as it was, so the vote may be retried.
    /// For `Handover`, callers must invoke [`EpochVoter::close_epoch`].
    pub fn vote(
        &mut self,
        pos: VotePosition,
        digest: Option<&Hash>,
        store: &mut dyn DurableSink,
    ) -> Result<EpochVote, WitnessError> {
        if self.secret.epoch_closed || pos.kind == VoteKind::Handover {
            return Err(WitnessError::EpochAlreadyClosed);
        }
        if pos.kind.names_digest() != digest.is_some() {
            return Err(WitnessError::InvalidSignature);
        }
        let index = self
            .record
            .layout
            .leaf_index(pos)
            .ok_or(WitnessError::InvalidEpochLayout)?;
        if pos.kind == VoteKind::Ratify
            && let Some(prev_h) = self.secret.last_ratified_height
            && pos.height <= prev_h
        {
            return Err(WitnessError::MonotonicityViolation);
        }

        // 1. Derive volatile leaf material before puncturing.
        let leaf_node = self.secret.ggm.derive_leaf(pos.ggm_path())?;
        let volatile_key =
            digest.map(|_| derive_vote_wots_key(&leaf_node, self.record.member, &self.record.layout, pos));
        let volatile_pre =
            derive_position_preimage(&leaf_node, self.record.member, &self.record.layout, pos);
        drop(leaf_node);

        // 2. Puncture a candidate copy; `self.secret` stays untouched until the copy is durable.
        let mut next = self.secret.clone();
        if pos.kind == VoteKind::Ratify {
            // Rule P2 on Ratify: deciding height `h` punctures all unused views/kinds at `h`
            // and at every earlier height of the epoch. Heights up to the previous `Ratify`
            // were punctured by that vote.
            let from = next
                .last_ratified_height
                .map_or(self.record.layout.first_height, |prev| prev + 1);
            for h in from..=pos.height {
                next.ggm.puncture_prefix((h as u64) << 32, 32);
            }
            next.last_ratified_height = Some(pos.height);
        } else {
            next.ggm.puncture_prefix(pos.ggm_path(), GGM_DEPTH);
        }

        // 3. Flush the punctured candidate BEFORE signing/returning. On failure the candidate
        //    and the volatile key are dropped (zeroized) and no signature exists for `pos`.
        self.commit_durable(next, store)?;

        // 4. Sign / reveal strictly after durable persistence succeeded.
        let body = match (volatile_key, digest) {
            (Some(wots_key), Some(msg)) => VoteBody::Signed {
                digest: *msg,
                signature: wots_key.sign(msg),
            },
            _ => VoteBody::SeedReveal(*volatile_pre),
        };
        let merkle_path = self
            .tree
            .path(index)
            .ok_or(WitnessError::InvalidEpochLayout)?;
        Ok(EpochVote {
            member: self.record.member,
            position: pos,
            body,
            merkle_path,
        })
    }

    /// Rule P2: Explicitly puncture all remaining unused vote leaves at `height` and persist.
    pub fn decide_height(
        &mut self,
        height: u32,
        store: &mut dyn DurableSink,
    ) -> Result<(), WitnessError> {
        if self.secret.epoch_closed {
            return Err(WitnessError::EpochAlreadyClosed);
        }
        if height < self.record.layout.first_height
            || height - self.record.layout.first_height >= self.record.layout.num_heights
        {
            return Err(WitnessError::InvalidEpochLayout);
        }
        let mut next = self.secret.clone();
        next.ggm.puncture_prefix((height as u64) << 32, 32);
        self.commit_durable(next, store)
    }

    /// Rule P3: Close the epoch at `handover_digest`.
    /// Derives the single `Handover` one-time key in volatile memory, punctures **every**
    /// remaining leaf in the epoch GGM tree AND erases the per-epoch ML-DSA-65 `Cut` secret key,
    /// persists the closed empty state durably, and only then signs `handover_digest`.
    pub fn close_epoch(
        &mut self,
        handover_digest: &Hash,
        store: &mut dyn DurableSink,
    ) -> Result<EpochVote, WitnessError> {
        if self.secret.epoch_closed {
            return Err(WitnessError::EpochAlreadyClosed);
        }
        let pos = VotePosition::HANDOVER;
        let index = self
            .record
            .layout
            .leaf_index(pos)
            .ok_or(WitnessError::InvalidEpochLayout)?;
        let leaf_node = self.secret.ggm.derive_leaf(pos.ggm_path())?;
        let handover_key =
            derive_vote_wots_key(&leaf_node, self.record.member, &self.record.layout, pos);
        drop(leaf_node);

        // Destroy all remaining epoch GGM leaves and the per-epoch ML-DSA-65 Cut seed in a
        // candidate copy, and persist that erasure BEFORE emitting the handover signature.
        let mut next = self.secret.clone();
        next.ggm.puncture_all();
        next.cut_seed = None;
        next.epoch_closed = true;
        self.commit_durable(next, store)?;

        let signature = handover_key.sign(handover_digest);
        let merkle_path = self
            .tree
            .path(index)
            .ok_or(WitnessError::InvalidEpochLayout)?;
        Ok(EpochVote {
            member: self.record.member,
            position: pos,
            body: VoteBody::Signed {
                digest: *handover_digest,
                signature,
            },
            merkle_path,
        })
    }

    /// Sign a sparse `Cut` digest using the per-epoch ML-DSA-65 key (refused once closed).
    pub fn sign_cut(&self, context: &[u8], cut_digest: &Hash) -> Result<Vec<u8>, WitnessError> {
        if self.secret.epoch_closed {
            return Err(WitnessError::EpochAlreadyClosed);
        }
        let seed = self
            .secret
            .cut_seed
            .as_ref()
            .ok_or(WitnessError::EpochAlreadyClosed)?;
        Ok(sign_cut_with_seed(seed, context, cut_digest))
    }

    /// Adversarial test helper: sign at `pos` from an unpunctured snapshot of `VoterSecretState`
    /// without puncturing (modeling a Byzantine validator or pre-puncture snapshot compromise).
    pub fn adversarial_forge_from_state(
        &self,
        compromised_state: &VoterSecretState,
        pos: VotePosition,
        digest: &Hash,
    ) -> Result<EpochVote, WitnessError> {
        let index = self
            .record
            .layout
            .leaf_index(pos)
            .ok_or(WitnessError::InvalidEpochLayout)?;
        let leaf_node = compromised_state.ggm.derive_leaf(pos.ggm_path())?;
        let body = if pos.kind.names_digest() {
            let key =
                derive_vote_wots_key(&leaf_node, self.record.member, &self.record.layout, pos);
            VoteBody::Signed {
                digest: *digest,
                signature: key.sign(digest),
            }
        } else {
            let pre = derive_position_preimage(
                &leaf_node,
                self.record.member,
                &self.record.layout,
                pos,
            );
            VoteBody::SeedReveal(*pre)
        };
        let merkle_path = self
            .tree
            .path(index)
            .ok_or(WitnessError::InvalidEpochLayout)?;
        Ok(EpochVote {
            member: self.record.member,
            position: pos,
            body,
            merkle_path,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct SlotKey(u32);

    impl RecordName for SlotKey {
        fn record_name(&self) -> String {
            format!("voter-{:08}", self.0)
        }
        fn parse_name(name: &str) -> Option<Self> {
            let rest = name.strip_prefix("voter-")?;
            (rest.len() == 8 && rest.bytes().all(|b| b.is_ascii_digit()))
                .then(|| rest.parse().ok().map(SlotKey))
                .flatten()
        }
    }

    fn sample_layout(w: Winternitz) -> EpochVoteLayout {
        EpochVoteLayout {
            instance_id: [0x11; 32],
            epoch: 3,
            first_height: 10,
            num_heights: 4,
            views_per_height: 2,
            w,
        }
    }

    #[test]
    fn wots_fixed_sum_enforces_checksum_across_w32_and_w256() {
        for (w, expected_len, expected_sum) in [(Winternitz::W32, 968, 604), (Winternitz::W256, 608, 3060)] {
            assert_eq!(w.signature_len(), expected_len);
            assert_eq!(w.target_sum(), expected_sum);
            let msg = keccak256(&[b"ratify-msg"]);
            let mk = || WotsKey::from_seed(Zeroizing::new([0x42; 32]), w);
            let holder = mk().holder();
            let bad_salt = (0u64..)
                .find(|&s| digit_sum(&wots_digits(w, &mk().public, s, &msg)) < w.target_sum())
                .unwrap();
            let bad_sig = mk().sign_with_salt(&msg, bad_salt);
            assert_eq!(bad_sig.holder_for(&msg), Err(WitnessError::InvalidChecksum));

            let sig = mk().sign(&msg);
            assert_eq!(sig.encode().len(), expected_len);
            assert!(sig.verify(&holder, &msg));

            // Walking any chain forward by 1 step shifts digit sum above target_sum and is rejected.
            let digits = wots_digits(w, &sig.public, sig.salt, &msg);
            let idx = (0..w.chains()).find(|&i| digits[i] < w.top()).unwrap();
            let mut walked = sig.clone();
            walked.chains[idx] = wots_step(w, &sig.public, idx, digits[idx], &sig.chains[idx]);
            assert!(!walked.verify(&holder, &msg));
        }
    }

    #[test]
    fn rule_p_crash_recovery_and_closed_epoch_erasure() {
        let layout = sample_layout(Winternitz::W256);
        let d1 = keccak256(&[b"block-10"]);
        let d2 = keccak256(&[b"block-11"]);
        let hnd = keccak256(&[b"handover-e3"]);

        let tried = every_crash_point(|crash_at| {
            let mem = MemDurableStore::<SlotKey>::new();
            let mut store_handle = mem.clone();
            let mut sink = StoreSink::new(&mut store_handle, SlotKey(1));
            let mut voter = EpochVoter::initialize(
                0,
                layout,
                Zeroizing::new([7u8; 32]),
                Zeroizing::new([9u8; 32]),
                &mut sink,
            )
            .unwrap();
            let rec = voter.record().clone();
            let leaves = voter.public_leaves().to_vec();

            if let Some(k) = crash_at {
                mem.crash_after_writes(k);
            }

            let mut emitted: Vec<EpochVote> = Vec::new();
            let pos10 = VotePosition {
                height: 10,
                view: 0,
                kind: VoteKind::Ratify,
            };
            let pos11 = VotePosition {
                height: 11,
                view: 0,
                kind: VoteKind::Ratify,
            };

            for (pos, dig) in [(pos10, &d1), (pos11, &d2)] {
                let mut s = StoreSink::new(&mut store_handle, SlotKey(1));
                match voter.vote(pos, Some(dig), &mut s) {
                    Ok(v) => emitted.push(v),
                    Err(_) => {
                        mem.revive();
                        let saved = store_handle.get(SlotKey(1)).unwrap().unwrap();
                        voter = EpochVoter::resume(rec.clone(), leaves.clone(), &saved).unwrap();
                        // If the durable write succeeded right before the crash, re-voting `pos` MUST fail!
                        let mut s2 = StoreSink::new(&mut store_handle, SlotKey(1));
                        if let Ok(v) = voter.vote(pos, Some(dig), &mut s2) {
                            emitted.push(v);
                        }
                    }
                }
            }

            let mut s = StoreSink::new(&mut store_handle, SlotKey(1));
            if voter.close_epoch(&hnd, &mut s).is_err() {
                mem.revive();
                let saved = store_handle.get(SlotKey(1)).unwrap().unwrap();
                voter = EpochVoter::resume(rec.clone(), leaves.clone(), &saved).unwrap();
                if !voter.is_epoch_closed() {
                    let mut s2 = StoreSink::new(&mut store_handle, SlotKey(1));
                    let hv = voter.close_epoch(&hnd, &mut s2).unwrap();
                    emitted.push(hv);
                }
            }
            assert!(voter.is_epoch_closed());
            assert_eq!(voter.ggm_frontier_len(), 0);
            assert_eq!(
                voter.sign_cut(b"pqois/cut", &d1),
                Err(WitnessError::EpochAlreadyClosed)
            );
            // Verify zero duplicate positions were ever emitted across any crash point.
            for i in 0..emitted.len() {
                assert!(rec.verify_vote(&emitted[i]).is_ok());
                for j in (i + 1)..emitted.len() {
                    assert_ne!(emitted[i].position, emitted[j].position);
                }
            }
            mem.puts()
        });
        assert!(tried >= 4);
        assert_eq!(closed_epoch_max_corrupt(31, 21, 21), Ok(10));
        assert_eq!(closed_epoch_max_corrupt(100, 67, 80), Ok(46));
    }

    #[test]
    fn double_sign_evidence_catches_equivocator_and_rejects_same_digest() {
        let layout = sample_layout(Winternitz::W256);
        let mut store = MemDurableStore::<SlotKey>::new();
        let mut voter = {
            let mut sink = StoreSink::new(&mut store, SlotKey(2));
            EpochVoter::initialize(
                5,
                layout,
                Zeroizing::new([3u8; 32]),
                Zeroizing::new([4u8; 32]),
                &mut sink,
            )
            .unwrap()
        };
        let pre_snapshot = VoterSecretState::import(&store.get(SlotKey(2)).unwrap().unwrap()).unwrap();
        let pos = VotePosition {
            height: 10,
            view: 0,
            kind: VoteKind::Ratify,
        };
        let da = keccak256(&[b"branch-a"]);
        let db = keccak256(&[b"branch-b"]);
        let va = {
            let mut sink = StoreSink::new(&mut store, SlotKey(2));
            voter.vote(pos, Some(&da), &mut sink).unwrap()
        };
        let vb = voter.adversarial_forge_from_state(&pre_snapshot, pos, &db).unwrap();
        let ev = DoubleSignEvidence {
            vote_a: va.clone(),
            vote_b: vb,
        };
        assert_eq!(ev.verify(voter.record()), Ok((pos, da, db)));
        let non_ev = DoubleSignEvidence {
            vote_a: va.clone(),
            vote_b: va,
        };
        assert_eq!(non_ev.verify(voter.record()), Err(WitnessError::NotEquivocation));
    }

    #[test]
    fn ggm_height_puncture_erases_all_views_and_preserves_handover() {
        let layout = sample_layout(Winternitz::W32);
        let mut store = MemDurableStore::<SlotKey>::new();
        let mut voter = {
            let mut sink = StoreSink::new(&mut store, SlotKey(3));
            EpochVoter::initialize(
                1,
                layout,
                Zeroizing::new([0x21; 32]),
                Zeroizing::new([0x22; 32]),
                &mut sink,
            )
            .unwrap()
        };
        let mut sink = StoreSink::new(&mut store, SlotKey(3));
        // Decide height 10 (Rule P2): erases Ratify + all views of Notarize/Finalize/Skip at h=10.
        voter.decide_height(10, &mut sink).unwrap();
        for kind in [VoteKind::Ratify, VoteKind::Notarize, VoteKind::Finalize, VoteKind::Skip] {
            let pos10 = VotePosition {
                height: 10,
                view: 0,
                kind,
            };
            assert!(!voter.holds_position(pos10));
        }
        // Height 11 and HANDOVER remain derivable until punctured / closed.
        let pos11_fin = VotePosition {
            height: 11,
            view: 1,
            kind: VoteKind::Finalize,
        };
        assert!(voter.holds_position(pos11_fin));
        assert!(voter.holds_position(VotePosition::HANDOVER));
        // Emit position-only SeedReveal vote at height 11, view 1, Finalize and roundtrip encode/decode.
        let fin_vote = voter.vote(pos11_fin, None, &mut sink).unwrap();
        assert_eq!(voter.record().verify_vote(&fin_vote), Ok(None));
        let encoded = fin_vote.encode();
        let decoded = EpochVote::decode(&encoded, Winternitz::W32).unwrap();
        assert_eq!(decoded, fin_vote);
        let mut with_trailer = encoded.clone();
        with_trailer.push(0xAA);
        assert_eq!(
            EpochVote::decode(&with_trailer, Winternitz::W32),
            Err(WitnessError::InvalidEncoding)
        );
        // Punctured position cannot be voted again.
        assert_eq!(voter.vote(pos11_fin, None, &mut sink), Err(WitnessError::Punctured));
        // Close epoch preserves nothing.
        let hnd = keccak256(&[b"close-e3"]);
        let hnd_vote = voter.close_epoch(&hnd, &mut sink).unwrap();
        assert_eq!(voter.record().verify_vote(&hnd_vote), Ok(Some(hnd)));
        assert_eq!(voter.ggm_frontier_len(), 0);
        assert!(voter.is_epoch_closed());
    }

    #[cfg(unix)]
    #[test]
    fn file_durable_store_crash_recovery_across_all_write_steps() {
        let base_dir = std::env::temp_dir().join(format!(
            "pqois-file-store-test-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base_dir);
        let layout = sample_layout(Winternitz::W32);
        let d1 = keccak256(&[b"disk-h10"]);
        let d2 = keccak256(&[b"disk-h11"]);
        let pos10 = VotePosition {
            height: 10,
            view: 0,
            kind: VoteKind::Ratify,
        };
        let pos11 = VotePosition {
            height: 11,
            view: 0,
            kind: VoteKind::Ratify,
        };

        for (step_idx, step) in [
            WriteStep::Written,
            WriteStep::Linked,
            WriteStep::Renamed,
            WriteStep::DirSynced,
            WriteStep::Scrubbed,
            WriteStep::Removed,
        ]
        .into_iter()
        .enumerate()
        {
            let dir = base_dir.join(format!("step-{step_idx}"));
            let mut store = FileDurableStore::<SlotKey>::open(&dir).unwrap();
            let mut voter = {
                let mut sink = StoreSink::new(&mut store, SlotKey(7));
                EpochVoter::initialize(
                    7,
                    layout,
                    Zeroizing::new([0x71; 32]),
                    Zeroizing::new([0x72; 32]),
                    &mut sink,
                )
                .unwrap()
            };
            let rec = voter.record().clone();
            let leaves = voter.public_leaves().to_vec();

            // Inject crash mid-write on vote 10.
            store.stop_after(step);
            let res10 = {
                let mut sink = StoreSink::new(&mut store, SlotKey(7));
                voter.vote(pos10, Some(&d1), &mut sink)
            };
            assert!(res10.is_err());

            // Simulate process restart: reopen directory store (cleans .tmp / scrubs .old).
            let mut reopened = FileDurableStore::<SlotKey>::open(&dir).unwrap();
            assert_eq!(reopened.keys().unwrap(), vec![SlotKey(7)]);
            let persisted = reopened.get(SlotKey(7)).unwrap().unwrap();
            let mut recovered = EpochVoter::resume(rec.clone(), leaves.clone(), &persisted).unwrap();

            // Depending on whether rename happened before crash, either pos10 is already punctured
            // (steps >= Renamed) or still unpunctured (steps <= Linked). Never corrupt!
            let mut sink2 = StoreSink::new(&mut reopened, SlotKey(7));
            if step >= WriteStep::Renamed {
                assert!(!recovered.holds_position(pos10));
                assert_eq!(
                    recovered.vote(pos10, Some(&d1), &mut sink2),
                    Err(WitnessError::MonotonicityViolation)
                );
            } else {
                assert!(recovered.holds_position(pos10));
                let v10 = recovered.vote(pos10, Some(&d1), &mut sink2).unwrap();
                assert_eq!(rec.verify_vote(&v10), Ok(Some(d1)));
            }
            // Subsequent height 11 always succeeds cleanly.
            let v11 = recovered.vote(pos11, Some(&d2), &mut sink2).unwrap();
            assert_eq!(rec.verify_vote(&v11), Ok(Some(d2)));
        }
        let _ = fs::remove_dir_all(&base_dir);
    }

    /// Fault injected into the next `persist` of a [`FlakySink`].
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Fault {
        None,
        /// The error is returned and nothing reaches the store.
        BeforeWrite,
        /// The record reaches the store and the error is returned anyway.
        AfterWrite,
    }

    struct FlakySink {
        store: MemDurableStore<SlotKey>,
        key: SlotKey,
        fault: Fault,
    }

    impl DurableSink for FlakySink {
        fn persist(&mut self, state: &[u8]) -> io::Result<()> {
            match std::mem::replace(&mut self.fault, Fault::None) {
                Fault::None => self.store.put(self.key, state),
                Fault::BeforeWrite => Err(io::Error::other("injected: nothing written")),
                Fault::AfterWrite => {
                    self.store.put(self.key, state)?;
                    Err(io::Error::other("injected: written, then failed"))
                }
            }
        }
    }

    #[derive(Clone, Copy, Debug)]
    enum VoterOp {
        Vote(VotePosition),
        Decide(u32),
        Close,
    }

    fn run_op(
        voter: &mut EpochVoter,
        op: VoterOp,
        digest: &Hash,
        sink: &mut FlakySink,
    ) -> Result<Option<EpochVote>, WitnessError> {
        match op {
            VoterOp::Vote(pos) => voter
                .vote(pos, pos.kind.names_digest().then_some(digest), sink)
                .map(Some),
            VoterOp::Decide(h) => voter.decide_height(h, sink).map(|()| None),
            VoterOp::Close => voter.close_epoch(digest, sink).map(Some),
        }
    }

    /// Everything a caller can observe about the voter's in-memory secret state.
    fn observable(voter: &EpochVoter) -> (usize, bool, Vec<bool>, bool) {
        let held = voter
            .record()
            .layout
            .positions()
            .map(|p| voter.holds_position(p))
            .collect();
        (
            voter.ggm_frontier_len(),
            voter.is_epoch_closed(),
            held,
            voter.sign_cut(b"pqois/cut", &[0x5a; 32]).is_ok(),
        )
    }

    #[test]
    fn transient_sink_failure_leaves_voter_retryable_and_releases_nothing_unpersisted() {
        let layout = sample_layout(Winternitz::W256);
        let key = SlotKey(9);
        let at = |height, view, kind| VotePosition { height, view, kind };
        let ops = [
            VoterOp::Vote(at(10, 0, VoteKind::Notarize)),
            VoterOp::Vote(at(10, 1, VoteKind::Finalize)),
            VoterOp::Decide(10),
            VoterOp::Vote(at(11, 0, VoteKind::Ratify)),
            VoterOp::Vote(at(12, 0, VoteKind::Skip)),
            VoterOp::Close,
        ];
        let first_try = keccak256(&[b"digest-of-failed-attempt"]);
        let retry = keccak256(&[b"digest-of-retry"]);

        let genesis = MemDurableStore::<SlotKey>::new();
        let (rec, leaves) = {
            let mut handle = genesis.clone();
            let mut sink = StoreSink::new(&mut handle, key);
            let voter = EpochVoter::initialize(
                4,
                layout,
                Zeroizing::new([0x31; 32]),
                Zeroizing::new([0x32; 32]),
                &mut sink,
            )
            .unwrap();
            (voter.record().clone(), voter.public_leaves().to_vec())
        };

        for fault in [Fault::BeforeWrite, Fault::AfterWrite] {
            for fail_at in 0..ops.len() {
                for restart in [false, true] {
                    let mut sink = FlakySink {
                        store: genesis.snapshot(),
                        key,
                        fault: Fault::None,
                    };
                    let boot = sink.store.get(key).unwrap().unwrap();
                    let mut voter = EpochVoter::resume(rec.clone(), leaves.clone(), &boot).unwrap();
                    let mut released: Vec<EpochVote> = Vec::new();

                    for (i, &op) in ops.iter().enumerate() {
                        if i == fail_at {
                            let before = observable(&voter);
                            sink.fault = fault;
                            assert!(matches!(
                                run_op(&mut voter, op, &first_try, &mut sink),
                                Err(WitnessError::DurableIo(_))
                            ));
                            assert_eq!(observable(&voter), before, "{fault:?} at op {i}");

                            if restart {
                                let saved = sink.store.get(key).unwrap().unwrap();
                                voter =
                                    EpochVoter::resume(rec.clone(), leaves.clone(), &saved).unwrap();
                            }
                            let durably_applied = restart && fault == Fault::AfterWrite;
                            match (run_op(&mut voter, op, &retry, &mut sink), op) {
                                (Ok(out), _) if !durably_applied => {
                                    if let Some(v) = &out
                                        && v.position.kind.names_digest()
                                    {
                                        assert_eq!(rec.verify_vote(v), Ok(Some(retry)));
                                    }
                                    released.extend(out);
                                }
                                // The puncture survived the restart with no signature released:
                                // the position is spent, never signable again.
                                (Ok(None), VoterOp::Decide(_)) => {}
                                (Err(WitnessError::Punctured), VoterOp::Vote(p))
                                    if p.kind != VoteKind::Ratify => {}
                                (Err(WitnessError::MonotonicityViolation), VoterOp::Vote(p))
                                    if p.kind == VoteKind::Ratify => {}
                                (Err(WitnessError::EpochAlreadyClosed), VoterOp::Close) => {}
                                (other, _) => panic!("{fault:?} at op {i}, restart {restart}: {other:?}"),
                            }
                        } else {
                            released.extend(run_op(&mut voter, op, &retry, &mut sink).unwrap());
                        }

                        // Rule P: the durable record never covers a position already released.
                        let durable =
                            VoterSecretState::import(&sink.store.get(key).unwrap().unwrap()).unwrap();
                        for v in &released {
                            assert!(!durable.ggm.covers_prefix(v.position.ggm_path(), GGM_DEPTH));
                            assert!(!voter.holds_position(v.position));
                        }
                    }

                    assert!(voter.is_epoch_closed());
                    assert_eq!(voter.ggm_frontier_len(), 0);
                    for (a, va) in released.iter().enumerate() {
                        assert!(rec.verify_vote(va).is_ok());
                        for vb in &released[a + 1..] {
                            assert_ne!(va.position, vb.position);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn resume_rejects_durable_state_of_a_different_voter() {
        let layout = sample_layout(Winternitz::W32);
        let mut store = MemDurableStore::<SlotKey>::new();
        let mut make = |member: u32, seed: u8| {
            let mut sink = StoreSink::new(&mut store, SlotKey(member));
            let v = EpochVoter::initialize(
                member,
                layout,
                Zeroizing::new([seed; 32]),
                Zeroizing::new([seed + 1; 32]),
                &mut sink,
            )
            .unwrap();
            (v.record().clone(), v.public_leaves().to_vec())
        };
        let (rec_a, leaves_a) = make(20, 0x40);
        let (_rec_b, _leaves_b) = make(21, 0x50);
        let bytes_a = store.get(SlotKey(20)).unwrap().unwrap();
        let bytes_b = store.get(SlotKey(21)).unwrap().unwrap();
        assert!(EpochVoter::resume(rec_a.clone(), leaves_a.clone(), &bytes_a).is_ok());
        assert!(matches!(
            EpochVoter::resume(rec_a.clone(), leaves_a.clone(), &bytes_b),
            Err(WitnessError::InvalidEncoding)
        ));
        // Same `Cut` seed, different GGM root: the committed `Handover` leaf still tells them apart.
        let mut sink = StoreSink::new(&mut store, SlotKey(22));
        EpochVoter::initialize(
            20,
            layout,
            Zeroizing::new([0x60; 32]),
            Zeroizing::new([0x41; 32]),
            &mut sink,
        )
        .unwrap();
        let bytes_c = store.get(SlotKey(22)).unwrap().unwrap();
        assert!(matches!(
            EpochVoter::resume(rec_a, leaves_a, &bytes_c),
            Err(WitnessError::InvalidEncoding)
        ));
    }

    #[cfg(unix)]
    #[test]
    fn file_durable_store_put_recovers_in_place_after_every_interrupted_step() {
        let base_dir = std::env::temp_dir().join(format!(
            "pqois-file-store-retry-test-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base_dir);
        let layout = sample_layout(Winternitz::W32);
        let d1 = keccak256(&[b"retry-h10"]);
        let d2 = keccak256(&[b"retry-h11"]);
        let ratify = |height| VotePosition {
            height,
            view: 0,
            kind: VoteKind::Ratify,
        };
        let key = SlotKey(8);

        for (step_idx, step) in [
            WriteStep::Written,
            WriteStep::Linked,
            WriteStep::Renamed,
            WriteStep::DirSynced,
            WriteStep::Scrubbed,
            WriteStep::Removed,
        ]
        .into_iter()
        .enumerate()
        {
            let dir = base_dir.join(format!("step-{step_idx}"));
            let mut store = FileDurableStore::<SlotKey>::open(&dir).unwrap();
            let mut voter = {
                let mut sink = StoreSink::new(&mut store, key);
                EpochVoter::initialize(
                    8,
                    layout,
                    Zeroizing::new([0x81; 32]),
                    Zeroizing::new([0x82; 32]),
                    &mut sink,
                )
                .unwrap()
            };
            let rec = voter.record().clone();
            let leaves = voter.public_leaves().to_vec();

            store.stop_after(step);
            {
                let mut sink = StoreSink::new(&mut store, key);
                assert!(matches!(
                    voter.vote(ratify(10), Some(&d1), &mut sink),
                    Err(WitnessError::DurableIo(_))
                ));
            }
            assert!(voter.holds_position(ratify(10)));

            let live = dir.join(key.record_name());
            let old = dir.join(format!("{}.old", key.record_name()));
            if step == WriteStep::Linked {
                // `.old` is a second link to the live inode here: reclaiming it must not zero
                // the live record.
                assert!(old.exists());
                reclaim_superseded(&live, &old).unwrap();
                assert!(!old.exists());
                assert!(store.get(key).unwrap().is_some());
            }

            // Same store handle, no reopen: the retried vote persists and is released once.
            let v10 = {
                let mut sink = StoreSink::new(&mut store, key);
                voter.vote(ratify(10), Some(&d1), &mut sink).unwrap()
            };
            assert_eq!(rec.verify_vote(&v10), Ok(Some(d1)));
            let names: Vec<String> = fs::read_dir(&dir)
                .unwrap()
                .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .collect();
            assert_eq!(names, vec![key.record_name()], "{step:?}");

            let persisted = store.get(key).unwrap().unwrap();
            let recovered = EpochVoter::resume(rec.clone(), leaves.clone(), &persisted).unwrap();
            assert!(!recovered.holds_position(ratify(10)));

            let mut sink = StoreSink::new(&mut store, key);
            let v11 = voter.vote(ratify(11), Some(&d2), &mut sink).unwrap();
            assert_eq!(rec.verify_vote(&v11), Ok(Some(d2)));
        }
        let _ = fs::remove_dir_all(&base_dir);
    }
}
