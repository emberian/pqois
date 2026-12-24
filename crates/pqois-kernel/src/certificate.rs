//! Certificates: what a cell presents, how it travels, and what the chain concludes from it.

use crate::export::{Constant, Expr, ExprId, GateError, NameId};
use crate::kernels::KernelError;
use crate::program::{Implementation, ProgramError, Tm, digest_words, validate_terms};
use crate::theory::{ExitRule, File, Genesis, PortKind};
use pqois_witness::{Hash, keccak256, take};
use std::collections::{BTreeMap, BTreeSet};

/// A proof over the genesis signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    /// Declarations that continue the genesis signature, as Lean's exporter writes them.
    pub shard: String,
    /// The definition that is the code, or the map.
    pub subject: String,
    /// The theorem about it.
    pub proof: String,
    /// What the theorem assumes beyond the signature: names of propositions about an oracle, in the order
    /// in which it takes them.
    pub trust: Vec<String>,
}

/// Proof that an implementation is one a cell may run. The subject is the implementation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Admission(pub Certificate);

/// Proof that a map rewrites every state of one implementation to one of another that reads the same.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Migration(pub Certificate);

/// Proof that no certificate can exist for a program: `(∀ O, Admits O spec code) → False`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refutation(pub Certificate);

/// Why a certificate is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertificateError {
    /// The subject is not a program in its one form.
    NotCode,
    Program(ProgramError),
    /// The map writes another number of words than the new implementation has.
    Map,
    Kernel(KernelError),
    /// Something the certificate says it assumes is not a proposition about an oracle, over the signature
    /// alone.
    NotTrust(String),
    /// Something the certificate says it assumes and its theorem does not use, or uses twice.
    IdleTrust(String),
}

impl From<KernelError> for CertificateError {
    fn from(e: KernelError) -> Self {
        Self::Kernel(e)
    }
}
impl From<GateError> for CertificateError {
    fn from(e: GateError) -> Self {
        Self::Kernel(e.into())
    }
}

/// An implementation admitted for an identity. Only [`Admission::check`] makes one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Admitted {
    program: Implementation,
    ports: Vec<PortKind>,
    exit: ExitRule,
    trust: BTreeSet<Hash>,
    verifier_code: Hash,
    interpretation: Hash,
}

impl Admitted {
    pub fn program(&self) -> &Implementation {
        &self.program
    }
    pub fn ports(&self) -> &[PortKind] {
        &self.ports
    }
    pub fn exit(&self) -> ExitRule {
        self.exit
    }
    /// Labels of the assumptions its admission rests on.
    pub fn trust(&self) -> &BTreeSet<Hash> {
        &self.trust
    }
    /// Digest of the verifier's code: rounds, bound and program.
    pub fn verifier_code_digest(&self) -> Hash {
        self.verifier_code
    }
    /// Digest of the verifier's key.
    pub fn vk_data_digest(&self) -> Hash {
        digest_words(b"vk", &self.program.vk)
    }
    /// Digest of how a state is shown and read: the store, the width, the view and the invariant.
    pub fn interpretation_digest(&self) -> Hash {
        self.interpretation
    }
}

/// A change of representation that was admitted. Only [`Migration::check`] makes one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedMap {
    map: Vec<Tm>,
    trust: BTreeSet<Hash>,
}

impl AdmittedMap {
    pub fn terms(&self) -> &[Tm] {
        &self.map
    }
    pub fn trust(&self) -> &BTreeSet<Hash> {
        &self.trust
    }
}

/// A certificate laid out for the kernels, all but its goal.
struct Laid {
    file: File,
    subject: ExprId,
    proof: ExprId,
    trust: Vec<NameId>,
    labels: BTreeSet<Hash>,
}

impl Certificate {
    fn lay_out(&self) -> Result<Laid, CertificateError> {
        let genesis = Genesis::get();
        let mut file = genesis.file()?;
        file.x.extend(&self.shard)?;
        let missing = |n: &str| GateError::Missing(n.into());
        let constant = |file: &File, n: &str| {
            let id = file.x.find(n).ok_or_else(|| missing(n))?;
            Ok::<_, GateError>((id, file.x.constant(id).cloned().ok_or_else(|| missing(n))?))
        };
        let (_, Constant::Definition(_, subject)) = constant(&file, &self.subject)? else {
            return Err(missing(&self.subject).into());
        };
        let (proof, Constant::Theorem(_, mut body)) = constant(&file, &self.proof)? else {
            return Err(missing(&self.proof).into());
        };
        let (mut trust, mut labels) = (Vec::new(), BTreeSet::new());
        for n in &self.trust {
            let (id, c) = constant(&file, n)?;
            let not_trust = || CertificateError::NotTrust(n.clone());
            let Constant::Definition(ty, statement) = c else { return Err(not_trust()) };
            // A label is a digest of the statement, so nothing in the statement may stand for something else.
            if !about_an_oracle(&file, ty) || genesis.foreign(&file.x, statement).is_some() {
                return Err(not_trust());
            }
            if !labels.insert(trust_label(n, file.x.digest(statement))) {
                return Err(CertificateError::IdleTrust(n.clone()));
            }
            trust.push(id);
        }
        // The theorem is a function of an oracle and of a proof of each assumption. One that its body does
        // not mention is not assumed.
        if !trust.is_empty() {
            for (i, n) in std::iter::once(None).chain(self.trust.iter().map(Some)).enumerate() {
                let Expr::Lam(_, _, inner, _) = *file.x.node(body) else {
                    return Err(CertificateError::IdleTrust(n.unwrap_or(&self.trust[0]).clone()));
                };
                if let (Some(n), false) = (n, i > 0 && file.x.occurs(inner, 0)) {
                    return Err(CertificateError::IdleTrust(n.clone()));
                }
                body = inner;
            }
        }
        let proof = file.x.expr(Expr::Const(proof, vec![])).ok_or_else(|| missing(&self.proof))?;
        Ok(Laid { file, subject, proof, trust, labels })
    }

    fn encode(&self, kind: u8) -> Vec<u8> {
        let mut out = [&MAGIC[..], &[kind]].concat();
        out.extend_from_slice(&(self.trust.len() as u32).to_le_bytes());
        for s in self.trust.iter().chain([&self.subject, &self.proof, &self.shard]) {
            out.extend_from_slice(&(s.len() as u32).to_le_bytes());
            out.extend_from_slice(s.as_bytes());
        }
        out
    }

    fn decode(kind: u8, mut bytes: &[u8]) -> Option<Self> {
        let input = &mut bytes;
        if &take::<8>(input)? != MAGIC || take::<1>(input)? != [kind] {
            return None;
        }
        let assumptions = u32::from_le_bytes(take(input)?);
        let mut text = || {
            let n = u32::from_le_bytes(take(input)?) as usize;
            let (s, rest) = input.split_at_checked(n)?;
            *input = rest;
            String::from_utf8(s.to_vec()).ok()
        };
        let trust = (0..assumptions).map(|_| text()).collect::<Option<_>>()?;
        let c = Self { trust, subject: text()?, proof: text()?, shard: text()? };
        input.is_empty().then_some(c)
    }

    fn digest(&self, kind: u8) -> Hash {
        keccak256(&[b"pqois/v1/kernel/certificate", &self.encode(kind)])
    }
}

/// Whether a type is `Oracle → Prop`.
fn about_an_oracle(file: &File, ty: ExprId) -> bool {
    let x = &file.x;
    let Expr::Pi(_, a, b, _) = *x.node(ty) else { return false };
    matches!(x.node(a), Expr::Const(n, us) if us.is_empty() && x.dotted(*n) == "Pq.Oracle")
        && *x.node(b) == Expr::Sort(0)
}

/// What a cell permits, or a peer accepts, an assumption by: its name and what it says.
fn trust_label(name: &str, statement: Hash) -> Hash {
    keccak256(&[b"pqois/v1/kernel/trust-base", &(name.len() as u32).to_le_bytes(), name.as_bytes(), &statement])
}

impl Admission {
    /// Extract the program and check the proof that the identity admits it. The goal is written from the
    /// identity and the program that the node will run.
    pub fn check(&self, ports: &[PortKind], exit: ExitRule) -> Result<Admitted, CertificateError> {
        let Laid { mut file, subject, proof, trust, labels } = self.0.lay_out()?;
        let program = file.extract(subject).map_err(|_| CertificateError::NotCode)?;
        program.validate(ports.len()).map_err(CertificateError::Program)?;
        // The fields of the one term of the program: key, store, width, rounds, bound, check, view, invariant.
        let mut parts = Vec::new();
        let mut at = subject;
        while let Expr::App(f, a) = *file.x.node(at) {
            parts.push(file.x.digest(a));
            at = f;
        }
        parts.reverse();
        let digest = |domain: &[u8], of: &[usize]| {
            keccak256(&[domain, &of.iter().flat_map(|&i| parts[i]).collect::<Vec<u8>>()])
        };
        let admitted = Admitted {
            verifier_code: digest(b"pqois/v1/kernel/verifier-code", &[3, 4, 5]),
            interpretation: digest(b"pqois/v1/kernel/interpretation", &[1, 2, 6, 7]),
            ports: ports.to_vec(),
            exit,
            trust: labels,
            program,
        };
        let goal = file.admits(ports, exit, &admitted.program, &trust);
        file.conclude(goal, proof)?;
        Ok(admitted)
    }

    pub fn encode(&self) -> Vec<u8> {
        self.0.encode(1)
    }
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        Certificate::decode(1, bytes).map(Self)
    }
    pub fn digest(&self) -> Hash {
        self.0.digest(1)
    }
}

impl Migration {
    /// Check the proof that the map takes states of `old` to states of `new` that read the same.
    pub fn check(&self, old: &Admitted, new: &Admitted) -> Result<AdmittedMap, CertificateError> {
        let Laid { mut file, subject, proof, trust, labels } = self.0.lay_out()?;
        let map = file.extract_map(subject).map_err(|_| CertificateError::NotCode)?;
        validate_terms(&map).map_err(CertificateError::Program)?;
        if map.len() != new.program.width as usize {
            return Err(CertificateError::Map);
        }
        let goal = file.migrates(&old.program, &new.program, &map, &trust);
        file.conclude(goal, proof)?;
        Ok(AdmittedMap { map, trust: labels })
    }

    pub fn encode(&self) -> Vec<u8> {
        self.0.encode(2)
    }
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        Certificate::decode(2, bytes).map(Self)
    }
    pub fn digest(&self) -> Hash {
        self.0.digest(2)
    }
}

impl Refutation {
    /// Check the proof, and return the program that no identity with these ports and this exit can run.
    pub fn check(&self, ports: &[PortKind], exit: ExitRule) -> Result<Implementation, CertificateError> {
        let Laid { mut file, subject, proof, .. } = self.0.lay_out()?;
        let program = file.extract(subject).map_err(|_| CertificateError::NotCode)?;
        let goal = file.refutes(ports, exit, &program);
        file.conclude(goal, proof)?;
        Ok(program)
    }
}

/// Check that a group of cells' floors, at one asset, compose to a conservation law of the group: the
/// proof is the genesis theorem at this group, and the kernels check it.
pub fn check_transport(group: &[(&Admitted, u32)]) -> Result<(), KernelError> {
    let mut file = Genesis::get().file()?;
    let members: Vec<_> = group.iter().map(|(a, p)| (a.ports.as_slice(), a.program.view.as_slice(), *p)).collect();
    let (goal, proof) = file.transport(&members);
    file.conclude(goal, proof)
}

const MAGIC: &[u8; 8] = b"PQKCERT2";

/// The certificates that `lean/Pqois/` proves.
pub mod library {
    use super::*;

    macro_rules! shard {
        ($file:literal) => {
            include_str!(concat!("../artifacts/", $file, ".ndjson"))
        };
    }

    /// Name, declarations, the constant that is the code, the theorem, what it assumes.
    type Entry = (&'static str, &'static str, &'static str, &'static str, &'static [&'static str]);

    const ADMISSIONS: &[Entry] = &[
        ("clear", shard!("clear"), "Pq.clearCode", "Pq.clear_admitted", &[]),
        ("batched", shard!("batched"), "Pq.batchedCode", "Pq.batched_admitted", &[]),
        ("hall", shard!("hall"), "Pq.hallCode", "Pq.hall_admitted", &[]),
        ("sealed", shard!("sealed"), "Pq.sealedCode", "Pq.sealed_admitted", &[]),
        ("attested", shard!("attested"), "Pq.attestedCode", "Pq.attested_admitted", &["Pq.Verifier2Right"]),
        ("shielded", shard!("shielded"), "Pq.shieldedCode", "Pq.shielded_admitted", &["Pq.Verifier3Right"]),
    ];
    const MIGRATIONS: &[Entry] = &[
        ("clear-batched", shard!("clear-batched"), "Pq.toSplitCode", "Pq.clear_to_batched", &[]),
        ("clear-attested", shard!("clear-attested"), "Pq.plainViewCode", "Pq.clear_to_attested", &[]),
        ("clear-sealed", shard!("clear-sealed"), "Pq.plainViewCode", "Pq.clear_to_sealed", &[]),
        ("batched-clear", shard!("batched-clear"), "Pq.splitViewCode", "Pq.batched_to_clear", &[]),
        ("batched-attested", shard!("batched-attested"), "Pq.splitViewCode", "Pq.batched_to_attested", &[]),
        ("batched-sealed", shard!("batched-sealed"), "Pq.splitViewCode", "Pq.batched_to_sealed", &[]),
        ("sealed-clear", shard!("sealed-clear"), "Pq.plainViewCode", "Pq.sealed_to_clear", &[]),
        ("sealed-shielded", shard!("sealed-shielded"), "Pq.plainViewCode", "Pq.sealed_to_shielded", &[]),
        ("shielded-sealed", shard!("shielded-sealed"), "Pq.plainViewCode", "Pq.shielded_to_sealed", &[]),
    ];
    const REFUTATIONS: &[Entry] = &[
        ("dead", shard!("dead"), "Pq.deadCode", "Pq.dead_refuted", &[]),
        ("minting", shard!("minting"), "Pq.mintingCode", "Pq.minting_refuted", &[]),
        ("leaky", shard!("leaky"), "Pq.leakyCode", "Pq.leaky_refuted", &[]),
    ];

    fn read<T>(entries: &[Entry], kind: fn(Certificate) -> T) -> BTreeMap<&'static str, T> {
        let certificate = |(name, shard, subject, proof, trust): &Entry| {
            let trust = trust.iter().map(|t| (*t).into()).collect();
            (*name, kind(Certificate { shard: (*shard).into(), subject: (*subject).into(), proof: (*proof).into(), trust }))
        };
        entries.iter().map(certificate).collect()
    }

    /// The shipped admissions, by name. A certificate is checked where it is used.
    pub fn admissions() -> BTreeMap<&'static str, Admission> {
        read(ADMISSIONS, Admission)
    }
    /// The shipped changes of representation, as `old-new`.
    pub fn migrations() -> BTreeMap<&'static str, Migration> {
        read(MIGRATIONS, Migration)
    }
    /// Programs that no identity can run.
    pub fn refutations() -> BTreeMap<&'static str, Refutation> {
        read(REFUTATIONS, Refutation)
    }
}
