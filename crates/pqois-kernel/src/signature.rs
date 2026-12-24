//! The signatures that open a cell's keys: the theory's `keyOf`, and a holder's side of it.
//!
//! A key is the root of a tree over `2^32` one-time keys, one for each sequence number of the cell. The
//! witnesses seal one step for each number, so a holder who signs one step for each number uses each
//! one-time key once, also when the sealed step is refused. A holder makes a window of the one-time keys
//! and fills the rest of the tree with words that open nothing, and moves to another key, by the state it
//! signs, before the window ends.

use crate::program::Oracle;
use crate::word::Word;
use pqois_witness::keccak256;
use zeroize::Zeroizing;

/// Chains of a one-time signature: 64 digits and 3 of their checksum.
const CHAINS: usize = 67;
/// Hashes of a whole chain.
const STEPS: u64 = 15;
/// Levels of the tree.
const LEVELS: usize = 32;
/// Words of a signature on the tape `auth`.
pub const SIGNATURE_WORDS: usize = CHAINS + LEVELS;

fn digits(digest: Word) -> [u64; CHAINS] {
    let nibble = |x: Word, i: usize| x.shr(Word::from(4 * i as u64)).low() & 15;
    let mut d = [0; CHAINS];
    for (i, d) in d.iter_mut().enumerate().take(64) {
        *d = nibble(digest, i);
    }
    let checksum = Word::from(d[..64].iter().map(|d| STEPS - d).sum::<u64>());
    for i in 64..CHAINS {
        d[i] = nibble(checksum, i - 64);
    }
    d
}

/// The hashes `from..to` of chain `i`.
fn climb(o: &dyn Oracle, seq: Word, i: usize, x: Word, from: u64, to: u64) -> Word {
    let base = seq.mul(Word::from(65_536u64)).add(Word::from(i as u64 * 256));
    (from..to).fold(x, |x, j| o.hash(x, base.add(Word::from(j))))
}

fn leaf(o: &dyn Oracle, ends: impl Iterator<Item = Word>) -> Word {
    ends.fold(Word::ZERO, |a, end| o.hash(a, end))
}

/// The key that a signature opens for a digest at a sequence number.
pub fn key_of(o: &dyn Oracle, seq: Word, digest: Word, signature: &[Word]) -> Word {
    let at = |i: usize| signature.get(i).copied().unwrap_or_default();
    let d = digits(digest);
    let leaf = leaf(o, (0..CHAINS).map(|i| climb(o, seq, i, at(i), d[i], STEPS)));
    (0..LEVELS).fold(leaf, |x, i| {
        let sibling = at(CHAINS + i);
        let left = seq.shr(Word::from(i as u64)).low() & 1 == 0;
        if left { o.hash(x, sibling) } else { o.hash(sibling, x) }
    })
}

/// A holder's key: `2^height` one-time keys, for the sequence numbers from `first`, a multiple of that.
pub struct SigningKey {
    seed: Zeroizing<[u8; 32]>,
    first: u64,
    /// The levels of the window's subtree, leaves first.
    levels: Vec<Vec<Word>>,
    key: Word,
    /// The last number signed for, and the digest.
    signed: Option<(u64, Word)>,
}

impl SigningKey {
    /// `None` when the window does not start at a multiple of its size or leaves the tree.
    pub fn new(o: &dyn Oracle, seed: Zeroizing<[u8; 32]>, first: u64, height: u32) -> Option<Self> {
        let size = 1u64.checked_shl(height).filter(|s| height <= 20 && first.is_multiple_of(*s))?;
        if first.checked_add(size)? > 1 << LEVELS {
            return None;
        }
        let mut k = Self { seed, first, levels: vec![], key: Word::ZERO, signed: None };
        let one_time = |seq: u64| leaf(o, (0..CHAINS).map(|i| climb(o, Word::from(seq), i, k.secret(seq, i), 0, STEPS)));
        let mut level: Vec<Word> = (first..first + size).map(one_time).collect();
        while level.len() > 1 {
            let above = level.as_chunks().0.iter().map(|&[a, b]| o.hash(a, b)).collect();
            k.levels.push(std::mem::replace(&mut level, above));
        }
        k.levels.push(level);
        k.key = (height as usize..LEVELS).fold(k.levels[height as usize][0], |x, i| {
            if first >> i & 1 == 0 { o.hash(x, k.filler(i)) } else { o.hash(k.filler(i), x) }
        });
        Some(k)
    }

    fn secret(&self, seq: u64, chain: usize) -> Word {
        let chain = (chain as u32).to_le_bytes();
        Word::from_le_bytes(&keccak256(&[b"pqois/v1/kernel/one-time", &self.seed[..], &seq.to_le_bytes(), &chain]))
    }
    fn filler(&self, level: usize) -> Word {
        Word::from_le_bytes(&keccak256(&[b"pqois/v1/kernel/filler", &self.seed[..], &(level as u32).to_le_bytes()]))
    }

    pub fn key(&self) -> Word {
        self.key
    }

    /// Sign the digest of the cell's step `seq`. `None` for a number outside the window, one already passed,
    /// or a second digest for the same number: two would let anyone sign a third.
    pub fn sign(&mut self, o: &dyn Oracle, seq: u64, digest: Word) -> Option<Vec<Word>> {
        let index = usize::try_from(seq.checked_sub(self.first)?).ok().filter(|i| *i < self.levels[0].len())?;
        if self.signed.is_some_and(|(s, d)| s > seq || s == seq && d != digest) {
            return None;
        }
        self.signed = Some((seq, digest));
        let d = digits(digest);
        let chains = (0..CHAINS).map(|i| climb(o, Word::from(seq), i, self.secret(seq, i), 0, d[i]));
        let height = self.levels.len() - 1;
        let siblings = (0..LEVELS).map(|i| if i < height { self.levels[i][index >> i ^ 1] } else { self.filler(i) });
        Some(chains.chain(siblings).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::Keccak;

    #[test]
    fn a_signature_opens_its_key_for_one_step() {
        let o = Keccak::alone();
        let mut k = SigningKey::new(&o, Zeroizing::new([7; 32]), 8, 2).unwrap();
        let d = Word::from_le_bytes(&[0x5A; 32]);
        for seq in 8..12u64 {
            let s = k.sign(&o, seq, d).unwrap();
            assert_eq!(s.len(), SIGNATURE_WORDS);
            assert_eq!(key_of(&o, Word::from(seq), d, &s), k.key());
            // Another number, another digest, another word anywhere.
            assert_ne!(key_of(&o, Word::from(seq ^ 1), d, &s), k.key());
            for bit in [0, 1, 77, 255] {
                assert_ne!(key_of(&o, Word::from(seq), d.xor(Word::power(bit)), &s), k.key());
            }
            for i in [0, 63, 66, 67, 98] {
                let mut t = s.clone();
                t[i] = t[i].add(Word::ONE);
                assert_ne!(key_of(&o, Word::from(seq), d, &t), k.key());
            }
        }
        // Once for each number, in order.
        assert!(k.sign(&o, 11, d).is_some());
        assert!(k.sign(&o, 11, Word::ONE).is_none() && k.sign(&o, 10, d).is_none());
        assert!(k.sign(&o, 12, d).is_none() && k.sign(&o, 7, d).is_none());
        for (first, height) in [(1, 1), (1 << 32, 0), (0, 21)] {
            assert!(SigningKey::new(&o, Zeroizing::new([7; 32]), first, height).is_none());
        }
    }
}
