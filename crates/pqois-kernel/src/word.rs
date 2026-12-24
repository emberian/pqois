//! 256-bit words, the registers of verifier programs: `BitVec 256` in the theory.

use std::cmp::Ordering;

/// Bits of a word.
pub const BITS: u32 = 256;

/// A number below `2^256`, least limb first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Word([u64; 4]);

// Methods and not operators, since these wrap around.
#[allow(clippy::should_implement_trait)]
impl Word {
    pub const ZERO: Self = Self([0; 4]);
    pub const ONE: Self = Self([1, 0, 0, 0]);

    /// `2^bit`.
    pub const fn power(bit: u32) -> Self {
        let mut l = [0; 4];
        l[(bit / 64) as usize] = 1 << (bit % 64);
        Self(l)
    }

    pub fn from_le_bytes(bytes: &[u8; 32]) -> Self {
        let mut l = [0; 4];
        for (l, c) in l.iter_mut().zip(bytes.as_chunks().0) {
            *l = u64::from_le_bytes(*c);
        }
        Self(l)
    }

    pub fn to_le_bytes(self) -> [u8; 32] {
        let mut out = [0; 32];
        for (c, l) in out.as_chunks_mut().0.iter_mut().zip(self.0) {
            *c = l.to_le_bytes();
        }
        out
    }

    pub fn is_zero(self) -> bool {
        self == Self::ZERO
    }

    /// The word as a machine number, if it is one.
    pub fn as_u64(self) -> Option<u64> {
        (self.0[1..] == [0; 3]).then_some(self.0[0])
    }

    /// The word modulo `2^64`.
    pub fn low(self) -> u64 {
        self.0[0]
    }

    /// Sum modulo `2^256`, and whether it went past that.
    pub fn overflowing_add(self, other: Self) -> (Self, bool) {
        let (mut out, mut carry) = ([0; 4], false);
        for i in 0..4 {
            let (s, c) = self.0[i].overflowing_add(other.0[i]);
            let (s, d) = s.overflowing_add(u64::from(carry));
            out[i] = s;
            carry = c || d;
        }
        (Self(out), carry)
    }

    pub fn add(self, other: Self) -> Self {
        self.overflowing_add(other).0
    }

    pub fn checked_add(self, other: Self) -> Option<Self> {
        let (s, over) = self.overflowing_add(other);
        (!over).then_some(s)
    }

    /// Difference modulo `2^256`.
    pub fn sub(self, other: Self) -> Self {
        self.add(Self(other.0.map(|l| !l))).add(Self::ONE)
    }

    pub fn checked_sub(self, other: Self) -> Option<Self> {
        (other <= self).then(|| self.sub(other))
    }

    /// Product modulo `2^256`.
    pub fn mul(self, other: Self) -> Self {
        let mut out = [0u64; 4];
        for i in 0..4 {
            let mut carry = 0u128;
            for j in 0..4 - i {
                let t = u128::from(self.0[i]) * u128::from(other.0[j]) + u128::from(out[i + j]) + carry;
                out[i + j] = t as u64;
                carry = t >> 64;
            }
        }
        Self(out)
    }

    pub fn and(self, other: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] & other.0[i]))
    }
    pub fn or(self, other: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] | other.0[i]))
    }
    pub fn xor(self, other: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] ^ other.0[i]))
    }

    /// `self · 2^by` modulo `2^256`.
    pub fn shl(self, by: Self) -> Self {
        self.shifted(by, |l, limbs, bits, i| {
            let at = |k: usize| i.checked_sub(k).map_or(0, |k| l[k]);
            let low = if bits == 0 { 0 } else { at(limbs + 1) >> (64 - bits) };
            (at(limbs) << bits) | low
        })
    }

    /// `self / 2^by`, rounded down.
    pub fn shr(self, by: Self) -> Self {
        self.shifted(by, |l, limbs, bits, i| {
            let at = |k: usize| l.get(i + k).copied().unwrap_or(0);
            let high = if bits == 0 { 0 } else { at(limbs + 1) << (64 - bits) };
            (at(limbs) >> bits) | high
        })
    }

    fn shifted(self, by: Self, limb: impl Fn(&[u64; 4], usize, u32, usize) -> u64) -> Self {
        match by.as_u64() {
            Some(n) if n < u64::from(BITS) => {
                Self(std::array::from_fn(|i| limb(&self.0, (n / 64) as usize, (n % 64) as u32, i)))
            }
            _ => Self::ZERO,
        }
    }

    /// The number in decimal, as the export format writes it.
    pub fn to_decimal(self) -> String {
        const CHUNK: u64 = 10_000_000_000_000_000_000;
        let (mut l, mut chunks) = (self.0, Vec::new());
        while l != [0; 4] {
            let mut rest = 0u128;
            for limb in l.iter_mut().rev() {
                let t = (rest << 64) | u128::from(*limb);
                *limb = (t / u128::from(CHUNK)) as u64;
                rest = t % u128::from(CHUNK);
            }
            chunks.push(rest);
        }
        let Some(top) = chunks.pop() else { return "0".into() };
        chunks.iter().rev().fold(top.to_string(), |s, c| s + &format!("{c:019}"))
    }

    /// The word a decimal numeral writes, if it is below `2^256` and has no needless zero.
    pub fn from_decimal(s: &str) -> Option<Self> {
        if s.is_empty() || (s.len() > 1 && s.starts_with('0')) {
            return None;
        }
        let ten = Self::from(10u64);
        s.bytes().try_fold(Self::ZERO, |n, b| {
            let digit = Self::from(u64::from(b.is_ascii_digit().then(|| b - b'0')?));
            (n <= MAX_TENTH).then(|| n.mul(ten))?.checked_add(digit)
        })
    }
}

/// `(2^256 - 1) / 10`.
const MAX_TENTH: Word =
    Word([0x9999_9999_9999_9999, 0x9999_9999_9999_9999, 0x9999_9999_9999_9999, 0x1999_9999_9999_9999]);

/// A sum of words, as a number: how often it went past `2^256`, and the rest.
pub fn sum(words: impl IntoIterator<Item = Word>) -> (u64, Word) {
    words.into_iter().fold((0, Word::ZERO), |(n, a), b| {
        let (s, over) = a.overflowing_add(b);
        (n + u64::from(over), s)
    })
}

impl From<u64> for Word {
    fn from(n: u64) -> Self {
        Self([n, 0, 0, 0])
    }
}
impl From<u128> for Word {
    fn from(n: u128) -> Self {
        Self([n as u64, (n >> 64) as u64, 0, 0])
    }
}

impl Ord for Word {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.iter().rev().cmp(other.0.iter().rev())
    }
}
impl PartialOrd for Word {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arithmetic_agrees_with_machine_words_and_wraps_at_256_bits() {
        let samples = [0u128, 1, 2, 63, u128::from(u64::MAX), 1 << 64, (1 << 100) + 7, u128::MAX];
        let max = Word::ZERO.sub(Word::ONE);
        for a in samples {
            for b in samples {
                let (x, y) = (Word::from(a), Word::from(b));
                if let Some(s) = a.checked_add(b) {
                    assert_eq!(x.add(y), Word::from(s));
                }
                if let Some(p) = a.checked_mul(b) {
                    assert_eq!(x.mul(y), Word::from(p));
                }
                assert_eq!(x.checked_sub(y), a.checked_sub(b).map(Word::from));
                assert_eq!(x.sub(y).add(y), x);
                assert_eq!(x.cmp(&y), a.cmp(&b));
                assert_eq!((x.and(y), x.or(y), x.xor(y)), (Word::from(a & b), Word::from(a | b), Word::from(a ^ b)));
                // (x + 1)(y + 1) = xy + x + y + 1, past 128 bits as well.
                assert_eq!(x.add(Word::ONE).mul(y.add(Word::ONE)), x.mul(y).add(x).add(y).add(Word::ONE));
                // -1 · x = -x.
                assert_eq!(max.mul(x), Word::ZERO.sub(x));
            }
            for n in 0..=300u64 {
                let (x, n) = (Word::from(a), Word::from(n));
                let p = if n < Word::from(256u64) { Word::power(n.low() as u32) } else { Word::ZERO };
                assert_eq!(x.shl(n), x.mul(p));
                if n < Word::from(128u64) {
                    assert_eq!(x.shr(n), Word::from(a >> n.low()));
                    assert_eq!(x.shl(Word::from(128u64)).shr(n), x.shl(Word::from(128u64).sub(n)));
                }
            }
        }
        assert_eq!(sum([max, Word::ONE, max]), (1, max));
        assert_eq!(max.shl(Word::power(200)), Word::ZERO);
    }

    #[test]
    fn numerals_have_one_form() {
        let max = Word::ZERO.sub(Word::ONE);
        let text = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
        assert_eq!(max.to_decimal(), text);
        assert_eq!(Word::from_decimal(text), Some(max));
        assert_eq!(Word::from_decimal(&text.replace("9935", "9936")), None);
        for w in [Word::ZERO, Word::ONE, Word::power(64), Word::power(255), Word::from(10_000_000_000_000_000_000u64)] {
            assert_eq!(Word::from_decimal(&w.to_decimal()), Some(w));
            assert_eq!(Word::from_le_bytes(&w.to_le_bytes()), w);
        }
        for bad in ["", "00", "01", "-1", "1 ", "1e3"] {
            assert_eq!(Word::from_decimal(bad), None);
        }
    }
}
