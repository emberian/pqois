//! Unimodular multi-good Walrasian clearing: an exact integral equilibrium solver on the prefix
//! network, the `O(M + K)` Legendre–Fenchel certificate verifier it answers to, and the repaired
//! shielded `BIND` / `SETTLE` / `REFUND` settlement engine (`CS-1`, `CS-2`, `CS-3`).
#![forbid(unsafe_code)]

pub mod bridge;
pub mod settle;
pub mod solver;
pub mod unimodular;

use sha3::{
    Digest, Keccak256, Shake256, TurboShake256, TurboShake256Core,
    digest::{ExtendableOutput, Update, XofReader, core_api::CoreWrapper},
};
use std::collections::BTreeMap;

/// 32-byte digest / note commitment / asset identifier.
pub type Hash = [u8; 32];

/// Depth of the 4-ary multi-asset shielded note pool tree (`4^12 = 16,777,216` leaves).
pub const POOL_TREE_DEPTH: usize = 12;

/// Compute `Keccak-256` over concatenated byte slices.
pub fn keccak256(parts: &[&[u8]]) -> Hash {
    let mut hasher = Keccak256::default();
    for part in parts {
        Digest::update(&mut hasher, part);
    }
    hasher.finalize().into()
}

/// Squeeze `out.len()` bytes from `SHAKE256`.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    let mut hasher = Shake256::default();
    for part in parts {
        Update::update(&mut hasher, part);
    }
    hasher.finalize_xof().read(out);
}

/// Squeeze `out.len()` bytes from 12-round `TurboSHAKE256` (domain separator `0x1F`).
pub fn turboshake256(parts: &[&[u8]], out: &mut [u8]) {
    let mut hasher: TurboShake256 = CoreWrapper::from_core(TurboShake256Core::new(0x1f));
    for part in parts {
        Update::update(&mut hasher, part);
    }
    hasher.finalize_xof().read(out);
}

/// Squeeze a 32-byte digest from 12-round `TurboSHAKE256`.
pub fn turboshake256_hash(parts: &[&[u8]]) -> Hash {
    let mut out = [0u8; 32];
    turboshake256(parts, &mut out);
    out
}

/// Consume a fixed-size `N`-byte chunk from the front of `input`.
pub fn take<const N: usize>(input: &mut &[u8]) -> Option<[u8; N]> {
    let (chunk, rest) = input.split_first_chunk()?;
    *input = rest;
    Some(*chunk)
}

/// Unified error type across `pqois-clearing`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClearingError {
    /// Dimension mismatch or zero goods/levels.
    InvalidDimensions,
    /// Arithmetic overflow or negative price/supply where prohibited.
    ArithmeticOutOfBounds,
    /// Concave order tiers were not sorted in non-increasing marginal limit order.
    NonConcaveValuation,
    /// Order basket referenced out-of-range good indices or `start > end`.
    InvalidBasketRange,
    /// Matrix determinant exceeded `{-1, 0, +1}` (outside unimodular boundary).
    NonUnimodularDemand { determinant: i128 },
    /// Order allocation exceeded its lot capacity.
    AllocationExceedsCapacity { order_index: usize },
    /// Dual witness `f_o` did not match exact Legendre–Fenchel indirect utility `f_o(p*)`.
    DualWitnessMismatch {
        order_index: usize,
        got: i128,
        expected: i128,
    },
    /// Primal fill `z_o` failed Fenchel–Young local optimality `u_o(z_o) - z_o <p*, v_o> == f_o(p*)`.
    SuboptimalOrderFill { order_index: usize },
    /// Free disposal had positive leftover units at a strictly positive price (`p_k * d_k != 0`).
    ComplementarySlacknessViolation { good: usize },
    /// Coupled complete-set mint/merge flow `y*` violated capacity or price arbitrage condition.
    VenueFacilityViolation,
    /// Aggregate demand + free disposal did not clear supply `S + y* 1`.
    MarketClearingMismatch {
        good: usize,
        allocated: i128,
        supply: i128,
    },
    /// Global Lyapunov equality `sum_o u_o(z_o) == <p*, S + y* 1> + sum_o f_o(p*)` failed.
    StrongDualityGap,
    /// Certified prices are not the canonical least equilibrium prices: for one good,
    /// `p* - 1` also clears; in general, the least-prefix witness is not a tight spanning tree.
    NotLeastClearingPrice,
    /// No integer allocation clears the book: supply of `good` is negative beyond what sellers
    /// bring and the venue facility may mint.
    InfeasibleSupply { good: usize },
    /// Invalid prime modulus or field element `>= P`.
    InvalidFieldElement,
    /// Invalid market configuration or overflowing worst-case collateral.
    InvalidMarketConfig,
    /// Malformed wire bytes or spare bits nonzero.
    InvalidEncoding,
    /// Note commitment opening or Merkle membership proof failed.
    InvalidNoteOpening,
    /// Nullifier mismatch or double-spend of an already-nullified deposit note.
    NullifierConflict,
    /// Shamir polynomial degree exceeded `f` or share-leaf root `R_o` mismatched.
    BindPolynomialInvalid,
    /// Masked order `Delta_o` or blinding pad `kappa_hat` did not match `DepositTerms`.
    BindOrderMismatch,
    /// Deposit note asset or amount did not equal worst-case collateral `w(L, q, varsigma)` (`CS-1`).
    CollateralMismatch,
    /// Deposit terms `slot_holder_pk` did not match on-record slot holder `eta_o` (`CS-2`).
    SlotHolderMismatch,
    /// Batch lifecycle transition invalid for current state or deadline (`CS-3`).
    InvalidBatchTransition,
    /// Attempted `SETTLE` when only `REFUND` is open, or `REFUND` when `SETTLE` is open (`CS-3`).
    WrongExitForDeposit,
}

// ---------------------------------------------------------------------------
// Mersenne Prime Field `GF(P)` (`P = 8191` unit mode, `P = 524287` block mode)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MersenneField {
    pub p: u32,
}

impl MersenneField {
    pub const UNIT_P: u32 = 8_191; // 2^13 - 1
    pub const BLOCK_P: u32 = 524_287; // 2^19 - 1

    pub fn new(p: u32) -> Result<Self, ClearingError> {
        if !matches!(p, 7 | 31 | 127 | Self::UNIT_P | Self::BLOCK_P) {
            return Err(ClearingError::InvalidFieldElement);
        }
        Ok(Self { p })
    }

    pub const fn room_bits(self) -> u32 {
        self.p.ilog2()
    }

    pub const fn add(self, a: u32, b: u32) -> u32 {
        let s = a + b;
        if s >= self.p { s - self.p } else { s }
    }

    pub const fn sub(self, a: u32, b: u32) -> u32 {
        if a >= b { a - b } else { a + self.p - b }
    }

    pub const fn mul(self, a: u32, b: u32) -> u32 {
        ((a as u64 * b as u64) % (self.p as u64)) as u32
    }

    pub fn pow(self, mut base: u32, mut exp: u32) -> u32 {
        let mut acc = 1u32;
        base %= self.p;
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            exp >>= 1;
        }
        acc
    }

    pub fn inv(self, x: u32) -> Result<u32, ClearingError> {
        if x == 0 || x >= self.p {
            return Err(ClearingError::InvalidFieldElement);
        }
        Ok(self.pow(x, self.p - 2))
    }

    /// Evaluate polynomial `coeffs[0] + coeffs[1] * x + ... + coeffs[d] * x^d mod P` via Horner's rule.
    pub fn eval_poly(self, coeffs: &[u32], x: u32) -> Result<u32, ClearingError> {
        if x >= self.p || coeffs.iter().any(|&c| c >= self.p) {
            return Err(ClearingError::InvalidFieldElement);
        }
        let mut acc = 0u32;
        for &c in coeffs.iter().rev() {
            acc = self.add(self.mul(acc, x), c);
        }
        Ok(acc)
    }

    /// Reconstruct `Phi(0)` from `>= d + 1` distinct points `(alpha_j, y_j)` via Lagrange interpolation.
    pub fn interpolate_at_zero(self, points: &[(u32, u32)]) -> Result<u32, ClearingError> {
        if points.is_empty() {
            return Err(ClearingError::InvalidFieldElement);
        }
        let mut acc = 0u32;
        for (i, &(xi, yi)) in points.iter().enumerate() {
            if xi == 0 || xi >= self.p || yi >= self.p {
                return Err(ClearingError::InvalidFieldElement);
            }
            let mut num = 1u32;
            let mut den = 1u32;
            for (j, &(xj, _)) in points.iter().enumerate() {
                if i != j {
                    if xi == xj || xj >= self.p {
                        return Err(ClearingError::InvalidFieldElement);
                    }
                    // (0 - x_j) / (x_i - x_j)
                    num = self.mul(num, self.sub(0, xj));
                    den = self.mul(den, self.sub(xi, xj));
                }
            }
            let li0 = self.mul(num, self.inv(den)?);
            acc = self.add(acc, self.mul(yi, li0));
        }
        Ok(acc)
    }
}

// ---------------------------------------------------------------------------
// 4-ary TurboSHAKE256 Trees (`root4_padded` for `R_o` & `SparsePoolTree4` depth 12)
// ---------------------------------------------------------------------------

pub const ZERO_POOL_LEAF: Hash = [0u8; 32];

pub fn hash4_node(c0: &Hash, c1: &Hash, c2: &Hash, c3: &Hash) -> Hash {
    turboshake256_hash(&[b"pqtr/pool5/node4/v1", c0, c1, c2, c3])
}

/// Fold `leaves` in 4-ary chunks padded with `ZERO_POOL_LEAF` at each level.
/// For `n = 100` validator leaves, levels have `25 + 7 + 2 + 1 = 35` inner 4-ary hash calls,
/// matching `clearing-settlement.md` §2.3 verbatim.
pub fn root4_padded(leaves: &[Hash]) -> Hash {
    if leaves.is_empty() {
        return ZERO_POOL_LEAF;
    }
    let mut cur = leaves.to_vec();
    while cur.len() > 1 {
        cur = cur
            .chunks(4)
            .map(|chunk| {
                let c0 = chunk.first().unwrap_or(&ZERO_POOL_LEAF);
                let c1 = chunk.get(1).unwrap_or(&ZERO_POOL_LEAF);
                let c2 = chunk.get(2).unwrap_or(&ZERO_POOL_LEAF);
                let c3 = chunk.get(3).unwrap_or(&ZERO_POOL_LEAF);
                hash4_node(c0, c1, c2, c3)
            })
            .collect();
    }
    cur[0]
}

/// Inclusion path in a fixed-depth 4-ary [`SparsePoolTree4`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path4 {
    pub leaf_index: u32,
    /// At each level `0..DEPTH`, the 3 sibling hashes in child-slot order excluding `(idx & 3)`.
    pub siblings: Vec<[Hash; 3]>,
}

impl Path4 {
    pub fn verify(&self, expected_root: &Hash, depth: usize, leaf: Hash) -> bool {
        if self.siblings.len() != depth {
            return false;
        }
        if depth < 16 && (self.leaf_index as u64) >= (1u64 << (2 * depth)) {
            return false;
        }
        let mut idx = self.leaf_index;
        let mut acc = leaf;
        for sibs in &self.siblings {
            let child_slot = (idx & 3) as usize;
            let children = match child_slot {
                0 => [&acc, &sibs[0], &sibs[1], &sibs[2]],
                1 => [&sibs[0], &acc, &sibs[1], &sibs[2]],
                2 => [&sibs[0], &sibs[1], &acc, &sibs[2]],
                _ => [&sibs[0], &sibs[1], &sibs[2], &acc],
            };
            acc = hash4_node(children[0], children[1], children[2], children[3]);
            idx >>= 2;
        }
        &acc == expected_root
    }
}

/// Sparse 4-ary Merkle tree of depth `POOL_TREE_DEPTH = 12` (`4^12 = 16,777,216` notes).
#[derive(Clone, Debug)]
pub struct SparsePoolTree4 {
    depth: usize,
    next_index: u32,
    /// Non-empty nodes indexed by `(level_from_bottom, node_index)`.
    nodes: Vec<BTreeMap<u32, Hash>>,
    empty_at_level: Vec<Hash>,
}

impl SparsePoolTree4 {
    pub fn new_pool12() -> Self {
        Self::with_depth(POOL_TREE_DEPTH)
    }

    pub fn with_depth(depth: usize) -> Self {
        assert!((1..=15).contains(&depth));
        let mut empty_at_level = Vec::with_capacity(depth + 1);
        empty_at_level.push(ZERO_POOL_LEAF);
        for d in 0..depth {
            let prev = empty_at_level[d];
            empty_at_level.push(hash4_node(&prev, &prev, &prev, &prev));
        }
        Self {
            depth,
            next_index: 0,
            nodes: vec![BTreeMap::new(); depth + 1],
            empty_at_level,
        }
    }

    pub fn len(&self) -> u32 {
        self.next_index
    }

    pub fn is_empty(&self) -> bool {
        self.next_index == 0
    }

    /// Number of leaves that can still be appended.
    pub fn remaining_capacity(&self) -> u64 {
        (1u64 << (2 * self.depth)) - u64::from(self.next_index)
    }

    fn node_at(&self, level: usize, index: u32) -> Hash {
        self.nodes[level]
            .get(&index)
            .copied()
            .unwrap_or(self.empty_at_level[level])
    }

    pub fn root(&self) -> Hash {
        self.node_at(self.depth, 0)
    }

    pub fn append(&mut self, commitment: Hash) -> Result<u32, ClearingError> {
        let cap = 1u64 << (2 * self.depth);
        if u64::from(self.next_index) >= cap {
            return Err(ClearingError::ArithmeticOutOfBounds);
        }
        let leaf_idx = self.next_index;
        self.next_index += 1;
        let mut idx = leaf_idx;
        self.nodes[0].insert(idx, commitment);
        for lvl in 0..self.depth {
            let parent_idx = idx >> 2;
            let base = parent_idx << 2;
            let c0 = self.node_at(lvl, base);
            let c1 = self.node_at(lvl, base + 1);
            let c2 = self.node_at(lvl, base + 2);
            let c3 = self.node_at(lvl, base + 3);
            let parent = hash4_node(&c0, &c1, &c2, &c3);
            self.nodes[lvl + 1].insert(parent_idx, parent);
            idx = parent_idx;
        }
        Ok(leaf_idx)
    }

    pub fn prove(&self, leaf_index: u32) -> Option<Path4> {
        if leaf_index >= self.next_index {
            return None;
        }
        let mut idx = leaf_index;
        let mut siblings = Vec::with_capacity(self.depth);
        for lvl in 0..self.depth {
            let base = (idx >> 2) << 2;
            let child_slot = idx & 3;
            let mut triple = [ZERO_POOL_LEAF; 3];
            let mut out_pos = 0usize;
            for offset in 0..4u32 {
                if offset != child_slot {
                    triple[out_pos] = self.node_at(lvl, base + offset);
                    out_pos += 1;
                }
            }
            siblings.push(triple);
            idx >>= 2;
        }
        Some(Path4 {
            leaf_index,
            siblings,
        })
    }
}
