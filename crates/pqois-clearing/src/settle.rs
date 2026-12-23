//! Exact shielded pool settlement relations (`Note5Commit`, `DepositTerms`, `BindRelation`,
//! `SettleRelation`, `RefundRelation`) and the `SettlementLedger` state machine closing
//! all three 23 December audit vulnerabilities (`CS-1`, `CS-2`, `CS-3`).

use crate::{
    ClearingError, Hash, MersenneField, POOL_TREE_DEPTH, Path4, SparsePoolTree4, keccak256,
    root4_padded, shake256, take, turboshake256_hash,
};
use std::collections::{BTreeMap, BTreeSet};

/// Canonical empty-output commitment used for the second output slot (`cm_G`) on a `REFUND`.
pub fn empty_output_commitment() -> Hash {
    turboshake256_hash(&[b"DRGPN5\x01/empty-output"])
}

/// Exact 135-byte single-block `TurboSHAKE256` shielded note commitment (`clearing-settlement.md` §1.1):
/// `TurboSHAKE256("DRGPN5\x01" || asset_id:32 || amount:u64_le || owner_root:32 || app_tag:32 || salt:24)`.
pub fn note5_commit(
    asset_id: &Hash,
    amount: u64,
    owner_root: &Hash,
    app_tag: &Hash,
    salt: &[u8; 24],
) -> Hash {
    let mut block = [0u8; 135];
    block[..7].copy_from_slice(b"DRGPN5\x01");
    block[7..39].copy_from_slice(asset_id);
    block[39..47].copy_from_slice(&amount.to_le_bytes());
    block[47..79].copy_from_slice(owner_root);
    block[79..111].copy_from_slice(app_tag);
    block[111..135].copy_from_slice(salt);
    turboshake256_hash(&[&block])
}

/// Shielded pool note preimage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Note5 {
    pub asset_id: Hash,
    pub amount: u64,
    pub owner_root: Hash,
    pub app_tag: Hash,
    pub salt: [u8; 24],
}

impl Note5 {
    pub fn commitment(&self) -> Hash {
        note5_commit(
            &self.asset_id,
            self.amount,
            &self.owner_root,
            &self.app_tag,
            &self.salt,
        )
    }
}

/// Order digit decomposition and packing parameters (`function-release-rs` `Shape`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrderShape {
    pub price_bits: u32,
    pub digit_bits: u32,
    pub qty_bits: usize,
    pub field: MersenneField,
}

impl OrderShape {
    pub fn unit_256() -> Self {
        Self {
            price_bits: 8,
            digit_bits: 2,
            qty_bits: 0,
            field: MersenneField {
                p: MersenneField::UNIT_P,
            },
        }
    }

    pub fn block_256_q8() -> Self {
        Self {
            price_bits: 8,
            digit_bits: 2,
            qty_bits: 8,
            field: MersenneField {
                p: MersenneField::BLOCK_P,
            },
        }
    }

    /// Structural bounds every other method relies on: a supported Mersenne field, non-zero
    /// digit width, shift-safe bit counts (`qty_bits < 64`, `price_bits <= 32`, `digit_bits <= 31`),
    /// and an order that packs into one field element.
    pub fn validate(&self) -> Result<(), ClearingError> {
        MersenneField::new(self.field.p)?;
        if self.price_bits == 0
            || self.price_bits > 32
            || self.digit_bits == 0
            || self.digit_bits > 31
            || self.qty_bits >= 64
            || self.order_bits() > self.field.room_bits() as usize
        {
            return Err(ClearingError::InvalidMarketConfig);
        }
        Ok(())
    }

    /// `2^qty_bits - 1` lots (`1` in unit mode), saturating at `u64::MAX` for `qty_bits >= 64`.
    pub fn max_quantity(&self) -> u64 {
        if self.qty_bits == 0 {
            1
        } else {
            u32::try_from(self.qty_bits)
                .ok()
                .and_then(|bits| 1u64.checked_shl(bits))
                .map_or(u64::MAX, |top| top - 1)
        }
    }

    /// Big-endian price digit widths; empty for the invalid `digit_bits == 0`.
    pub fn digit_widths(&self) -> Vec<u32> {
        let mut rem = self.price_bits;
        let mut out = Vec::new();
        while rem > 0 && self.digit_bits > 0 {
            let w = rem.min(self.digit_bits);
            out.push(w);
            rem -= w;
        }
        out
    }

    pub fn order_bits(&self) -> usize {
        self.price_bits as usize + 1 + self.qty_bits
    }

    pub fn payload_len(&self) -> usize {
        self.order_bits().div_ceil(8)
    }

    /// Bit offsets `(element_index, bit_shift)` packing `(digits, side, qty_bits)` into `GF(P)`.
    /// In both `unit_256` (`room = 12 >= 9`) and `block_256_q8` (`room = 18 >= 17`), all fields
    /// pack cleanly into a single `GF(P)` element (`element_index == 0`).
    pub fn packing_offsets(&self) -> Result<Vec<u32>, ClearingError> {
        self.validate()?;
        let mut used = 0u32;
        let mut offsets = Vec::new();
        for w in self
            .digit_widths()
            .into_iter()
            .chain(std::iter::repeat_n(1u32, 1 + self.qty_bits))
        {
            offsets.push(used);
            used += w;
        }
        Ok(offsets)
    }

    /// Pack `(digits, side, qty_bits)` into a single `GF(P)` element `Phi_0(0)`.
    pub fn pack_fields(&self, fields: &MaskedOrderFields) -> Result<u32, ClearingError> {
        self.validate()?;
        let widths = self.digit_widths();
        if fields.digits.len() != widths.len()
            || fields.side > 1
            || fields.qty_bits.len() != self.qty_bits
        {
            return Err(ClearingError::InvalidEncoding);
        }
        let offsets = self.packing_offsets()?;
        let mut acc = 0u32;
        for ((&d, &w), &shift) in fields.digits.iter().zip(&widths).zip(&offsets) {
            if d >= (1u32 << w) {
                return Err(ClearingError::InvalidEncoding);
            }
            acc |= d << shift;
        }
        let side_shift = offsets[widths.len()];
        acc |= fields.side << side_shift;
        for (i, &qb) in fields.qty_bits.iter().enumerate() {
            if qb > 1 {
                return Err(ClearingError::InvalidEncoding);
            }
            acc |= qb << offsets[widths.len() + 1 + i];
        }
        if acc >= self.field.p {
            return Err(ClearingError::InvalidFieldElement);
        }
        Ok(acc)
    }

    /// Unpack `Phi_0(0)` into `(rho_digits, beta_side, r_qty_bits)`, rejecting any nonzero spare bits!
    pub fn unpack_fields(&self, packed: u32) -> Result<MaskedOrderFields, ClearingError> {
        self.validate()?;
        if packed >= self.field.p {
            return Err(ClearingError::InvalidFieldElement);
        }
        let total_bits = self.order_bits() as u32;
        if (packed >> total_bits) != 0 {
            return Err(ClearingError::InvalidEncoding);
        }
        let widths = self.digit_widths();
        let offsets = self.packing_offsets()?;
        let digits: Vec<u32> = widths
            .iter()
            .zip(&offsets)
            .map(|(&w, &shift)| (packed >> shift) & ((1u32 << w) - 1))
            .collect();
        let side = (packed >> offsets[widths.len()]) & 1;
        let qty_bits: Vec<u32> = (0..self.qty_bits)
            .map(|i| (packed >> offsets[widths.len() + 1 + i]) & 1)
            .collect();
        Ok(MaskedOrderFields {
            digits,
            side,
            qty_bits,
        })
    }
}

/// Decomposed order, random mask, or masked difference `Delta_o`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskedOrderFields {
    pub digits: Vec<u32>,
    pub side: u32,
    pub qty_bits: Vec<u32>,
}

impl MaskedOrderFields {
    pub fn from_order(
        shape: &OrderShape,
        limit_level: u64,
        side_sell: bool,
        quantity: u64,
    ) -> Result<Self, ClearingError> {
        shape.validate()?;
        if limit_level >= (1u64 << shape.price_bits) {
            return Err(ClearingError::InvalidEncoding);
        }
        if shape.qty_bits == 0 {
            if quantity != 1 {
                return Err(ClearingError::InvalidEncoding);
            }
        } else if quantity > shape.max_quantity() {
            return Err(ClearingError::InvalidEncoding);
        }
        let mut left = shape.price_bits;
        let digits = shape
            .digit_widths()
            .into_iter()
            .map(|w| {
                left -= w;
                ((limit_level >> left) as u32) & ((1u32 << w) - 1)
            })
            .collect();
        let qty_bits = (0..shape.qty_bits)
            .map(|i| ((quantity >> i) & 1) as u32)
            .collect();
        Ok(Self {
            digits,
            side: u32::from(side_sell),
            qty_bits,
        })
    }

    /// Compute `Delta_o = order.minus(shape, random_mask)` (`Fields::minus` in `mask.rs`).
    pub fn minus(&self, shape: &OrderShape, mask: &Self) -> Self {
        let digits = self
            .digits
            .iter()
            .zip(&mask.digits)
            .zip(shape.digit_widths())
            .map(|((&a, &b), w)| a.wrapping_sub(b) & ((1u32 << w) - 1))
            .collect();
        let qty_bits = self
            .qty_bits
            .iter()
            .zip(&mask.qty_bits)
            .map(|(&a, &b)| a ^ b)
            .collect();
        Self {
            digits,
            side: self.side ^ mask.side,
            qty_bits,
        }
    }

    /// Reconstruct `(limit_level, quantity, side_sell)` from `(Delta_o, random_mask)`
    /// (`clearing-settlement.md` §2.3 Statement 4):
    /// `L_d = (Delta_d + rho_d) mod 2^{w_d}`, `varsigma = Delta_side ^ beta`, `q_i = Delta_{q,i} ^ r_i`.
    pub fn invert_with_mask(
        &self,
        shape: &OrderShape,
        mask: &Self,
    ) -> Result<(u64, u64, bool), ClearingError> {
        shape.validate()?;
        let widths = shape.digit_widths();
        if self.digits.len() != widths.len()
            || mask.digits.len() != widths.len()
            || self.side > 1
            || mask.side > 1
            || self.qty_bits.len() != shape.qty_bits
            || mask.qty_bits.len() != shape.qty_bits
        {
            return Err(ClearingError::InvalidEncoding);
        }
        let mut limit_level = 0u64;
        for ((&del, &rho), w) in self.digits.iter().zip(&mask.digits).zip(widths) {
            if del >= (1u32 << w) || rho >= (1u32 << w) {
                return Err(ClearingError::InvalidEncoding);
            }
            let digit = (del + rho) & ((1u32 << w) - 1);
            limit_level = (limit_level << w) | u64::from(digit);
        }
        let side_sell = (self.side ^ mask.side) == 1;
        let quantity = if shape.qty_bits == 0 {
            1u64
        } else {
            let mut q = 0u64;
            for (i, (&dq, &rq)) in self.qty_bits.iter().zip(&mask.qty_bits).enumerate() {
                if dq > 1 || rq > 1 {
                    return Err(ClearingError::InvalidEncoding);
                }
                q |= u64::from(dq ^ rq) << i;
            }
            q
        };
        Ok((limit_level, quantity, side_sell))
    }

    pub fn encode(&self, shape: &OrderShape) -> Result<Vec<u8>, ClearingError> {
        shape.validate()?;
        let widths = shape.digit_widths();
        if self.digits.len() != widths.len()
            || self.side > 1
            || self.qty_bits.len() != shape.qty_bits
        {
            return Err(ClearingError::InvalidEncoding);
        }
        let mut out = vec![0u8; shape.payload_len()];
        let mut bit_at = 0usize;
        let pairs = self
            .digits
            .iter()
            .copied()
            .zip(widths)
            .chain(std::iter::once((self.side, 1)))
            .chain(self.qty_bits.iter().copied().map(|b| (b, 1)));
        for (val, width) in pairs {
            if val >= (1u32 << width) {
                return Err(ClearingError::InvalidEncoding);
            }
            for b in 0..width {
                out[bit_at / 8] |= (((val >> b) & 1) as u8) << (bit_at % 8);
                bit_at += 1;
            }
        }
        Ok(out)
    }

    /// Strict decoding: rejects wrong byte length OR any nonzero spare high bits.
    pub fn decode(shape: &OrderShape, bytes: &[u8]) -> Result<Self, ClearingError> {
        shape.validate()?;
        if bytes.len() != shape.payload_len() {
            return Err(ClearingError::InvalidEncoding);
        }
        let mut bit_at = 0usize;
        let mut read_bits = |w: u32| -> u32 {
            let mut v = 0u32;
            for b in 0..w {
                let bit = (bytes[bit_at / 8] >> (bit_at % 8)) & 1;
                v |= u32::from(bit) << b;
                bit_at += 1;
            }
            v
        };
        let digits: Vec<u32> = shape.digit_widths().into_iter().map(&mut read_bits).collect();
        let side = read_bits(1);
        let qty_bits: Vec<u32> = (0..shape.qty_bits).map(|_| read_bits(1)).collect();
        let decoded = Self {
            digits,
            side,
            qty_bits,
        };
        if decoded.encode(shape)?.as_slice() != bytes {
            return Err(ClearingError::InvalidEncoding);
        }
        Ok(decoded)
    }
}

/// Market definition `M = (a_M, a_G, N, pi, u, shape, mode, T_res, T_post, committee, pool_scope)` (§1.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MarketParams {
    pub money_asset: Hash,
    pub goods_asset: Hash,
    pub price_table: Vec<u64>,
    pub lot_atoms: u64,
    pub shape: OrderShape,
    pub mode_tag: u8,
    pub result_deadline: u64,
    pub post_window: u64,
    pub committee_id: Hash,
    pub pool_scope: Hash,
}

impl MarketParams {
    pub fn validate(&self) -> Result<(), ClearingError> {
        self.shape.validate()?;
        let n = self.price_table.len();
        if n == 0
            || n as u64 > (1u64 << self.shape.price_bits)
            || self.money_asset == self.goods_asset
            || self.lot_atoms == 0
        {
            return Err(ClearingError::InvalidMarketConfig);
        }
        if self.result_deadline.checked_add(self.post_window).is_none() {
            return Err(ClearingError::InvalidMarketConfig);
        }
        for pair in self.price_table.windows(2) {
            if pair[0] > pair[1] {
                return Err(ClearingError::InvalidMarketConfig);
            }
        }
        // Check `2 * pi(N - 1) * Q < 2^64` and `u * Q < 2^64` (§1.2).
        let q_max = u128::from(self.shape.max_quantity());
        let top_pi = u128::from(*self.price_table.last().expect("non-empty"));
        if 2u128.saturating_mul(top_pi).saturating_mul(q_max) > u128::from(u64::MAX)
            || u128::from(self.lot_atoms).saturating_mul(q_max) > u128::from(u64::MAX)
        {
            return Err(ClearingError::InvalidMarketConfig);
        }
        Ok(())
    }

    /// `mid = keccak256("pqtr/settle/market/v1" || a_M || a_G || N || pi_table || u || b || mode || committee || scope)`.
    pub fn market_id(&self) -> Hash {
        let mut pi_bytes = Vec::with_capacity(self.price_table.len() * 8);
        for &p in &self.price_table {
            pi_bytes.extend_from_slice(&p.to_le_bytes());
        }
        keccak256(&[
            b"pqtr/settle/market/v1",
            &self.money_asset,
            &self.goods_asset,
            &(self.price_table.len() as u64).to_le_bytes(),
            &pi_bytes,
            &self.lot_atoms.to_le_bytes(),
            &(self.shape.qty_bits as u64).to_le_bytes(),
            &[self.mode_tag],
            &self.committee_id,
            &self.pool_scope,
        ])
    }

    /// Worst-case collateral `(A(varsigma), w(L, q, varsigma))` (§1.2):
    /// buyer (`side_sell == false`): `(a_M, pi(L) * q)`; seller (`side_sell == true`): `(a_G, u * q)`.
    pub fn worst_case_collateral(
        &self,
        limit_level: u64,
        quantity: u64,
        side_sell: bool,
    ) -> Result<(Hash, u64), ClearingError> {
        self.validate()?;
        if (limit_level as usize) >= self.price_table.len() {
            return Err(ClearingError::InvalidEncoding);
        }
        if self.shape.qty_bits == 0 && quantity != 1 {
            return Err(ClearingError::InvalidEncoding);
        }
        if quantity > self.shape.max_quantity() {
            return Err(ClearingError::InvalidEncoding);
        }
        if side_sell {
            let amt = self
                .lot_atoms
                .checked_mul(quantity)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            Ok((self.goods_asset, amt))
        } else {
            let pi_l = self.price_table[limit_level as usize];
            let amt = pi_l
                .checked_mul(quantity)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            Ok((self.money_asset, amt))
        }
    }
}

/// Exact 184-byte deposit terms `T = (mid:32, b:8, kappa:8, L:8, q:8, varsigma:8, eta:32, omega:32, sigma_M:24, sigma_G:24)` (§2.2).
/// Binding `slot_holder_pk` (`eta`) closes **CS-2** deposit squatting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepositTerms {
    pub market_id: Hash,
    pub batch_id: u64,
    pub pad_kappa: u32,
    pub limit_level: u64,
    pub quantity: u64,
    pub side_sell: bool,
    pub slot_holder_pk: Hash,
    pub payout_owner: Hash,
    pub salt_money: [u8; 24],
    pub salt_goods: [u8; 24],
}

impl DepositTerms {
    pub const BYTE_LEN: usize = 184;

    pub fn encode_184(&self) -> [u8; Self::BYTE_LEN] {
        let mut out = [0u8; Self::BYTE_LEN];
        out[0..32].copy_from_slice(&self.market_id);
        out[32..40].copy_from_slice(&self.batch_id.to_le_bytes());
        out[40..48].copy_from_slice(&(self.pad_kappa as u64).to_le_bytes());
        out[48..56].copy_from_slice(&self.limit_level.to_le_bytes());
        out[56..64].copy_from_slice(&self.quantity.to_le_bytes());
        out[64..72].copy_from_slice(&u64::from(self.side_sell).to_le_bytes());
        out[72..104].copy_from_slice(&self.slot_holder_pk);
        out[104..136].copy_from_slice(&self.payout_owner);
        out[136..160].copy_from_slice(&self.salt_money);
        out[160..184].copy_from_slice(&self.salt_goods);
        out
    }

    pub fn decode_184(mut bytes: &[u8]) -> Result<Self, ClearingError> {
        if bytes.len() != Self::BYTE_LEN {
            return Err(ClearingError::InvalidEncoding);
        }
        let b = &mut bytes;
        let market_id = take(b).unwrap();
        let batch_id = u64::from_le_bytes(take(b).unwrap());
        let kappa_u64 = u64::from_le_bytes(take(b).unwrap());
        let pad_kappa = u32::try_from(kappa_u64).map_err(|_| ClearingError::InvalidEncoding)?;
        let limit_level = u64::from_le_bytes(take(b).unwrap());
        let quantity = u64::from_le_bytes(take(b).unwrap());
        let side_u64 = u64::from_le_bytes(take(b).unwrap());
        let side_sell = match side_u64 {
            0 => false,
            1 => true,
            _ => return Err(ClearingError::InvalidEncoding),
        };
        let slot_holder_pk = take(b).unwrap();
        let payout_owner = take(b).unwrap();
        let salt_money = take(b).unwrap();
        let salt_goods = take(b).unwrap();
        Ok(Self {
            market_id,
            batch_id,
            pad_kappa,
            limit_level,
            quantity,
            side_sell,
            slot_holder_pk,
            payout_owner,
            salt_money,
            salt_goods,
        })
    }

    /// `termsTag(T) = TurboSHAKE256("pqtr/settle/T/v1" || T.encode_184())` (two Keccak blocks).
    pub fn terms_tag(&self) -> Hash {
        turboshake256_hash(&[b"pqtr/settle/T/v1", &self.encode_184()])
    }
}

/// Derive validator `j`'s 24-byte leaf salt from the ticket's ML-KEM shared secret `K_j` (§2.2):
/// `s_j = SHAKE256("pqtr/frel/v2/settle-salt" || K_j || b || o)[0..24]`.
pub fn derive_validator_leaf_salt(kem_shared_secret: &[u8; 32], batch_id: u64, slot_id: u32) -> [u8; 24] {
    let mut salt = [0u8; 24];
    shake256(
        &[
            b"pqtr/frel/v2/settle-salt",
            kem_shared_secret,
            &batch_id.to_le_bytes(),
            &slot_id.to_le_bytes(),
        ],
        &mut salt,
    );
    salt
}

/// Compute validator `j`'s salted share commitment leaf `l_j` (§2.2, `1 <= validator_index <= n`):
/// `l_j = TurboSHAKE256("pqtr/settle/leaf/v1" || b || o || j || Phi_0(alpha_j) || Phi_1(alpha_j) || s_j)`.
pub fn share_leaf_hash(
    batch_id: u64,
    slot_id: u32,
    validator_index_1based: u32,
    share_packed_order: u32,
    share_pad: u32,
    salt: &[u8; 24],
) -> Hash {
    turboshake256_hash(&[
        b"pqtr/settle/leaf/v1",
        &batch_id.to_le_bytes(),
        &slot_id.to_le_bytes(),
        &validator_index_1based.to_le_bytes(),
        &share_packed_order.to_le_bytes(),
        &share_pad.to_le_bytes(),
        salt,
    ])
}

// ---------------------------------------------------------------------------
// `BIND` Relation Verifier (§2.3 Statements 1–7, Lemma B)
// ---------------------------------------------------------------------------

/// Public inputs to `BIND(mid, b, o, eta_o, Delta_o, kappa_hat_o, cm_D, R_o)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BindPublic {
    pub market_id: Hash,
    pub batch_id: u64,
    pub slot_id: u32,
    pub slot_holder_pk: Hash,
    pub delta_encoded: Vec<u8>,
    pub kappa_hat: u32,
    pub cm_deposit: Hash,
    pub shares_root_r_o: Hash,
}

/// Private witness to `BIND`: deposit note opening, degree-`<= f` polynomials `(Phi_0, Phi_1)`, and `n` salts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BindWitness {
    pub asset_id: Hash,
    pub amount: u64,
    pub terms: DepositTerms,
    pub deposit_salt: [u8; 24],
    pub phi0_coeffs: Vec<u32>,
    pub phi1_coeffs: Vec<u32>,
    pub leaf_salts: Vec<[u8; 24]>,
}

/// Verify all 7 clauses of `BindRelation` (§2.3) and return the `n` validator share leaves `l_1..l_n`.
pub fn verify_bind_relation(
    pub_in: &BindPublic,
    wit: &BindWitness,
    market: &MarketParams,
    f_threshold: usize,
    validator_alphas: &[u32],
) -> Result<Vec<Hash>, ClearingError> {
    market.validate()?;
    let n = validator_alphas.len();
    let field = market.shape.field;
    if n <= 2 * f_threshold
        || wit.leaf_salts.len() != n
        || pub_in.market_id != market.market_id()
        || pub_in.kappa_hat >= field.p
    {
        return Err(ClearingError::InvalidMarketConfig);
    }

    // Clause 1: `cm_D == note5Commit(A, w, T.payout_owner, termsTag(T), s_D)` with `T.mid == mid`, `T.b == b`.
    let t = &wit.terms;
    if t.market_id != pub_in.market_id
        || t.batch_id != pub_in.batch_id
        || t.pad_kappa >= field.p
    {
        return Err(ClearingError::BindOrderMismatch);
    }
    let expected_cm = note5_commit(
        &wit.asset_id,
        wit.amount,
        &t.payout_owner,
        &t.terms_tag(),
        &wit.deposit_salt,
    );
    if expected_cm != pub_in.cm_deposit {
        return Err(ClearingError::InvalidNoteOpening);
    }

    // Clause 2: `deg(Phi_0) <= f`, `deg(Phi_1) <= f`, and `R_o == Root4(l_1..l_n)`.
    if wit.phi0_coeffs.is_empty()
        || wit.phi0_coeffs.len() > f_threshold + 1
        || wit.phi1_coeffs.is_empty()
        || wit.phi1_coeffs.len() > f_threshold + 1
    {
        return Err(ClearingError::BindPolynomialInvalid);
    }
    let mut seen_alphas = BTreeSet::new();
    let mut leaves = Vec::with_capacity(n);
    for (idx, &alpha_j) in validator_alphas.iter().enumerate() {
        if alpha_j == 0 || alpha_j >= field.p || !seen_alphas.insert(alpha_j) {
            return Err(ClearingError::InvalidFieldElement);
        }
        let y0 = field.eval_poly(&wit.phi0_coeffs, alpha_j)?;
        let y1 = field.eval_poly(&wit.phi1_coeffs, alpha_j)?;
        leaves.push(share_leaf_hash(
            pub_in.batch_id,
            pub_in.slot_id,
            (idx + 1) as u32,
            y0,
            y1,
            &wit.leaf_salts[idx],
        ));
    }
    if root4_padded(&leaves) != pub_in.shares_root_r_o {
        return Err(ClearingError::BindPolynomialInvalid);
    }

    // Clause 3: `Phi_0(0)` unpacks cleanly via `OrderShape::unpack_fields` with zero spare bits.
    let phi0_zero = wit.phi0_coeffs[0];
    let random_mask = market.shape.unpack_fields(phi0_zero)?;

    // Clause 4: `(T.L, T.q, T.varsigma)` is the exact order inverting `Delta_o` under `random_mask`.
    let delta_fields = MaskedOrderFields::decode(&market.shape, &pub_in.delta_encoded)?;
    let (inv_l, inv_q, inv_sell) = delta_fields.invert_with_mask(&market.shape, &random_mask)?;
    if inv_l != t.limit_level || inv_q != t.quantity || inv_sell != t.side_sell {
        return Err(ClearingError::BindOrderMismatch);
    }

    // Clause 5: `T.kappa == (kappa_hat + Phi_1(0)) mod P`.
    let phi1_zero = wit.phi1_coeffs[0];
    if phi1_zero >= field.p || field.add(pub_in.kappa_hat, phi1_zero) != t.pad_kappa {
        return Err(ClearingError::BindOrderMismatch);
    }

    // Clause 6: `(A, w) == (A(T.varsigma), w(T.L, T.q, T.varsigma))`.
    let (req_asset, req_amount) =
        market.worst_case_collateral(t.limit_level, t.quantity, t.side_sell)?;
    if wit.asset_id != req_asset || wit.amount != req_amount {
        return Err(ClearingError::CollateralMismatch);
    }

    // Clause 7 (CS-2 repair): `T.eta == eta_o` (binds deposit strictly to this slot's holder key!).
    if t.slot_holder_pk != pub_in.slot_holder_pk {
        return Err(ClearingError::SlotHolderMismatch);
    }

    Ok(leaves)
}

// ---------------------------------------------------------------------------
// `SETTLE` and `REFUND` Relations (§2.4 Statements 1–4, Closing `CS-1`)
// ---------------------------------------------------------------------------

/// Public deposit nullifier `nf = TurboSHAKE256("pqtr/settle/nf/v1" || cm_D || pool_scope)`.
pub fn settle_nullifier(cm_deposit: &Hash, pool_scope: &Hash) -> Hash {
    turboshake256_hash(&[b"pqtr/settle/nf/v1", cm_deposit, pool_scope])
}

/// Private opening + depth-12 4-ary pool membership witness for `SETTLE` and `REFUND`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DepositOpeningWitness {
    pub asset_id: Hash,
    pub amount: u64,
    pub terms: DepositTerms,
    pub deposit_salt: [u8; 24],
    pub pool_path: Path4,
}

/// Public inputs for `SETTLE` (`kind = SETTLE`, §2.4 Statement 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettlePublic {
    pub pool_root: Hash,
    pub pool_scope: Hash,
    pub cm_deposit: Hash,
    pub nullifier: Hash,
    pub market_id: Hash,
    pub batch_id: u64,
    pub clearing_price_p_star: u64,
    pub opened_z: u32,
    pub kappa_hat: u32,
    pub cm_money: Hash,
    pub cm_goods: Hash,
}

/// Public inputs for `REFUND` (`kind = REFUND`, §2.4 Statement 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefundPublic {
    pub pool_root: Hash,
    pub pool_scope: Hash,
    pub cm_deposit: Hash,
    pub nullifier: Hash,
    pub market_id: Hash,
    pub batch_id: u64,
    pub cm_refund: Hash,
    pub cm_empty_second: Hash,
}

fn verify_deposit_membership_and_nullifier(
    pool_root: &Hash,
    pool_scope: &Hash,
    cm_deposit: &Hash,
    nullifier: &Hash,
    market_id: &Hash,
    batch_id: u64,
    wit: &DepositOpeningWitness,
) -> Result<(), ClearingError> {
    if &wit.terms.market_id != market_id || wit.terms.batch_id != batch_id {
        return Err(ClearingError::BindOrderMismatch);
    }
    let recomputed_cm = note5_commit(
        &wit.asset_id,
        wit.amount,
        &wit.terms.payout_owner,
        &wit.terms.terms_tag(),
        &wit.deposit_salt,
    );
    if &recomputed_cm != cm_deposit {
        return Err(ClearingError::InvalidNoteOpening);
    }
    if !wit
        .pool_path
        .verify(pool_root, POOL_TREE_DEPTH, *cm_deposit)
    {
        return Err(ClearingError::InvalidNoteOpening);
    }
    if &settle_nullifier(cm_deposit, pool_scope) != nullifier {
        return Err(ClearingError::NullifierConflict);
    }
    Ok(())
}

/// Total fill rule `Order::read` (`clearing-settlement.md` §2.4 Statement 3):
/// defined in `[0, q]` for EVERY `opened_z` in `[0, P)` so an honest trader in `M_b` can ALWAYS settle.
pub fn compute_total_order_fill(
    field: MersenneField,
    limit_level: u64,
    quantity: u64,
    pad_kappa: u32,
    clearing_price_p_star: u64,
    opened_z: u32,
    kappa_hat: u32,
) -> Result<u64, ClearingError> {
    if pad_kappa >= field.p || opened_z >= field.p || kappa_hat >= field.p {
        return Err(ClearingError::InvalidFieldElement);
    }
    if limit_level > clearing_price_p_star {
        Ok(quantity)
    } else if limit_level < clearing_price_p_star {
        Ok(0)
    } else {
        let v = u64::from(field.sub(field.add(opened_z, kappa_hat), pad_kappa));
        if v <= quantity { Ok(v) } else { Ok(0) }
    }
}

/// Compute exact integer payouts `(money_atoms, goods_atoms)` for `(T, p*, fill_x)`.
pub fn compute_payout_amounts(
    market: &MarketParams,
    limit_level: u64,
    quantity: u64,
    side_sell: bool,
    clearing_price_p_star: u64,
    fill_x: u64,
) -> Result<(u64, u64), ClearingError> {
    market.validate()?;
    if (limit_level as usize) >= market.price_table.len()
        || (clearing_price_p_star as usize) >= market.price_table.len()
        || fill_x > quantity
    {
        return Err(ClearingError::ArithmeticOutOfBounds);
    }
    let pi_l = i128::from(market.price_table[limit_level as usize]);
    let pi_p = i128::from(market.price_table[clearing_price_p_star as usize]);
    let u = i128::from(market.lot_atoms);
    let q = i128::from(quantity);
    let x = i128::from(fill_x);
    let overflow = || ClearingError::ArithmeticOutOfBounds;
    let delta = if side_sell { x - q } else { x };
    let base_money = if side_sell {
        0
    } else {
        pi_l.checked_mul(q).ok_or_else(overflow)?
    };
    let base_goods = if side_sell {
        u.checked_mul(q).ok_or_else(overflow)?
    } else {
        0
    };
    let money = pi_p
        .checked_mul(delta)
        .and_then(|paid| base_money.checked_sub(paid))
        .ok_or_else(overflow)?;
    let goods = u
        .checked_mul(delta)
        .and_then(|got| base_goods.checked_add(got))
        .ok_or_else(overflow)?;
    let money_u64 = u64::try_from(money).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
    let goods_u64 = u64::try_from(goods).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
    Ok((money_u64, goods_u64))
}

/// Whether a deposit can pass `SETTLE` once listed: its terms carry an in-field pad and its note
/// holds exactly the worst-case collateral of a well-formed order. Every deposit admitted by
/// `BIND` satisfies this; only a committee that skips `BIND` can list one that does not.
pub fn deposit_is_settleable(
    market: &MarketParams,
    asset_id: &Hash,
    amount: u64,
    terms: &DepositTerms,
) -> bool {
    terms.pad_kappa < market.shape.field.p
        && market.worst_case_collateral(terms.limit_level, terms.quantity, terms.side_sell)
            == Ok((*asset_id, amount))
}

/// Verify `SettleRelation` (§2.4 Statement 3), returning the two new standard (`app_tag = 0`)
/// payout notes `(note_money, note_goods)`.
///
/// Explicitly re-verifies `A == A(T.varsigma)` and `w == w(T.L, T.q, T.varsigma)` inside `SETTLE`
/// (**CS-1 repair**), so even a `> f` corrupt committee listing an under-funded dust deposit in
/// `M_b` can never mint value via `SETTLE`.
pub fn verify_settle_relation(
    pub_in: &SettlePublic,
    wit: &DepositOpeningWitness,
    market: &MarketParams,
) -> Result<(Note5, Note5), ClearingError> {
    market.validate()?;
    if pub_in.pool_scope != market.pool_scope || pub_in.market_id != market.market_id() {
        return Err(ClearingError::InvalidMarketConfig);
    }
    verify_deposit_membership_and_nullifier(
        &pub_in.pool_root,
        &pub_in.pool_scope,
        &pub_in.cm_deposit,
        &pub_in.nullifier,
        &pub_in.market_id,
        pub_in.batch_id,
        wit,
    )?;

    let t = &wit.terms;
    // CS-1 defense-in-depth check inside SETTLE:
    let (req_asset, req_amount) =
        market.worst_case_collateral(t.limit_level, t.quantity, t.side_sell)?;
    if wit.asset_id != req_asset || wit.amount != req_amount {
        return Err(ClearingError::CollateralMismatch);
    }

    let fill_x = compute_total_order_fill(
        market.shape.field,
        t.limit_level,
        t.quantity,
        t.pad_kappa,
        pub_in.clearing_price_p_star,
        pub_in.opened_z,
        pub_in.kappa_hat,
    )?;
    let (money, goods) = compute_payout_amounts(
        market,
        t.limit_level,
        t.quantity,
        t.side_sell,
        pub_in.clearing_price_p_star,
        fill_x,
    )?;

    let note_m = Note5 {
        asset_id: market.money_asset,
        amount: money,
        owner_root: t.payout_owner,
        app_tag: [0u8; 32],
        salt: t.salt_money,
    };
    let note_g = Note5 {
        asset_id: market.goods_asset,
        amount: goods,
        owner_root: t.payout_owner,
        app_tag: [0u8; 32],
        salt: t.salt_goods,
    };
    if note_m.commitment() != pub_in.cm_money || note_g.commitment() != pub_in.cm_goods {
        return Err(ClearingError::InvalidNoteOpening);
    }
    Ok((note_m, note_g))
}

/// Verify `RefundRelation` (§2.4 Statement 4), returning the single standard (`app_tag = 0`)
/// refund note.
///
/// **CS-1 repair:** Refunds strictly `(wit.asset_id, wit.amount)` read from the deposit note's
/// OWN committed opening and reads NOTHING of `T`'s order `(L, q, varsigma)`, so an unconfirmed
/// zero-amount or dust deposit claiming a billion-lot order in `T` can never mint value!
pub fn verify_refund_relation(
    pub_in: &RefundPublic,
    wit: &DepositOpeningWitness,
) -> Result<Note5, ClearingError> {
    verify_deposit_membership_and_nullifier(
        &pub_in.pool_root,
        &pub_in.pool_scope,
        &pub_in.cm_deposit,
        &pub_in.nullifier,
        &pub_in.market_id,
        pub_in.batch_id,
        wit,
    )?;
    if pub_in.cm_empty_second != empty_output_commitment() {
        return Err(ClearingError::InvalidNoteOpening);
    }
    let refund_note = Note5 {
        asset_id: wit.asset_id,
        amount: wit.amount,
        owner_root: wit.terms.payout_owner,
        app_tag: [0u8; 32],
        salt: wit.terms.salt_money,
    };
    if refund_note.commitment() != pub_in.cm_refund {
        return Err(ClearingError::InvalidNoteOpening);
    }
    Ok(refund_note)
}

// ---------------------------------------------------------------------------
// On-Chain Result List `M_b` & Full `SettlementLedger` State Machine (`CS-2`, `CS-3`)
// ---------------------------------------------------------------------------

/// One live slot entry `E_o = (o, cm_D, z_o, kappa_hat_o)` inside the explicit result list `M_b` (§2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiveSlotEntry {
    pub slot_id: u32,
    pub cm_deposit: Hash,
    pub opened_z: u32,
    pub kappa_hat: u32,
}

pub fn extend_live_list_hash(prev_chain_hash: &Hash, entry: &LiveSlotEntry) -> Hash {
    keccak256(&[
        b"pqtr/settle/live-entry/v1",
        prev_chain_hash,
        &entry.slot_id.to_le_bytes(),
        &entry.cm_deposit,
        &entry.opened_z.to_le_bytes(),
        &entry.kappa_hat.to_le_bytes(),
    ])
}

pub fn hash_live_list(entries: &[LiveSlotEntry]) -> Hash {
    let mut h = [0u8; 32];
    for e in entries {
        h = extend_live_list_hash(&h, e);
    }
    h
}

/// Certified batch summary `RES_b = (mid, b, p*, B, h(M_b))` signed by `>= 2f + 1` validators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertifiedBatchResult {
    pub market_id: Hash,
    pub batch_id: u64,
    pub clearing_price_p_star: u64,
    pub live_count_b: u32,
    pub entries_chain_hash: Hash,
}

/// Reservation and string state on the committee side for one slot of batch `b`.
#[derive(Clone, Debug)]
pub struct SlotReservation {
    pub slot_id: u32,
    pub holder_pk: Hash,
    pub cm_deposit: Hash,
    pub posted_string: Option<(Vec<u8>, u32, Hash)>,
    pub holder_signed: bool,
    pub confirming_validators: BTreeSet<usize>,
}

/// Pool-chain lifecycle of batch `b` (§2.4 `RESULT` -> `POST` -> `FINAL` / `DEAD`, closing **CS-3**).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BatchResolutionState {
    /// No `RES_b` or `STOP_b` posted yet.
    Open,
    /// `RESULT(RES_b)` accepted before `T_res`; accepting `POST(b, entries)` up to `T_res + T_post`.
    Posting {
        res: CertifiedBatchResult,
        running_hash: Hash,
        last_slot_id: Option<u32>,
        posted_count: u32,
        entries_by_deposit: BTreeMap<Hash, LiveSlotEntry>,
    },
    /// `FINAL(b)` verified `running_hash == h(M_b)` and `posted_count == B` before `T_res + T_post`.
    Resolved {
        clearing_price_p_star: u64,
        entries_by_deposit: BTreeMap<Hash, LiveSlotEntry>,
    },
    /// `DEAD(b)` triggered by `STOP_b` or timeout after `T_res` / `T_res + T_post`.
    Dead,
}

/// End-to-end reference state machine for shielded pool deposits, non-blocking `holder`-bound
/// slot admission (`CS-2`), explicit-list batch resolution (`CS-3`), `SETTLE` / `REFUND` (`CS-1`),
/// and exact §3.2 Theorem S2 vault conservation checking.
pub struct SettlementLedger {
    pub market: MarketParams,
    pub f_threshold: usize,
    pub validator_alphas: Vec<u32>,
    pub pool_tree: SparsePoolTree4,
    pub finalized_roots: BTreeSet<Hash>,
    pub spent_nullifiers: BTreeSet<Hash>,
    pub vault_balances: BTreeMap<Hash, u128>,
    /// Tracked unspent notes (`cm -> (Note5, Option<DepositTerms>)`) for Theorem S2 invariant verification.
    unspent_notes: BTreeMap<Hash, (Note5, Option<DepositTerms>)>,
    /// Every commitment ever appended. Commitments are unique pool-wide, so a commitment names
    /// exactly one leaf and `unspent_notes` is a faithful view of the tree.
    appended_commitments: BTreeSet<Hash>,
    pub batch_slots: BTreeMap<u64, Vec<SlotReservation>>,
    pub batch_states: BTreeMap<u64, BatchResolutionState>,
}

impl SettlementLedger {
    pub fn new(
        market: MarketParams,
        f_threshold: usize,
        validator_alphas: Vec<u32>,
    ) -> Result<Self, ClearingError> {
        market.validate()?;
        if validator_alphas.len() <= 2 * f_threshold {
            return Err(ClearingError::InvalidMarketConfig);
        }
        let pool_tree = SparsePoolTree4::new_pool12();
        let mut finalized_roots = BTreeSet::new();
        finalized_roots.insert(pool_tree.root());
        Ok(Self {
            market,
            f_threshold,
            validator_alphas,
            pool_tree,
            finalized_roots,
            spent_nullifiers: BTreeSet::new(),
            vault_balances: BTreeMap::new(),
            unspent_notes: BTreeMap::new(),
            appended_commitments: BTreeSet::new(),
            batch_slots: BTreeMap::new(),
            batch_states: BTreeMap::new(),
        })
    }

    /// Check, before any mutation, that `new_commitments` are pairwise distinct, never appended
    /// before, and fit in the tree.
    fn ensure_appendable(&self, new_commitments: &[Hash]) -> Result<(), ClearingError> {
        for (i, cm) in new_commitments.iter().enumerate() {
            if self.appended_commitments.contains(cm) || new_commitments[..i].contains(cm) {
                return Err(ClearingError::NullifierConflict);
            }
        }
        if self.pool_tree.remaining_capacity() < new_commitments.len() as u64 {
            return Err(ClearingError::ArithmeticOutOfBounds);
        }
        Ok(())
    }

    fn append_note(&mut self, cm: Hash, note: Note5, terms: Option<DepositTerms>) -> Result<u32, ClearingError> {
        let idx = self.pool_tree.append(cm)?;
        self.appended_commitments.insert(cm);
        self.unspent_notes.insert(cm, (note, terms));
        Ok(idx)
    }

    /// Mint an initial ordinary (`app_tag = 0`) note backed 1:1 by tokens deposited into the pool vault.
    pub fn shield_ordinary_note(
        &mut self,
        asset_id: Hash,
        amount: u64,
        owner_root: Hash,
        salt: [u8; 24],
    ) -> Result<(u32, Hash), ClearingError> {
        let note = Note5 {
            asset_id,
            amount,
            owner_root,
            app_tag: [0u8; 32],
            salt,
        };
        let cm = note.commitment();
        self.ensure_appendable(&[cm])?;
        let idx = self.append_note(cm, note, None)?;
        self.finalized_roots.insert(self.pool_tree.root());
        *self.vault_balances.entry(asset_id).or_insert(0) += u128::from(amount);
        Ok((idx, cm))
    }

    /// Execute a 1-in-2-out zero-fee shielded JoinSplit spending an ordinary (`app_tag == 0`) note
    /// to create a typed deposit note `out0` (`app_tag = termsTag(terms)`) and ordinary change `out1`.
    /// Notice: JoinSplit itself does NOT constrain `terms` against `deposit_amount` — that was the
    /// attack surface of **CS-1**!
    pub fn create_deposit_joinsplit(
        &mut self,
        input_cm: Hash,
        deposit_amount: u64,
        terms: DepositTerms,
        deposit_salt: [u8; 24],
        change_salt: [u8; 24],
    ) -> Result<(u32, Hash, u32, Hash), ClearingError> {
        let (in_note, in_terms) = self
            .unspent_notes
            .get(&input_cm)
            .copied()
            .ok_or(ClearingError::InvalidNoteOpening)?;
        if in_note.app_tag != [0u8; 32] || in_terms.is_some() {
            return Err(ClearingError::InvalidNoteOpening);
        }
        if deposit_amount > in_note.amount || self.spent_nullifiers.contains(&input_cm) {
            return Err(ClearingError::ArithmeticOutOfBounds);
        }

        let dep_note = Note5 {
            asset_id: in_note.asset_id,
            amount: deposit_amount,
            owner_root: terms.payout_owner,
            app_tag: terms.terms_tag(),
            salt: deposit_salt,
        };
        let change_note = Note5 {
            asset_id: in_note.asset_id,
            amount: in_note.amount - deposit_amount,
            owner_root: in_note.owner_root,
            app_tag: [0u8; 32],
            salt: change_salt,
        };
        let cm_dep = dep_note.commitment();
        let cm_chg = change_note.commitment();
        self.ensure_appendable(&[cm_dep, cm_chg])?;
        self.spent_nullifiers.insert(input_cm);
        self.unspent_notes.remove(&input_cm);
        let idx_dep = self.append_note(cm_dep, dep_note, Some(terms))?;
        let idx_chg = self.append_note(cm_chg, change_note, None)?;
        self.finalized_roots.insert(self.pool_tree.root());
        Ok((idx_dep, cm_dep, idx_chg, cm_chg))
    }

    /// Reserve a slot naming `cm_deposit` (**CS-2 repair**: ANY number of reservations may name
    /// the same public `cm_deposit` without being refused on sight!).
    pub fn reserve_slot(&mut self, batch_id: u64, holder_pk: Hash, cm_deposit: Hash) -> u32 {
        let slots = self.batch_slots.entry(batch_id).or_default();
        let slot_id = slots.len() as u32;
        slots.push(SlotReservation {
            slot_id,
            holder_pk,
            cm_deposit,
            posted_string: None,
            holder_signed: false,
            confirming_validators: BTreeSet::new(),
        });
        slot_id
    }

    /// Post masked order string `(Delta_o, kappa_hat_o, R_o)` signed by the slot's `holder_pk`.
    /// Accepted once per slot.
    pub fn post_order_string(
        &mut self,
        batch_id: u64,
        slot_id: u32,
        delta_encoded: Vec<u8>,
        kappa_hat: u32,
        shares_root_r_o: Hash,
        holder_signed: bool,
    ) -> Result<(), ClearingError> {
        let _ = MaskedOrderFields::decode(&self.market.shape, &delta_encoded)?;
        if kappa_hat >= self.market.shape.field.p {
            return Err(ClearingError::InvalidFieldElement);
        }
        let slot = self
            .batch_slots
            .get_mut(&batch_id)
            .and_then(|s| s.get_mut(slot_id as usize))
            .ok_or(ClearingError::InvalidBatchTransition)?;
        // One string per slot: validator confirmations attest to the string they checked, so
        // replacing it afterwards would carry them over to a string nobody verified.
        if slot.posted_string.is_some() {
            return Err(ClearingError::InvalidBatchTransition);
        }
        slot.posted_string = Some((delta_encoded, kappa_hat, shares_root_r_o));
        slot.holder_signed = holder_signed;
        Ok(())
    }

    /// Validator `validator_idx` (`0..n`) executes admission checks (a)–(e) (§2.2):
    /// checks finalized membership of `cm_D`, verifies `BIND` (including `T.eta == slot.holder_pk`),
    /// checks `R_o`, and checks `l_{j}` against its own shares `(own_share_order, own_share_pad)` and `K_j`.
    #[allow(clippy::too_many_arguments)]
    pub fn validator_confirm_slot(
        &mut self,
        batch_id: u64,
        slot_id: u32,
        validator_idx: usize,
        finalized_pool_root: &Hash,
        pool_path: &Path4,
        bind_witness: &BindWitness,
        own_share_packed_order: u32,
        own_share_pad: u32,
        kem_shared_secret: &[u8; 32],
    ) -> Result<(), ClearingError> {
        if validator_idx >= self.validator_alphas.len()
            || !self.finalized_roots.contains(finalized_pool_root)
        {
            return Err(ClearingError::InvalidNoteOpening);
        }
        let slot = self
            .batch_slots
            .get(&batch_id)
            .and_then(|s| s.get(slot_id as usize))
            .ok_or(ClearingError::InvalidBatchTransition)?;
        let (delta_encoded, kappa_hat, shares_root_r_o) = slot
            .posted_string
            .as_ref()
            .ok_or(ClearingError::InvalidBatchTransition)?
            .clone();

        // Check (b): `cm_D` is in a finalized pool tree root.
        if !pool_path.verify(finalized_pool_root, POOL_TREE_DEPTH, slot.cm_deposit) {
            return Err(ClearingError::InvalidNoteOpening);
        }

        // Check (c) & (d): verify `BIND` on `(mid, b, o, eta_o, Delta_o, kappa_hat_o, cm_D, R_o)`.
        let bind_pub = BindPublic {
            market_id: self.market.market_id(),
            batch_id,
            slot_id,
            slot_holder_pk: slot.holder_pk,
            delta_encoded,
            kappa_hat,
            cm_deposit: slot.cm_deposit,
            shares_root_r_o,
        };
        let leaves = verify_bind_relation(
            &bind_pub,
            bind_witness,
            &self.market,
            self.f_threshold,
            &self.validator_alphas,
        )?;

        // Check (e): `l_j` matches validator `j`'s own shares and ML-KEM derived salt `s_j`.
        let expected_salt = derive_validator_leaf_salt(kem_shared_secret, batch_id, slot_id);
        let own_leaf = share_leaf_hash(
            batch_id,
            slot_id,
            (validator_idx + 1) as u32,
            own_share_packed_order,
            own_share_pad,
            &expected_salt,
        );
        if leaves[validator_idx] != own_leaf {
            return Err(ClearingError::BindPolynomialInvalid);
        }

        self.batch_slots
            .get_mut(&batch_id)
            .unwrap()
            .get_mut(slot_id as usize)
            .unwrap()
            .confirming_validators
            .insert(validator_idx);
        Ok(())
    }

    /// Consensus slot decision (§2.2 Decision, **CS-2 repair**):
    /// A slot is live iff its string is well-formed, `holder_signed`, `>= 2f + 1` validators
    /// confirmed, AND no earlier live slot in `batch_id` named the same `cm_deposit`.
    /// Unconfirmed squatter slots are blank and displace nothing!
    pub fn decide_live_slots(&self, batch_id: u64) -> Vec<u32> {
        let Some(slots) = self.batch_slots.get(&batch_id) else {
            return Vec::new();
        };
        let mut claimed_deposits = BTreeSet::new();
        let mut live = Vec::new();
        for s in slots {
            if s.posted_string.is_some()
                && s.holder_signed
                && s.confirming_validators.len() >= 2 * self.f_threshold + 1
                && claimed_deposits.insert(s.cm_deposit)
            {
                live.push(s.slot_id);
            }
        }
        live
    }

    /// Instruction `RESULT(RES_b)` (§2.4): accepted once strictly before `T_res`.
    pub fn post_result(
        &mut self,
        now: u64,
        res: CertifiedBatchResult,
    ) -> Result<(), ClearingError> {
        if res.market_id != self.market.market_id()
            || (res.clearing_price_p_star as usize) >= self.market.price_table.len()
            || now >= self.market.result_deadline
        {
            return Err(ClearingError::InvalidBatchTransition);
        }
        let state = self
            .batch_states
            .entry(res.batch_id)
            .or_insert(BatchResolutionState::Open);
        if *state != BatchResolutionState::Open {
            return Err(ClearingError::InvalidBatchTransition);
        }
        *state = BatchResolutionState::Posting {
            res,
            running_hash: [0u8; 32],
            last_slot_id: None,
            posted_count: 0,
            entries_by_deposit: BTreeMap::new(),
        };
        Ok(())
    }

    /// Instruction `POST(b, entries)` (§2.4): strictly before `T_res + T_post`, anyone appends
    /// entries of `M_b` in strict slot order, atomically rejecting out-of-order slots, duplicate
    /// `cm_D` entries, or out-of-field `opened_z >= P` / `kappa_hat >= P` (preventing CS-3
    /// liveness lockup in `SETTLE`). Past the window only `DEAD(b)` can move the batch.
    pub fn post_live_entries(
        &mut self,
        now: u64,
        batch_id: u64,
        entries: &[LiveSlotEntry],
    ) -> Result<(), ClearingError> {
        if now >= self.market.result_deadline + self.market.post_window {
            return Err(ClearingError::InvalidBatchTransition);
        }
        let field_p = self.market.shape.field.p;
        let Some(BatchResolutionState::Posting {
            running_hash,
            last_slot_id,
            posted_count,
            entries_by_deposit,
            ..
        }) = self.batch_states.get_mut(&batch_id)
        else {
            return Err(ClearingError::InvalidBatchTransition);
        };
        // Pre-validate atomically before mutating any state.
        let mut check_last = *last_slot_id;
        let mut batch_seen_cm = BTreeSet::new();
        for entry in entries {
            if entry.opened_z >= field_p || entry.kappa_hat >= field_p {
                return Err(ClearingError::InvalidFieldElement);
            }
            if let Some(prev_slot) = check_last
                && entry.slot_id <= prev_slot
            {
                return Err(ClearingError::InvalidBatchTransition);
            }
            if entries_by_deposit.contains_key(&entry.cm_deposit)
                || !batch_seen_cm.insert(entry.cm_deposit)
            {
                return Err(ClearingError::InvalidBatchTransition);
            }
            check_last = Some(entry.slot_id);
        }
        for entry in entries {
            *running_hash = extend_live_list_hash(running_hash, entry);
            *last_slot_id = Some(entry.slot_id);
            *posted_count += 1;
            entries_by_deposit.insert(entry.cm_deposit, *entry);
        }
        Ok(())
    }

    /// Instruction `FINAL(b)` (§2.4, **CS-3 repair**): accepted before `T_res + T_post` ONLY when
    /// the posted entries' hash chain equals `h(M_b)` and `posted_count == B`.
    pub fn finalize_batch(&mut self, now: u64, batch_id: u64) -> Result<(), ClearingError> {
        if now >= self.market.result_deadline + self.market.post_window {
            return Err(ClearingError::InvalidBatchTransition);
        }
        let Some(BatchResolutionState::Posting {
            res,
            running_hash,
            posted_count,
            entries_by_deposit,
            ..
        }) = self.batch_states.get(&batch_id)
        else {
            return Err(ClearingError::InvalidBatchTransition);
        };
        if *running_hash != res.entries_chain_hash || *posted_count != res.live_count_b {
            return Err(ClearingError::InvalidBatchTransition);
        }
        let resolved = BatchResolutionState::Resolved {
            clearing_price_p_star: res.clearing_price_p_star,
            entries_by_deposit: entries_by_deposit.clone(),
        };
        self.batch_states.insert(batch_id, resolved);
        Ok(())
    }

    /// Instruction `DEAD(b)` (§2.4, **CS-3 repair**): anyone may mark `b` dead upon a certified
    /// `STOP_b` (when not yet `Resolved`) OR once `now >= T_res + T_post` while `b` is not `Resolved`
    /// (or `now >= T_res` if no `RESULT` was posted).
    pub fn mark_batch_dead(
        &mut self,
        now: u64,
        batch_id: u64,
        certified_stop: bool,
    ) -> Result<(), ClearingError> {
        let cur = self
            .batch_states
            .get(&batch_id)
            .cloned()
            .unwrap_or(BatchResolutionState::Open);
        match cur {
            BatchResolutionState::Resolved { .. } => Err(ClearingError::InvalidBatchTransition),
            BatchResolutionState::Dead => Ok(()),
            BatchResolutionState::Open => {
                if certified_stop || now >= self.market.result_deadline {
                    self.batch_states
                        .insert(batch_id, BatchResolutionState::Dead);
                    Ok(())
                } else {
                    Err(ClearingError::InvalidBatchTransition)
                }
            }
            BatchResolutionState::Posting { .. } => {
                if certified_stop || now >= self.market.result_deadline + self.market.post_window {
                    self.batch_states
                        .insert(batch_id, BatchResolutionState::Dead);
                    Ok(())
                } else {
                    Err(ClearingError::InvalidBatchTransition)
                }
            }
        }
    }

    /// Instruction `SETTLE`: spends a deposit note listed in a `Resolved` batch's `M_b` and
    /// appends two standard (`app_tag = 0`) payout notes `(cm_M, cm_G)`.
    pub fn execute_settle(
        &mut self,
        batch_id: u64,
        pub_in: &SettlePublic,
        wit: &DepositOpeningWitness,
    ) -> Result<(Note5, Note5), ClearingError> {
        if !self.finalized_roots.contains(&pub_in.pool_root) {
            return Err(ClearingError::InvalidNoteOpening);
        }
        if self.spent_nullifiers.contains(&pub_in.nullifier) {
            return Err(ClearingError::NullifierConflict);
        }
        let Some(BatchResolutionState::Resolved {
            clearing_price_p_star,
            entries_by_deposit,
        }) = self.batch_states.get(&batch_id)
        else {
            return Err(ClearingError::WrongExitForDeposit);
        };
        let Some(entry) = entries_by_deposit.get(&pub_in.cm_deposit) else {
            return Err(ClearingError::WrongExitForDeposit);
        };
        if pub_in.clearing_price_p_star != *clearing_price_p_star
            || pub_in.opened_z != entry.opened_z
            || pub_in.kappa_hat != entry.kappa_hat
            || pub_in.batch_id != batch_id
        {
            return Err(ClearingError::InvalidBatchTransition);
        }

        let (note_m, note_g) = verify_settle_relation(pub_in, wit, &self.market)?;
        self.ensure_appendable(&[pub_in.cm_money, pub_in.cm_goods])?;
        self.spent_nullifiers.insert(pub_in.nullifier);
        self.unspent_notes.remove(&pub_in.cm_deposit);
        self.append_note(pub_in.cm_money, note_m, None)?;
        self.append_note(pub_in.cm_goods, note_g, None)?;
        self.finalized_roots.insert(self.pool_tree.root());
        Ok((note_m, note_g))
    }

    /// Instruction `REFUND`: spends a deposit note and mints one standard note equal to `D`'s own
    /// `(A, w)` when `b` is `Dead`, when `b` is `Resolved` and `cm_D` has NO entry in `M_b`, or
    /// when `b` is `Resolved`, `cm_D` IS listed, but the deposit is not settleable
    /// ([`deposit_is_settleable`]). The last case is reachable only through a committee that
    /// lists a deposit `BIND` would have refused; without it that note could leave by neither
    /// `SETTLE` nor `REFUND` while still counting as an exercisable claim on the vault.
    pub fn execute_refund(
        &mut self,
        batch_id: u64,
        pub_in: &RefundPublic,
        wit: &DepositOpeningWitness,
    ) -> Result<Note5, ClearingError> {
        if !self.finalized_roots.contains(&pub_in.pool_root)
            || pub_in.pool_scope != self.market.pool_scope
            || pub_in.market_id != self.market.market_id()
            || pub_in.batch_id != batch_id
        {
            return Err(ClearingError::InvalidNoteOpening);
        }
        if self.spent_nullifiers.contains(&pub_in.nullifier) {
            return Err(ClearingError::NullifierConflict);
        }
        match self.batch_states.get(&batch_id) {
            Some(BatchResolutionState::Dead) => {}
            Some(BatchResolutionState::Resolved {
                entries_by_deposit, ..
            }) if !entries_by_deposit.contains_key(&pub_in.cm_deposit) => {}
            Some(BatchResolutionState::Resolved { .. })
                if !deposit_is_settleable(&self.market, &wit.asset_id, wit.amount, &wit.terms) => {}
            _ => return Err(ClearingError::WrongExitForDeposit),
        }

        let refund_note = verify_refund_relation(pub_in, wit)?;
        self.ensure_appendable(&[pub_in.cm_refund])?;
        self.spent_nullifiers.insert(pub_in.nullifier);
        self.unspent_notes.remove(&pub_in.cm_deposit);
        self.append_note(pub_in.cm_refund, refund_note, None)?;
        self.finalized_roots.insert(self.pool_tree.root());
        Ok(refund_note)
    }

    /// Verify Theorem S2 (§3.2 Conservation Invariant):
    /// For every asset `a`, `vault_balances[a]` equals the sum of unspent ordinary notes in `a`
    /// plus the exact exercisable value in `a` of every unspent deposit note!
    pub fn verify_conservation_invariant(&self) -> bool {
        let mut claims: BTreeMap<Hash, u128> = BTreeMap::new();
        for (cm, (note, terms_opt)) in &self.unspent_notes {
            match terms_opt {
                None => {
                    *claims.entry(note.asset_id).or_insert(0) += u128::from(note.amount);
                }
                Some(t) => {
                    // Exercisable value (§3.2): payout `(money, goods)` iff `b` is `Resolved`,
                    // `cm` is in `M_b`, AND the deposit is settleable; otherwise the note's own
                    // `(asset_id, amount)`, which is what `REFUND` returns.
                    let mut used_payout = false;
                    if let Some(BatchResolutionState::Resolved {
                        clearing_price_p_star,
                        entries_by_deposit,
                    }) = self.batch_states.get(&t.batch_id)
                        && let Some(entry) = entries_by_deposit.get(cm)
                        && deposit_is_settleable(&self.market, &note.asset_id, note.amount, t)
                        && let Ok(fill_x) = compute_total_order_fill(
                            self.market.shape.field,
                            t.limit_level,
                            t.quantity,
                            t.pad_kappa,
                            *clearing_price_p_star,
                            entry.opened_z,
                            entry.kappa_hat,
                        )
                        && let Ok((m, g)) = compute_payout_amounts(
                            &self.market,
                            t.limit_level,
                            t.quantity,
                            t.side_sell,
                            *clearing_price_p_star,
                            fill_x,
                        )
                    {
                        *claims.entry(self.market.money_asset).or_insert(0) += u128::from(m);
                        *claims.entry(self.market.goods_asset).or_insert(0) += u128::from(g);
                        used_payout = true;
                    }
                    if !used_payout {
                        *claims.entry(note.asset_id).or_insert(0) += u128::from(note.amount);
                    }
                }
            }
        }
        for (asset, &vault_amt) in &self.vault_balances {
            if claims.get(asset).copied().unwrap_or(0) != vault_amt {
                return false;
            }
        }
        claims
            .iter()
            .all(|(a, &c)| self.vault_balances.get(a).copied().unwrap_or(0) == c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_market() -> MarketParams {
        MarketParams {
            money_asset: [0x10; 32],
            goods_asset: [0x20; 32],
            price_table: vec![100, 200, 300, 400],
            lot_atoms: 50,
            shape: OrderShape::block_256_q8(),
            mode_tag: 0,
            result_deadline: 1_000,
            post_window: 200,
            committee_id: [0xCC; 32],
            pool_scope: [0xDD; 32],
        }
    }

    /// Refutes Audit Hole **CS-1** (`clearing-settlement.md` §6.1):
    /// Attacker mints a 0-amount (or 1-atom dust) deposit note whose `DepositTerms` claim
    /// a massive 200-lot buy order (`w = 400 * 200 = 80,000` money), skips `BIND`, and attempts:
    /// (a) `REFUND` -> receives strictly `0` (or `1` dust), NEVER `80,000`!
    /// (b) `SETTLE` under a `> f` corrupt committee listing the dust deposit in `M_b` ->
    ///     `SETTLE` re-checks `(A, w) == worst_case(T)` and rejects with `CollateralMismatch`!
    #[test]
    fn refute_cs1_dust_deposit_refund_and_corrupt_settle_minting() {
        let market = test_market();
        let mut ledger = SettlementLedger::new(market.clone(), 1, vec![1, 2, 3, 4]).unwrap();
        let attacker_owner = [0xAA; 32];

        // Fund vault with 10,000 honest user money + 1 atom for attacker.
        ledger
            .shield_ordinary_note(market.money_asset, 10_000, [0x01; 32], [1u8; 24])
            .unwrap();
        let (_, attacker_in_cm) = ledger
            .shield_ordinary_note(market.money_asset, 1, attacker_owner, [2u8; 24])
            .unwrap();

        // Attacker crafts `DepositTerms` claiming `limit = 3` (`pi = 400`), `qty = 200` (`w = 80,000`)!
        let fake_terms = DepositTerms {
            market_id: market.market_id(),
            batch_id: 7,
            pad_kappa: 15,
            limit_level: 3,
            quantity: 200,
            side_sell: false,
            slot_holder_pk: [0x99; 32],
            payout_owner: attacker_owner,
            salt_money: [3u8; 24],
            salt_goods: [4u8; 24],
        };
        // Deposit only `1` dust atom!
        let (dep_idx, cm_dust, _, _) = ledger
            .create_deposit_joinsplit(attacker_in_cm, 1, fake_terms, [5u8; 24], [6u8; 24])
            .unwrap();
        assert!(ledger.verify_conservation_invariant());

        let pool_root = ledger.pool_tree.root();
        let pool_path = ledger.pool_tree.prove(dep_idx).unwrap();
        let wit = DepositOpeningWitness {
            asset_id: market.money_asset,
            amount: 1,
            terms: fake_terms,
            deposit_salt: [5u8; 24],
            pool_path,
        };
        let nf = settle_nullifier(&cm_dust, &market.pool_scope);

        // Even if a >f corrupt committee lists `cm_dust` in `M_7` and resolves batch 7:
        let entry = LiveSlotEntry {
            slot_id: 0,
            cm_deposit: cm_dust,
            opened_z: 200,
            kappa_hat: 15,
        };
        ledger
            .post_result(
                500,
                CertifiedBatchResult {
                    market_id: market.market_id(),
                    batch_id: 7,
                    clearing_price_p_star: 1,
                    live_count_b: 1,
                    entries_chain_hash: hash_live_list(&[entry]),
                },
            )
            .unwrap();
        ledger.post_live_entries(550, 7, &[entry]).unwrap();
        ledger.finalize_batch(600, 7).unwrap();
        // Conservation invariant STILL holds because exercisable value treats mismatched `(A, w)` as inert `(A, w)`!
        assert!(ledger.verify_conservation_invariant());

        // (b) Attacker tries `SETTLE` -> rejected by `CollateralMismatch`!
        let bogus_m = Note5 {
            asset_id: market.money_asset,
            amount: 40_000,
            owner_root: attacker_owner,
            app_tag: [0u8; 32],
            salt: fake_terms.salt_money,
        };
        let bogus_g = Note5 {
            asset_id: market.goods_asset,
            amount: 10_000,
            owner_root: attacker_owner,
            app_tag: [0u8; 32],
            salt: fake_terms.salt_goods,
        };
        let settle_pub = SettlePublic {
            pool_root,
            pool_scope: market.pool_scope,
            cm_deposit: cm_dust,
            nullifier: nf,
            market_id: market.market_id(),
            batch_id: 7,
            clearing_price_p_star: 1,
            opened_z: 200,
            kappa_hat: 15,
            cm_money: bogus_m.commitment(),
            cm_goods: bogus_g.commitment(),
        };
        assert_eq!(
            ledger.execute_settle(7, &settle_pub, &wit),
            Err(ClearingError::CollateralMismatch)
        );

        // (c) The listed dust deposit is not frozen either: being unsettleable, it may still
        // `REFUND`, and receives strictly its own 1 atom.
        assert!(!deposit_is_settleable(&market, &market.money_asset, 1, &fake_terms));
        let dust_refund_cm =
            note5_commit(&market.money_asset, 1, &attacker_owner, &[0u8; 32], &fake_terms.salt_money);
        let dust_refund_pub = RefundPublic {
            pool_root,
            pool_scope: market.pool_scope,
            cm_deposit: cm_dust,
            nullifier: nf,
            market_id: market.market_id(),
            batch_id: 7,
            cm_refund: dust_refund_cm,
            cm_empty_second: empty_output_commitment(),
        };
        let inflated_cm =
            note5_commit(&market.money_asset, 80_000, &attacker_owner, &[0u8; 32], &fake_terms.salt_money);
        assert_eq!(
            ledger.execute_refund(7, &RefundPublic { cm_refund: inflated_cm, ..dust_refund_pub }, &wit),
            Err(ClearingError::InvalidNoteOpening)
        );
        assert_eq!(ledger.execute_refund(7, &dust_refund_pub, &wit).unwrap().amount, 1);
        assert!(ledger.verify_conservation_invariant());
        assert_eq!(
            ledger.execute_refund(7, &dust_refund_pub, &wit),
            Err(ClearingError::NullifierConflict)
        );

        // (a) On an unattached batch 8 that stops/dies, attacker tries `REFUND` for `80,000` -> rejected!
        let mut terms_b8 = fake_terms;
        terms_b8.batch_id = 8;
        let (_, attacker_in2) = ledger
            .shield_ordinary_note(market.money_asset, 0, attacker_owner, [7u8; 24])
            .unwrap();
        let (idx2, cm_zero, _, _) = ledger
            .create_deposit_joinsplit(attacker_in2, 0, terms_b8, [8u8; 24], [9u8; 24])
            .unwrap();
        ledger.mark_batch_dead(1_001, 8, false).unwrap();
        let root2 = ledger.pool_tree.root();
        let wit2 = DepositOpeningWitness {
            asset_id: market.money_asset,
            amount: 0,
            terms: terms_b8,
            deposit_salt: [8u8; 24],
            pool_path: ledger.pool_tree.prove(idx2).unwrap(),
        };
        let nf2 = settle_nullifier(&cm_zero, &market.pool_scope);
        let inflated_refund_cm = note5_commit(
            &market.money_asset,
            80_000,
            &attacker_owner,
            &[0u8; 32],
            &terms_b8.salt_money,
        );
        assert_eq!(
            ledger.execute_refund(
                8,
                &RefundPublic {
                    pool_root: root2,
                    pool_scope: market.pool_scope,
                    cm_deposit: cm_zero,
                    nullifier: nf2,
                    market_id: market.market_id(),
                    batch_id: 8,
                    cm_refund: inflated_refund_cm,
                    cm_empty_second: empty_output_commitment(),
                },
                &wit2,
            ),
            Err(ClearingError::InvalidNoteOpening)
        );
        // Refunding `0` (the note's true amount) succeeds and mints zero value:
        let true_refund_cm = note5_commit(
            &market.money_asset,
            0,
            &attacker_owner,
            &[0u8; 32],
            &terms_b8.salt_money,
        );
        let refunded = ledger
            .execute_refund(
                8,
                &RefundPublic {
                    pool_root: root2,
                    pool_scope: market.pool_scope,
                    cm_deposit: cm_zero,
                    nullifier: nf2,
                    market_id: market.market_id(),
                    batch_id: 8,
                    cm_refund: true_refund_cm,
                    cm_empty_second: empty_output_commitment(),
                },
                &wit2,
            )
            .unwrap();
        assert_eq!(refunded.amount, 0);
        assert!(ledger.verify_conservation_invariant());
    }

    /// Refutes Audit Hole **CS-2** (`clearing-settlement.md` §6.2) & verifies full netted `BIND` + `SETTLE`:
    /// Front-runner watches the pool chain, sees Alice's public `cm_D`, and reserves slot 0 naming `cm_D`
    /// BEFORE Alice reserves slot 1 naming `cm_D`.
    /// - Squatter cannot pass `BIND` (`SlotHolderMismatch` even if it knew the opening!).
    /// - Alice's slot 1 passes `BIND` across `2f + 1 = 3` validators, becomes the first confirmed
    ///   slot for `cm_D`, trades with Bob's sell order, and settles with exact vault conservation!
    #[test]
    fn refute_cs2_deposit_squatting_and_verify_netted_batch_conservation() {
        let market = test_market();
        let alphas = vec![1u32, 2, 3, 4]; // n = 4, f = 1, 2f + 1 = 3
        let mut ledger = SettlementLedger::new(market.clone(), 1, alphas.clone()).unwrap();
        let field = market.shape.field;

        let alice_holder = [0xA1; 32];
        let squatter_holder = [0xFF; 32];
        let bob_holder = [0xB2; 32];

        // Alice funds a Buy order: `limit = 2` (`pi = 300`), `qty = 4`, worst-case `w = 1,200` money.
        let (_, alice_fund) = ledger
            .shield_ordinary_note(market.money_asset, 2_000, [0xA0; 32], [10u8; 24])
            .unwrap();
        let alice_terms = DepositTerms {
            market_id: market.market_id(),
            batch_id: 1,
            pad_kappa: 500,
            limit_level: 2,
            quantity: 4,
            side_sell: false,
            slot_holder_pk: alice_holder,
            payout_owner: [0xA0; 32],
            salt_money: [11u8; 24],
            salt_goods: [12u8; 24],
        };
        let (alice_dep_idx, alice_cm_d, _, _) = ledger
            .create_deposit_joinsplit(alice_fund, 1_200, alice_terms, [13u8; 24], [14u8; 24])
            .unwrap();

        // Bob funds a Sell order: `limit = 1` (`pi = 200`), `qty = 4`, worst-case `w = 4 * 50 = 200` goods.
        let (_, bob_fund) = ledger
            .shield_ordinary_note(market.goods_asset, 500, [0xB0; 32], [20u8; 24])
            .unwrap();
        let bob_terms = DepositTerms {
            market_id: market.market_id(),
            batch_id: 1,
            pad_kappa: 900,
            limit_level: 1,
            quantity: 4,
            side_sell: true,
            slot_holder_pk: bob_holder,
            payout_owner: [0xB0; 32],
            salt_money: [21u8; 24],
            salt_goods: [22u8; 24],
        };
        let (bob_dep_idx, bob_cm_d, _, _) = ledger
            .create_deposit_joinsplit(bob_fund, 200, bob_terms, [23u8; 24], [24u8; 24])
            .unwrap();

        // CS-2 attack: Squatter bot front-runs Alice and reserves slot 0 naming `alice_cm_d`!
        let squatter_slot = ledger.reserve_slot(1, squatter_holder, alice_cm_d);
        assert_eq!(squatter_slot, 0);
        // Alice reserves slot 1 naming her `alice_cm_d`, and Bob reserves slot 2 naming `bob_cm_d`:
        let alice_slot = ledger.reserve_slot(1, alice_holder, alice_cm_d);
        let bob_slot = ledger.reserve_slot(1, bob_holder, bob_cm_d);
        assert_eq!((alice_slot, bob_slot), (1, 2));

        let finalized_root = ledger.pool_tree.root();
        let alice_path = ledger.pool_tree.prove(alice_dep_idx).unwrap();
        let bob_path = ledger.pool_tree.prove(bob_dep_idx).unwrap();

        // Build degree-1 Shamir answer polynomials `(Phi_0, Phi_1)` for Alice and Bob:
        let helper_bind = |terms: DepositTerms,
                           cm_d: Hash,
                           dep_salt: [u8; 24],
                           slot_id: u32,
                           holder_on_record: Hash| {
            let mask_fields = MaskedOrderFields::from_order(&market.shape, 1, false, 3).unwrap();
            let phi0_c0 = market.shape.pack_fields(&mask_fields).unwrap();
            let phi0 = vec![phi0_c0, 77]; // degree 1 <= f = 1
            let phi1 = vec![123, 45]; // pad `pi_o = 123`
            let order_fields = MaskedOrderFields::from_order(
                &market.shape,
                terms.limit_level,
                terms.side_sell,
                terms.quantity,
            )
            .unwrap();
            let delta = order_fields.minus(&market.shape, &mask_fields);
            let delta_bytes = delta.encode(&market.shape).unwrap();
            let kappa_hat = field.sub(terms.pad_kappa, phi1[0]);
            let kem_keys: Vec<[u8; 32]> = (0..4).map(|j| [j as u8 + 70; 32]).collect();
            let salts: Vec<[u8; 24]> = kem_keys
                .iter()
                .map(|k| derive_validator_leaf_salt(k, 1, slot_id))
                .collect();
            let leaves: Vec<Hash> = alphas
                .iter()
                .enumerate()
                .map(|(j, &a)| {
                    share_leaf_hash(
                        1,
                        slot_id,
                        (j + 1) as u32,
                        field.eval_poly(&phi0, a).unwrap(),
                        field.eval_poly(&phi1, a).unwrap(),
                        &salts[j],
                    )
                })
                .collect();
            let r_o = root4_padded(&leaves);
            let (asset_id, amount) = market
                .worst_case_collateral(terms.limit_level, terms.quantity, terms.side_sell)
                .unwrap();
            let pub_in = BindPublic {
                market_id: market.market_id(),
                batch_id: 1,
                slot_id,
                slot_holder_pk: holder_on_record,
                delta_encoded: delta_bytes,
                kappa_hat,
                cm_deposit: cm_d,
                shares_root_r_o: r_o,
            };
            let wit = BindWitness {
                asset_id,
                amount,
                terms,
                deposit_salt: dep_salt,
                phi0_coeffs: phi0,
                phi1_coeffs: phi1,
                leaf_salts: salts,
            };
            (pub_in, wit, kem_keys)
        };

        // Even if squatter somehow obtained Alice's witness, BIND rejects slot 0 with `SlotHolderMismatch`!
        let (sq_pub, sq_wit, _) =
            helper_bind(alice_terms, alice_cm_d, [13u8; 24], squatter_slot, squatter_holder);
        assert_eq!(
            verify_bind_relation(&sq_pub, &sq_wit, &market, 1, &alphas),
            Err(ClearingError::SlotHolderMismatch)
        );

        // Alice and Bob post their strings and receive `2f + 1 = 3` validator confirmations:
        let (a_pub, a_wit, a_kems) =
            helper_bind(alice_terms, alice_cm_d, [13u8; 24], alice_slot, alice_holder);
        ledger
            .post_order_string(
                1,
                alice_slot,
                a_pub.delta_encoded.clone(),
                a_pub.kappa_hat,
                a_pub.shares_root_r_o,
                true,
            )
            .unwrap();
        let (b_pub, b_wit, b_kems) =
            helper_bind(bob_terms, bob_cm_d, [23u8; 24], bob_slot, bob_holder);
        ledger
            .post_order_string(
                1,
                bob_slot,
                b_pub.delta_encoded.clone(),
                b_pub.kappa_hat,
                b_pub.shares_root_r_o,
                true,
            )
            .unwrap();

        for j in 0..3usize {
            let alpha_j = alphas[j];
            ledger
                .validator_confirm_slot(
                    1,
                    alice_slot,
                    j,
                    &finalized_root,
                    &alice_path,
                    &a_wit,
                    field.eval_poly(&a_wit.phi0_coeffs, alpha_j).unwrap(),
                    field.eval_poly(&a_wit.phi1_coeffs, alpha_j).unwrap(),
                    &a_kems[j],
                )
                .unwrap();
            ledger
                .validator_confirm_slot(
                    1,
                    bob_slot,
                    j,
                    &finalized_root,
                    &bob_path,
                    &b_wit,
                    field.eval_poly(&b_wit.phi0_coeffs, alpha_j).unwrap(),
                    field.eval_poly(&b_wit.phi1_coeffs, alpha_j).unwrap(),
                    &b_kems[j],
                )
                .unwrap();
        }

        // Decision: Squatter's slot 0 is blank; Alice's slot 1 and Bob's slot 2 are LIVE!
        assert_eq!(ledger.decide_live_slots(1), vec![1, 2]);

        // Clearing price `p* = 1` (`pi(1) = 200`): Alice (`L = 2 > 1`) buys all 4 lots (`delta = +4`),
        // Bob (`L = 1 == 1`) retains `x_bob = 0` (`z_bob = 0 + pi_bob = 123`), selling all 4 lots (`delta = -4`)!
        // `sum delta = +4 + (-4) = 0`!
        let entries = vec![
            LiveSlotEntry {
                slot_id: 1,
                cm_deposit: alice_cm_d,
                opened_z: field.add(4, 123),
                kappa_hat: a_pub.kappa_hat,
            },
            LiveSlotEntry {
                slot_id: 2,
                cm_deposit: bob_cm_d,
                opened_z: field.add(0, 123),
                kappa_hat: b_pub.kappa_hat,
            },
        ];
        ledger
            .post_result(
                100,
                CertifiedBatchResult {
                    market_id: market.market_id(),
                    batch_id: 1,
                    clearing_price_p_star: 1,
                    live_count_b: 2,
                    entries_chain_hash: hash_live_list(&entries),
                },
            )
            .unwrap();
        ledger.post_live_entries(120, 1, &entries).unwrap();
        ledger.finalize_batch(150, 1).unwrap();
        assert!(ledger.verify_conservation_invariant());

        // Settle both Alice (receives `1200 - 200*4 = 400` change money + `200` goods)
        // and Bob (receives `200*4 = 800` money + `0` goods):
        let root_now = ledger.pool_tree.root();
        let a_open = DepositOpeningWitness {
            asset_id: market.money_asset,
            amount: 1_200,
            terms: alice_terms,
            deposit_salt: [13u8; 24],
            pool_path: ledger.pool_tree.prove(alice_dep_idx).unwrap(),
        };
        let (am, ag) = ledger
            .execute_settle(
                1,
                &SettlePublic {
                    pool_root: root_now,
                    pool_scope: market.pool_scope,
                    cm_deposit: alice_cm_d,
                    nullifier: settle_nullifier(&alice_cm_d, &market.pool_scope),
                    market_id: market.market_id(),
                    batch_id: 1,
                    clearing_price_p_star: 1,
                    opened_z: entries[0].opened_z,
                    kappa_hat: entries[0].kappa_hat,
                    cm_money: note5_commit(&market.money_asset, 400, &[0xA0; 32], &[0; 32], &[11u8; 24]),
                    cm_goods: note5_commit(&market.goods_asset, 200, &[0xA0; 32], &[0; 32], &[12u8; 24]),
                },
                &a_open,
            )
            .unwrap();
        assert_eq!((am.amount, ag.amount), (400, 200));

        let root_now2 = ledger.pool_tree.root();
        let b_open = DepositOpeningWitness {
            asset_id: market.goods_asset,
            amount: 200,
            terms: bob_terms,
            deposit_salt: [23u8; 24],
            pool_path: ledger.pool_tree.prove(bob_dep_idx).unwrap(),
        };
        let (bm, bg) = ledger
            .execute_settle(
                1,
                &SettlePublic {
                    pool_root: root_now2,
                    pool_scope: market.pool_scope,
                    cm_deposit: bob_cm_d,
                    nullifier: settle_nullifier(&bob_cm_d, &market.pool_scope),
                    market_id: market.market_id(),
                    batch_id: 1,
                    clearing_price_p_star: 1,
                    opened_z: entries[1].opened_z,
                    kappa_hat: entries[1].kappa_hat,
                    cm_money: note5_commit(&market.money_asset, 800, &[0xB0; 32], &[0; 32], &[21u8; 24]),
                    cm_goods: note5_commit(&market.goods_asset, 0, &[0xB0; 32], &[0; 32], &[22u8; 24]),
                },
                &b_open,
            )
            .unwrap();
        assert_eq!((bm.amount, bg.amount), (800, 0));
        assert!(ledger.verify_conservation_invariant());
    }

    /// Refutes Audit Hole **CS-3** (`clearing-settlement.md` §6.3):
    /// A `> f` corrupt committee posts `RES_b` committing to an unopenable / bogus hash `h(M_b) = 0xFF..FF`
    /// (or unsorted / duplicate entries) attempting to freeze every deposit in neither exit!
    /// - Unsorted / duplicate `POST` entries are rejected.
    /// - `FINAL` fails before `T_res + T_post` because `running_hash != h(M_b)`.
    /// - At `T_res + T_post = 1,200`, `DEAD(b)` marks the batch `Dead`, opening `REFUND` for every deposit!
    /// - Conversely, when `RES_b` commits to an empty list `M_b = []` (`B = 0`, `h([]) = [0; 32]`) and resolves,
    ///   every deposit is absent from `M_b` and immediately exits via `REFUND`!
    #[test]
    fn refute_cs3_malformed_or_empty_result_never_freezes_deposits() {
        let market = test_market();
        let mut ledger = SettlementLedger::new(market.clone(), 1, vec![1, 2, 3, 4]).unwrap();

        let (_, f1) = ledger
            .shield_ordinary_note(market.money_asset, 1_000, [0x33; 32], [30u8; 24])
            .unwrap();
        let t1 = DepositTerms {
            market_id: market.market_id(),
            batch_id: 9,
            pad_kappa: 10,
            limit_level: 1,
            quantity: 2,
            side_sell: false,
            slot_holder_pk: [0x44; 32],
            payout_owner: [0x33; 32],
            salt_money: [31u8; 24],
            salt_goods: [32u8; 24],
        };
        let (idx1, cm1, _, _) = ledger
            .create_deposit_joinsplit(f1, 400, t1, [33u8; 24], [34u8; 24])
            .unwrap();

        // Subcase 1: Corrupt committee certifies an unopenable garbage `entries_chain_hash = [0xEE; 32]`.
        ledger
            .post_result(
                900,
                CertifiedBatchResult {
                    market_id: market.market_id(),
                    batch_id: 9,
                    clearing_price_p_star: 2,
                    live_count_b: 1,
                    entries_chain_hash: [0xEE; 32],
                },
            )
            .unwrap();
        // Out-of-order `POST` (`slot 5` then `slot 3`) is rejected:
        let e5 = LiveSlotEntry {
            slot_id: 5,
            cm_deposit: [0x99; 32],
            opened_z: 0,
            kappa_hat: 0,
        };
        let e3 = LiveSlotEntry {
            slot_id: 3,
            cm_deposit: [0x98; 32],
            opened_z: 0,
            kappa_hat: 0,
        };
        assert_eq!(
            ledger.post_live_entries(1_050, 9, &[e5, e3]),
            Err(ClearingError::InvalidBatchTransition)
        );
        // Out-of-field `opened_z >= P` MUST be rejected atomically at `POST` so a corrupt committee
        // can never lock a deposit inside `Resolved` where `SETTLE` fails `InvalidFieldElement`!
        let bad_field_entry = LiveSlotEntry {
            slot_id: 0,
            cm_deposit: cm1,
            opened_z: market.shape.field.p,
            kappa_hat: 0,
        };
        assert_eq!(
            ledger.post_live_entries(1_050, 9, &[bad_field_entry]),
            Err(ClearingError::InvalidFieldElement)
        );
        // A well-formed entry arriving at `T_res + T_post = 1,200` is too late to be appended:
        let late_entry = LiveSlotEntry {
            slot_id: 0,
            cm_deposit: cm1,
            opened_z: 0,
            kappa_hat: 0,
        };
        assert_eq!(
            ledger.post_live_entries(1_200, 9, &[late_entry]),
            Err(ClearingError::InvalidBatchTransition)
        );
        // Verify failed `POST` calls left `Posting` count cleanly at 0 (atomic revert):
        assert!(matches!(
            ledger.batch_states.get(&9),
            Some(BatchResolutionState::Posting { posted_count: 0, .. })
        ));
        // `FINAL(9)` fails because posted chain hash does not equal `[0xEE; 32]`:
        assert_eq!(
            ledger.finalize_batch(1_100, 9),
            Err(ClearingError::InvalidBatchTransition)
        );
        // At `T_res + T_post = 1,200`, `mark_batch_dead` unlocks `REFUND`!
        ledger.mark_batch_dead(1_200, 9, false).unwrap();
        let root_now = ledger.pool_tree.root();
        let wit1 = DepositOpeningWitness {
            asset_id: market.money_asset,
            amount: 400,
            terms: t1,
            deposit_salt: [33u8; 24],
            pool_path: ledger.pool_tree.prove(idx1).unwrap(),
        };
        let refunded = ledger
            .execute_refund(
                9,
                &RefundPublic {
                    pool_root: root_now,
                    pool_scope: market.pool_scope,
                    cm_deposit: cm1,
                    nullifier: settle_nullifier(&cm1, &market.pool_scope),
                    market_id: market.market_id(),
                    batch_id: 9,
                    cm_refund: note5_commit(&market.money_asset, 400, &[0x33; 32], &[0; 32], &[31u8; 24]),
                    cm_empty_second: empty_output_commitment(),
                },
                &wit1,
            )
            .unwrap();
        assert_eq!(refunded.amount, 400);
        assert!(ledger.verify_conservation_invariant());

        // Subcase 2: Empty live list `M_10 = []` (`B = 0`, `h([]) = [0; 32]`) resolves immediately
        // and lets any deposit in batch 10 exit via `REFUND` while blocking nullifier replay!
        let (_, f2) = ledger
            .shield_ordinary_note(market.money_asset, 600, [0x55; 32], [40u8; 24])
            .unwrap();
        let t2 = DepositTerms {
            market_id: market.market_id(),
            batch_id: 10,
            pad_kappa: 22,
            limit_level: 2,
            quantity: 2,
            side_sell: false,
            slot_holder_pk: [0x66; 32],
            payout_owner: [0x55; 32],
            salt_money: [41u8; 24],
            salt_goods: [42u8; 24],
        };
        let enc = t2.encode_184();
        assert_eq!(DepositTerms::decode_184(&enc), Ok(t2));
        let mut bad_side = enc;
        bad_side[64] = 2;
        assert_eq!(
            DepositTerms::decode_184(&bad_side),
            Err(ClearingError::InvalidEncoding)
        );

        let (idx2, cm2, _, _) = ledger
            .create_deposit_joinsplit(f2, 600, t2, [43u8; 24], [44u8; 24])
            .unwrap();
        ledger
            .post_result(
                500,
                CertifiedBatchResult {
                    market_id: market.market_id(),
                    batch_id: 10,
                    clearing_price_p_star: 1,
                    live_count_b: 0,
                    entries_chain_hash: hash_live_list(&[]),
                },
            )
            .unwrap();
        ledger.finalize_batch(550, 10).unwrap();

        let root2 = ledger.pool_tree.root();
        let wit2 = DepositOpeningWitness {
            asset_id: market.money_asset,
            amount: 600,
            terms: t2,
            deposit_salt: [43u8; 24],
            pool_path: ledger.pool_tree.prove(idx2).unwrap(),
        };
        let ref_pub = RefundPublic {
            pool_root: root2,
            pool_scope: market.pool_scope,
            cm_deposit: cm2,
            nullifier: settle_nullifier(&cm2, &market.pool_scope),
            market_id: market.market_id(),
            batch_id: 10,
            cm_refund: note5_commit(&market.money_asset, 600, &[0x55; 32], &[0; 32], &[41u8; 24]),
            cm_empty_second: empty_output_commitment(),
        };
        let out2 = ledger.execute_refund(10, &ref_pub, &wit2).unwrap();
        assert_eq!(out2.amount, 600);
        // Double-spend replay of the same deposit nullifier MUST be rejected!
        assert_eq!(
            ledger.execute_refund(10, &ref_pub, &wit2),
            Err(ClearingError::NullifierConflict)
        );
        assert!(ledger.verify_conservation_invariant());
    }

    /// Shapes whose bit counts would overflow a shift, loop forever, or name an unsupported
    /// field are refused up front instead of panicking or hanging inside the codecs.
    #[test]
    fn order_shape_validation_refuses_shift_overflow_zero_digits_and_bad_fields() {
        let good = OrderShape::block_256_q8();
        assert!(good.validate().is_ok());
        let bad_shapes = [
            OrderShape { qty_bits: 64, ..good },
            OrderShape { qty_bits: usize::MAX, ..good },
            OrderShape { qty_bits: 11, ..good }, // 8 + 1 + 11 = 20 bits > 18 bits of room
            OrderShape { digit_bits: 0, ..good },
            OrderShape { digit_bits: 32, ..good },
            OrderShape { price_bits: 0, ..good },
            OrderShape { price_bits: 64, ..good },
        ];
        for shape in bad_shapes {
            assert_eq!(shape.validate(), Err(ClearingError::InvalidMarketConfig), "{shape:?}");
            assert!(shape.packing_offsets().is_err());
            assert!(MaskedOrderFields::from_order(&shape, 1, false, 1).is_err());
            assert!(MaskedOrderFields::decode(&shape, &[0, 0, 0]).is_err());
            assert!(shape.unpack_fields(0).is_err());
            let mut market = test_market();
            market.shape = shape;
            assert!(market.validate().is_err());
        }
        assert_eq!(OrderShape { qty_bits: 64, ..good }.max_quantity(), u64::MAX);
        assert_eq!(OrderShape { qty_bits: 63, ..good }.max_quantity(), (1u64 << 63) - 1);
        let composite = OrderShape { field: MersenneField { p: 8_190 }, ..good };
        assert_eq!(composite.validate(), Err(ClearingError::InvalidFieldElement));

        // Deadlines whose sum overflows cannot describe a posting window.
        let mut market = test_market();
        market.result_deadline = u64::MAX;
        assert_eq!(market.validate(), Err(ClearingError::InvalidMarketConfig));

        // Out-of-contract quantities reach the payout arithmetic as an error, not a wrap.
        let market = test_market();
        assert_eq!(
            compute_payout_amounts(&market, 3, u64::MAX, false, 0, u64::MAX),
            Err(ClearingError::ArithmeticOutOfBounds)
        );
        assert_eq!(
            compute_payout_amounts(&market, 3, u64::MAX, true, 3, 0),
            Err(ClearingError::ArithmeticOutOfBounds)
        );
    }

    /// A slot's order string is fixed once posted (confirmations cannot migrate to a different
    /// string), and a commitment can enter the pool only once (so a replayed shield or a payout
    /// with reused salts cannot desynchronise claims from the vault).
    #[test]
    fn slot_string_is_write_once_and_commitments_are_unique() {
        let market = test_market();
        let mut ledger = SettlementLedger::new(market.clone(), 1, vec![1, 2, 3, 4]).unwrap();
        let slot = ledger.reserve_slot(4, [0x77; 32], [0x55; 32]);
        let string = MaskedOrderFields::from_order(&market.shape, 2, false, 9)
            .unwrap()
            .encode(&market.shape)
            .unwrap();
        ledger.post_order_string(4, slot, string.clone(), 5, [1; 32], true).unwrap();
        assert_eq!(
            ledger.post_order_string(4, slot, string, 6, [2; 32], true),
            Err(ClearingError::InvalidBatchTransition)
        );
        assert_eq!(
            ledger.batch_slots[&4][slot as usize].posted_string.as_ref().map(|p| (p.1, p.2)),
            Some((5, [1; 32]))
        );

        let (_, cm) = ledger.shield_ordinary_note(market.money_asset, 900, [0x01; 32], [9; 24]).unwrap();
        let root = ledger.pool_tree.root();
        assert_eq!(
            ledger.shield_ordinary_note(market.money_asset, 900, [0x01; 32], [9; 24]),
            Err(ClearingError::NullifierConflict)
        );
        assert_eq!((ledger.pool_tree.len(), ledger.pool_tree.root()), (1, root));
        assert_eq!(ledger.vault_balances[&market.money_asset], 900);
        assert!(ledger.verify_conservation_invariant());

        // A second deposit with the same terms, amount and salt would commit to the very same
        // note. It is refused whole: its input stays unspent and nothing is appended.
        let terms = DepositTerms {
            market_id: market.market_id(),
            batch_id: 4,
            pad_kappa: 1,
            limit_level: 1,
            quantity: 1,
            side_sell: false,
            slot_holder_pk: [0x77; 32],
            payout_owner: [0x01; 32],
            salt_money: [1; 24],
            salt_goods: [2; 24],
        };
        let (_, first_in) = ledger.shield_ordinary_note(market.money_asset, 0, [0x01; 32], [8; 24]).unwrap();
        let (_, second_in) = ledger.shield_ordinary_note(market.money_asset, 0, [0x01; 32], [3; 24]).unwrap();
        ledger.create_deposit_joinsplit(first_in, 0, terms, [7; 24], [6; 24]).unwrap();
        let leaves = ledger.pool_tree.len();
        assert_eq!(
            ledger.create_deposit_joinsplit(second_in, 0, terms, [7; 24], [4; 24]),
            Err(ClearingError::NullifierConflict)
        );
        assert!(!ledger.spent_nullifiers.contains(&second_in));
        assert_eq!(ledger.pool_tree.len(), leaves);
        assert!(ledger.create_deposit_joinsplit(cm, 200, terms, [5; 24], [6; 24]).is_ok());
        assert!(ledger.verify_conservation_invariant());
    }
}
