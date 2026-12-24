//! External verifier 1: a clearing hall's batches, judged by `pqois-clearing`.
//!
//! The hall's floor does not rest on this verifier: its program conserves every asset in the clear.
//! What the verifier adds is that a batch's flows are the ones of the least equilibrium prices of its
//! order book, so the hall cannot carry a batch at any other price.

use crate::program::{ExternalVerifier, hash_words};
use crate::word::Word;
use pqois_clearing::ClearingError;
use pqois_clearing::solver::{SolvedEquilibrium, solve_unimodular_equilibrium};
use pqois_clearing::unimodular::{
    BasketShape, OrderSide, TightArc, UnimodularOrder, verify_least_prefix_witness, verify_walrasian_certificate,
};
use pqois_witness::keccak256;
use std::collections::BTreeMap;

/// Number of this verifier in the theory's oracle.
pub const CLEARING_VERIFIER: u32 = 1;

/// A cleared book: orders over `goods` goods, and the equilibrium claimed for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Batch {
    pub goods: usize,
    pub orders: Vec<UnimodularOrder>,
    pub solution: SolvedEquilibrium,
}

/// What goes into the hall and out of it, at the money port and then at each good's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flows {
    pub inn: Vec<u128>,
    pub out: Vec<u128>,
}

impl Batch {
    /// Clear a book.
    pub fn clear(goods: usize, orders: Vec<UnimodularOrder>) -> Result<Self, ClearingError> {
        let solution = solve_unimodular_equilibrium(goods, &orders, &vec![0; goods], None)?;
        Ok(Self { goods, orders, solution })
    }

    /// Check the equilibrium and that its prices are the least, then add up what moves.
    pub fn verify(&self) -> Result<Flows, ClearingError> {
        let cert = &self.solution.certificate;
        verify_walrasian_certificate(self.goods, &self.orders, &vec![0; self.goods], None, cert, false)?;
        let tight = &self.solution.least_prefix_witness;
        verify_least_prefix_witness(self.goods, &self.orders, None, cert, tight)?;
        let overflow = ClearingError::ArithmeticOutOfBounds;
        let mut flows = Flows { inn: vec![0; self.goods + 1], out: vec![0; self.goods + 1] };
        let bump = |x: &mut u128, by: u128| {
            *x = x.checked_add(by).ok_or(ClearingError::ArithmeticOutOfBounds)?;
            Ok::<_, ClearingError>(())
        };
        for i in 0..self.orders.len() {
            let (lots, pays) = self.trade(i)?;
            let (l, r) = self.orders[i].basket.span(self.goods)?;
            let buys = self.orders[i].side == OrderSide::Buy;
            let (money, goods) =
                if buys { (&mut flows.inn, &mut flows.out) } else { (&mut flows.out, &mut flows.inn) };
            bump(money.first_mut().ok_or(overflow.clone())?, pays)?;
            for g in &mut goods[l + 1..=r + 1] {
                bump(g, u128::from(lots))?;
            }
        }
        Ok(flows)
    }

    /// Lots an order buys or sells, and what it pays or gets for them.
    pub fn trade(&self, order: usize) -> Result<(u64, u128), ClearingError> {
        let bad = ClearingError::InvalidDimensions;
        let o = self.orders.get(order).ok_or(bad.clone())?;
        let kept = *self.solution.certificate.lot_allocations.get(order).ok_or(bad)?;
        let lots = match o.side {
            OrderSide::Buy => kept,
            OrderSide::Sell => o.total_lots().checked_sub(kept).ok_or(ClearingError::ArithmeticOutOfBounds)?,
        };
        let (l, r) = o.basket.span(self.goods)?;
        let price: i128 = self.solution.certificate.prices[l..=r].iter().map(|&p| i128::from(p)).sum();
        let price = u128::try_from(price).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
        Ok((lots, price.checked_mul(u128::from(lots)).ok_or(ClearingError::ArithmeticOutOfBounds)?))
    }

    /// Digest of the orders and the equilibrium: the proof word of a hall's step.
    pub fn digest(&self) -> Word {
        let mut b = Vec::new();
        let mut n = |x: i128| b.extend_from_slice(&x.to_le_bytes());
        n(self.goods as i128);
        n(self.orders.len() as i128);
        for o in &self.orders {
            let (tag, l, r) = match o.basket {
                BasketShape::SingleGood(k) => (0, k, k),
                BasketShape::CompleteSet => (1, 0, 0),
                BasketShape::IntervalBasket { start, end } => (2, start, end),
            };
            [tag, l as i128, r as i128, i128::from(o.side == OrderSide::Buy), o.tiers().len() as i128]
                .into_iter()
                .for_each(&mut n);
            o.tiers().iter().flat_map(|t| [i128::from(t.limit_price), i128::from(t.lots)]).for_each(&mut n);
        }
        let c = &self.solution.certificate;
        for list in [c.prices.len(), c.lot_allocations.len(), c.dual_witnesses.len(), c.free_disposal.len()] {
            n(list as i128);
        }
        c.prices.iter().for_each(|&p| n(i128::from(p)));
        c.lot_allocations.iter().for_each(|&z| n(i128::from(z)));
        c.dual_witnesses.iter().for_each(|w| n(w.indirect_utility));
        c.free_disposal.iter().for_each(|&d| n(i128::from(d)));
        n(i128::from(c.venue_minted_sets));
        n(self.solution.least_prefix_witness.len() as i128);
        for a in &self.solution.least_prefix_witness {
            let (tag, i) = match *a {
                TightArc::ZeroPrice { good } => (0, good),
                TightArc::Disposal { good } => (1, good),
                TightArc::OrderExpand { order_index } => (2, order_index),
                TightArc::OrderRelease { order_index } => (3, order_index),
                TightArc::VenueMerge => (4, 0),
            };
            n(tag);
            n(i as i128);
        }
        Word::from_le_bytes(&keccak256(&[b"pqois/v1/kernel/cleared-batch", &b]))
    }
}

/// The word a hall with a money port and two goods' ports states its flows by.
pub fn flows_word(inn: &[Word], out: &[Word]) -> Word {
    let at = |i: usize| hash_words(inn[i], out[i]);
    hash_words(hash_words(at(0), at(1)), at(2))
}

/// The batches this node has seen. A step names its batch by digest.
#[derive(Default)]
pub struct ClearingVerifier {
    batches: BTreeMap<Word, Batch>,
}

impl ClearingVerifier {
    pub fn new() -> Self {
        Self::default()
    }
    /// Take note of a batch. It is judged when a step names it.
    pub fn insert(&mut self, b: Batch) -> Word {
        let d = b.digest();
        self.batches.insert(d, b);
        d
    }
}

impl ExternalVerifier for ClearingVerifier {
    fn verify(&self, statement: &Word, proof: &Word) -> Option<bool> {
        let batch = self.batches.get(proof)?;
        let words = |v: &[u128]| v.iter().map(|&n| Word::from(n)).collect::<Vec<_>>();
        Some(batch.goods == 2 && batch.verify().is_ok_and(|f| flows_word(&words(&f.inn), &words(&f.out)) == *statement))
    }
}
