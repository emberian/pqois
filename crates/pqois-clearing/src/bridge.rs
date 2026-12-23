//! Welds the equilibrium solver to the shielded settlement ledger for a single-good dark book.
//!
//! A batch of unmasked orders `(L, q, side)` over the market's price-level table is exactly a
//! `K = 1` unimodular book whose limit prices are level indices: a buyer demands up to `q` lots,
//! a seller brings `q` lots and retains (buys back) what it does not sell. The solver's least
//! clearing level and per-order fills become the certified result `RES_b` and live list `M_b`
//! that `SETTLE` pays out against, and the Walrasian certificate is precisely the evidence that
//! the list nets (`sum_o delta_o = 0`), which is what vault conservation needs from a committee.

use crate::settle::{
    CertifiedBatchResult, LiveSlotEntry, MarketParams, compute_total_order_fill, hash_live_list,
};
use crate::solver::{SolvedEquilibrium, solve_unimodular_equilibrium};
use crate::unimodular::{
    BasketShape, DualOrderWitness, OrderSide, UnimodularOrder, VerifiedEquilibrium,
    WalrasianCertificate, verify_walrasian_certificate,
};
use crate::{ClearingError, Hash};

/// One live slot's order as unmasked for clearing, together with the public pad offset and the
/// deposit's private pad needed to express its fill as the opened value `z_o`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RevealedOrder {
    pub slot_id: u32,
    pub cm_deposit: Hash,
    pub limit_level: u64,
    pub quantity: u64,
    pub side_sell: bool,
    /// `T.kappa`.
    pub pad_kappa: u32,
    /// Public `kappa_hat_o` posted with the order string.
    pub kappa_hat: u32,
}

/// Solver output in the shape the settlement ledger consumes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClearedBatch {
    pub result: CertifiedBatchResult,
    pub entries: Vec<LiveSlotEntry>,
    /// Per-order fill `x_o` (lots bought, or lots retained by a seller), in `revealed` order.
    pub fills: Vec<u64>,
    pub equilibrium: SolvedEquilibrium,
}

fn book_of(market: &MarketParams, revealed: &[RevealedOrder]) -> Result<Vec<UnimodularOrder>, ClearingError> {
    market.validate()?;
    let field = market.shape.field;
    let mut orders = Vec::with_capacity(revealed.len());
    for (idx, order) in revealed.iter().enumerate() {
        if idx > 0
            && (order.slot_id <= revealed[idx - 1].slot_id
                || revealed[..idx].iter().any(|o| o.cm_deposit == order.cm_deposit))
        {
            return Err(ClearingError::InvalidBatchTransition);
        }
        if order.pad_kappa >= field.p || order.kappa_hat >= field.p {
            return Err(ClearingError::InvalidFieldElement);
        }
        // Validates `L < N` and the quantity bounds of the market's order shape.
        market.worst_case_collateral(order.limit_level, order.quantity, order.side_sell)?;
        let limit = i64::try_from(order.limit_level).map_err(|_| ClearingError::InvalidEncoding)?;
        let side = if order.side_sell {
            OrderSide::Sell
        } else {
            OrderSide::Buy
        };
        orders.push(UnimodularOrder::limit(
            BasketShape::SingleGood(0),
            side,
            limit,
            order.quantity,
        )?);
    }
    Ok(orders)
}

/// Clear one batch: solve the least-price equilibrium of the revealed book and express it as
/// `RES_b` plus the explicit live list `M_b` (one entry per revealed order, in slot order).
pub fn clear_single_good_batch(
    market: &MarketParams,
    batch_id: u64,
    revealed: &[RevealedOrder],
) -> Result<ClearedBatch, ClearingError> {
    let orders = book_of(market, revealed)?;
    let equilibrium = solve_unimodular_equilibrium(1, &orders, &[0], None)?;
    let cert = &equilibrium.certificate;
    // Sellers are never forced to dump lots: a seller that cannot sell at the least level is
    // indifferent to retaining them, so the canonical allocation has no free disposal.
    if cert.free_disposal[0] != 0 {
        return Err(ClearingError::MarketClearingMismatch {
            good: 0,
            allocated: equilibrium.verified.effective_supply_per_good[0]
                - i128::from(cert.free_disposal[0]),
            supply: equilibrium.verified.effective_supply_per_good[0],
        });
    }
    let clearing_level = u64::try_from(cert.prices[0]).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
    let field = market.shape.field;
    let fills = cert.lot_allocations.clone();
    let entries: Vec<LiveSlotEntry> = revealed
        .iter()
        .zip(&fills)
        .map(|(order, &fill)| {
            // `fill <= q < 2^qty_bits <= P`, so it is a field element.
            let fill = u32::try_from(fill).map_err(|_| ClearingError::InvalidFieldElement)?;
            Ok(LiveSlotEntry {
                slot_id: order.slot_id,
                cm_deposit: order.cm_deposit,
                opened_z: field.sub(field.add(fill, order.pad_kappa), order.kappa_hat),
                kappa_hat: order.kappa_hat,
            })
        })
        .collect::<Result<_, ClearingError>>()?;
    let live_count_b = u32::try_from(entries.len()).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
    Ok(ClearedBatch {
        result: CertifiedBatchResult {
            market_id: market.market_id(),
            batch_id,
            clearing_price_p_star: clearing_level,
            live_count_b,
            entries_chain_hash: hash_live_list(&entries),
        },
        entries,
        fills,
        equilibrium,
    })
}

/// Audit a posted `(RES_b, M_b)` against the revealed book: the list must cover exactly the
/// revealed orders, and the fills `SETTLE` will compute from it must form the least-price
/// Walrasian equilibrium with zero external supply and zero disposal. Acceptance therefore
/// implies exact netting `sum_o delta_o = 0`, per-order limit optimality, and that no lower
/// level clears.
pub fn audit_cleared_batch(
    market: &MarketParams,
    revealed: &[RevealedOrder],
    result: &CertifiedBatchResult,
    entries: &[LiveSlotEntry],
) -> Result<VerifiedEquilibrium, ClearingError> {
    let orders = book_of(market, revealed)?;
    if result.market_id != market.market_id()
        || (result.clearing_price_p_star as usize) >= market.price_table.len()
        || entries.len() != revealed.len()
        || result.live_count_b as usize != entries.len()
        || result.entries_chain_hash != hash_live_list(entries)
    {
        return Err(ClearingError::InvalidBatchTransition);
    }
    let price = i64::try_from(result.clearing_price_p_star).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
    let mut lot_allocations = Vec::with_capacity(entries.len());
    for (order, entry) in revealed.iter().zip(entries) {
        if entry.slot_id != order.slot_id
            || entry.cm_deposit != order.cm_deposit
            || entry.kappa_hat != order.kappa_hat
        {
            return Err(ClearingError::InvalidBatchTransition);
        }
        lot_allocations.push(compute_total_order_fill(
            market.shape.field,
            order.limit_level,
            order.quantity,
            order.pad_kappa,
            result.clearing_price_p_star,
            entry.opened_z,
            entry.kappa_hat,
        )?);
    }
    let prices = vec![price];
    let dual_witnesses = orders
        .iter()
        .map(|o| {
            o.evaluate_at_prices(&prices)
                .map(|(indirect_utility, _)| DualOrderWitness { indirect_utility })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let cert = WalrasianCertificate {
        prices,
        lot_allocations,
        dual_witnesses,
        venue_minted_sets: 0,
        free_disposal: vec![0],
    };
    verify_walrasian_certificate(1, &orders, &[0], None, &cert, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::root4_padded;
    use crate::settle::{
        BindWitness, DepositOpeningWitness, DepositTerms, MaskedOrderFields, OrderShape,
        SettlePublic, SettlementLedger, compute_payout_amounts, derive_validator_leaf_salt,
        note5_commit, settle_nullifier, share_leaf_hash,
    };

    const BATCH: u64 = 3;
    const ALPHAS: [u32; 4] = [1, 2, 3, 4];

    fn market() -> MarketParams {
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

    struct Trader {
        terms: DepositTerms,
        deposit_salt: [u8; 24],
        deposit_index: u32,
        cm_deposit: Hash,
        amount: u64,
        asset: Hash,
        revealed: RevealedOrder,
    }

    /// Shield, deposit worst-case collateral, reserve a slot, post the masked order string and
    /// collect `2f + 1 = 3` validator `BIND` confirmations.
    fn admit(ledger: &mut SettlementLedger, tag: u8, limit_level: u64, quantity: u64, side_sell: bool) -> Trader {
        let market = ledger.market.clone();
        let field = market.shape.field;
        let owner = [tag; 32];
        let holder = [tag ^ 0x80; 32];
        let (asset, amount) = market.worst_case_collateral(limit_level, quantity, side_sell).unwrap();
        let (_, funding) = ledger
            .shield_ordinary_note(asset, amount + 7, owner, [tag; 24])
            .unwrap();
        let terms = DepositTerms {
            market_id: market.market_id(),
            batch_id: BATCH,
            pad_kappa: 1_000 + u32::from(tag),
            limit_level,
            quantity,
            side_sell,
            slot_holder_pk: holder,
            payout_owner: owner,
            salt_money: [tag.wrapping_add(1); 24],
            salt_goods: [tag.wrapping_add(2); 24],
        };
        let deposit_salt = [tag.wrapping_add(3); 24];
        let (deposit_index, cm_deposit, _, _) = ledger
            .create_deposit_joinsplit(funding, amount, terms, deposit_salt, [tag.wrapping_add(4); 24])
            .unwrap();
        let slot_id = ledger.reserve_slot(BATCH, holder, cm_deposit);

        let mask = MaskedOrderFields::from_order(&market.shape, 1, false, 3).unwrap();
        let phi0 = vec![market.shape.pack_fields(&mask).unwrap(), 77 + u32::from(tag)];
        let phi1 = vec![123 + u32::from(tag), 45];
        let delta = MaskedOrderFields::from_order(&market.shape, limit_level, side_sell, quantity)
            .unwrap()
            .minus(&market.shape, &mask)
            .encode(&market.shape)
            .unwrap();
        let kappa_hat = field.sub(terms.pad_kappa, phi1[0]);
        let kem_secrets: Vec<[u8; 32]> = (0..4u8).map(|j| [j + tag; 32]).collect();
        let leaf_salts: Vec<[u8; 24]> = kem_secrets
            .iter()
            .map(|k| derive_validator_leaf_salt(k, BATCH, slot_id))
            .collect();
        let leaves: Vec<Hash> = ALPHAS
            .iter()
            .enumerate()
            .map(|(j, &a)| {
                share_leaf_hash(
                    BATCH,
                    slot_id,
                    (j + 1) as u32,
                    field.eval_poly(&phi0, a).unwrap(),
                    field.eval_poly(&phi1, a).unwrap(),
                    &leaf_salts[j],
                )
            })
            .collect();
        ledger
            .post_order_string(BATCH, slot_id, delta, kappa_hat, root4_padded(&leaves), true)
            .unwrap();
        let witness = BindWitness {
            asset_id: asset,
            amount,
            terms,
            deposit_salt,
            phi0_coeffs: phi0.clone(),
            phi1_coeffs: phi1.clone(),
            leaf_salts,
        };
        let root = ledger.pool_tree.root();
        let path = ledger.pool_tree.prove(deposit_index).unwrap();
        for j in 0..3 {
            ledger
                .validator_confirm_slot(
                    BATCH,
                    slot_id,
                    j,
                    &root,
                    &path,
                    &witness,
                    field.eval_poly(&phi0, ALPHAS[j]).unwrap(),
                    field.eval_poly(&phi1, ALPHAS[j]).unwrap(),
                    &kem_secrets[j],
                )
                .unwrap();
        }
        Trader {
            terms,
            deposit_salt,
            deposit_index,
            cm_deposit,
            amount,
            asset,
            revealed: RevealedOrder {
                slot_id,
                cm_deposit,
                limit_level,
                quantity,
                side_sell,
                pad_kappa: terms.pad_kappa,
                kappa_hat,
            },
        }
    }

    /// Seven traders across four price levels: deposits -> `BIND` admission -> solver ->
    /// `RESULT` / `POST` / `FINAL` -> every `SETTLE`, with vault conservation checked at each
    /// stage and every payout checked against the trader's own limit.
    #[test]
    fn solver_clears_admitted_book_and_ledger_settles_every_trader_with_conservation() {
        let market = market();
        let mut ledger = SettlementLedger::new(market.clone(), 1, ALPHAS.to_vec()).unwrap();
        // (tag, limit level, lots, sell?)
        let book = [
            (0xA1, 3, 5, false),
            (0xA2, 2, 4, false),
            (0xA3, 1, 6, false),
            (0xB1, 0, 3, true),
            (0xB2, 1, 4, true),
            (0xB3, 2, 5, true),
            (0xB4, 3, 2, true),
        ];
        let traders: Vec<Trader> = book
            .iter()
            .map(|&(tag, level, lots, sell)| admit(&mut ledger, tag, level, lots, sell))
            .collect();
        assert_eq!(ledger.decide_live_slots(BATCH).len(), traders.len());
        assert!(ledger.verify_conservation_invariant());

        let revealed: Vec<RevealedOrder> = traders.iter().map(|t| t.revealed).collect();
        let cleared = clear_single_good_batch(&market, BATCH, &revealed).unwrap();
        // Level 1 leaves excess demand: buyers above it want 9 lots and sellers above it keep 7,
        // which is 16 against the 14 lots brought. Level 2 clears with the level-2 buyer filled
        // and the level-2 seller retaining 3 of 5.
        assert_eq!(cleared.result.clearing_price_p_star, 2);
        assert_eq!(cleared.fills, vec![5, 4, 0, 0, 0, 3, 2]);
        let net: i128 = cleared.equilibrium.verified.net_basket_trades.iter().sum();
        assert_eq!(net, 0);
        audit_cleared_batch(&market, &revealed, &cleared.result, &cleared.entries).unwrap();

        ledger.post_result(100, cleared.result).unwrap();
        ledger.post_live_entries(110, BATCH, &cleared.entries).unwrap();
        ledger.finalize_batch(120, BATCH).unwrap();
        assert!(ledger.verify_conservation_invariant());

        let p_star = cleared.result.clearing_price_p_star;
        let (mut money_out, mut goods_out) = (0u128, 0u128);
        for (trader, (entry, &fill)) in traders.iter().zip(cleared.entries.iter().zip(&cleared.fills)) {
            let t = &trader.terms;
            let (money, goods) =
                compute_payout_amounts(&market, t.limit_level, t.quantity, t.side_sell, p_star, fill).unwrap();
            let (note_m, note_g) = ledger
                .execute_settle(
                    BATCH,
                    &SettlePublic {
                        pool_root: ledger.pool_tree.root(),
                        pool_scope: market.pool_scope,
                        cm_deposit: trader.cm_deposit,
                        nullifier: settle_nullifier(&trader.cm_deposit, &market.pool_scope),
                        market_id: market.market_id(),
                        batch_id: BATCH,
                        clearing_price_p_star: p_star,
                        opened_z: entry.opened_z,
                        kappa_hat: entry.kappa_hat,
                        cm_money: note5_commit(&market.money_asset, money, &t.payout_owner, &[0; 32], &t.salt_money),
                        cm_goods: note5_commit(&market.goods_asset, goods, &t.payout_owner, &[0; 32], &t.salt_goods),
                    },
                    &DepositOpeningWitness {
                        asset_id: trader.asset,
                        amount: trader.amount,
                        terms: *t,
                        deposit_salt: trader.deposit_salt,
                        pool_path: ledger.pool_tree.prove(trader.deposit_index).unwrap(),
                    },
                )
                .unwrap();
            assert_eq!((note_m.amount, note_g.amount), (money, goods));
            assert!(ledger.verify_conservation_invariant());
            money_out += u128::from(money);
            goods_out += u128::from(goods);

            // The trader's own limit at the published level: nobody buys above or sells below it.
            let lots_out = t.quantity - fill;
            if t.side_sell {
                assert!(lots_out == 0 || p_star >= t.limit_level);
                assert_eq!(money, market.price_table[p_star as usize] * lots_out);
            } else {
                assert!(fill == 0 || p_star <= t.limit_level);
                assert_eq!(goods, market.lot_atoms * fill);
            }
        }
        // Everything deposited as collateral came back out as payouts: nothing minted or burnt.
        let deposited_money: u128 = traders.iter().filter(|t| !t.terms.side_sell).map(|t| u128::from(t.amount)).sum();
        let deposited_goods: u128 = traders.iter().filter(|t| t.terms.side_sell).map(|t| u128::from(t.amount)).sum();
        assert_eq!((money_out, goods_out), (deposited_money, deposited_goods));
    }

    /// The audit refuses results a solver-free committee could try to pass off: a clearing level
    /// that is an equilibrium but not the least one, fills that do not net, an in-the-money
    /// order left short, and a list that does not match its certified hash.
    #[test]
    fn audit_rejects_non_least_non_netting_and_mismatched_results() {
        let market = market();
        let order = |slot_id: u32, limit_level, quantity, side_sell| RevealedOrder {
            slot_id,
            cm_deposit: [slot_id as u8 + 1; 32],
            limit_level,
            quantity,
            side_sell,
            pad_kappa: 40 + slot_id,
            kappa_hat: 9 + slot_id,
        };
        // One buyer at level 3 for 2 lots, one seller at level 1 with 2 lots: levels 1..=3 all
        // clear with the same fills; level 1 is the least.
        let revealed = [order(0, 3, 2, false), order(1, 1, 2, true)];
        let cleared = clear_single_good_batch(&market, BATCH, &revealed).unwrap();
        assert_eq!((cleared.result.clearing_price_p_star, cleared.fills.clone()), (1, vec![2, 0]));
        audit_cleared_batch(&market, &revealed, &cleared.result, &cleared.entries).unwrap();

        let field = market.shape.field;
        let entries_for = |fills: [u32; 2]| -> Vec<LiveSlotEntry> {
            revealed
                .iter()
                .zip(fills)
                .map(|(o, fill)| LiveSlotEntry {
                    slot_id: o.slot_id,
                    cm_deposit: o.cm_deposit,
                    opened_z: field.sub(field.add(fill, o.pad_kappa), o.kappa_hat),
                    kappa_hat: o.kappa_hat,
                })
                .collect()
        };
        let result_for = |level: u64, entries: &[LiveSlotEntry]| CertifiedBatchResult {
            clearing_price_p_star: level,
            entries_chain_hash: hash_live_list(entries),
            ..cleared.result
        };

        // Level 2 is a genuine equilibrium with the same fills, yet favours the seller.
        let same = entries_for([2, 0]);
        assert_eq!(
            audit_cleared_batch(&market, &revealed, &result_for(2, &same), &same),
            Err(ClearingError::NotLeastClearingPrice)
        );
        // At level 1 the seller is marginal; opening it as "retains 1" breaks netting.
        let unbalanced = entries_for([2, 1]);
        assert!(matches!(
            audit_cleared_batch(&market, &revealed, &result_for(1, &unbalanced), &unbalanced),
            Err(ClearingError::MarketClearingMismatch { .. })
        ));
        // At level 3 the buyer is marginal and can be opened short, the seller sells everything:
        // per-order optimal, but supply no longer clears.
        let short = entries_for([1, 0]);
        assert!(matches!(
            audit_cleared_batch(&market, &revealed, &result_for(3, &short), &short),
            Err(ClearingError::MarketClearingMismatch { .. })
        ));
        // A list other than the one the result commits to.
        assert_eq!(
            audit_cleared_batch(&market, &revealed, &cleared.result, &unbalanced),
            Err(ClearingError::InvalidBatchTransition)
        );
        // Revealed orders out of slot order are not a batch.
        let swapped = [revealed[1], revealed[0]];
        assert_eq!(
            clear_single_good_batch(&market, BATCH, &swapped).map(|c| c.fills),
            Err(ClearingError::InvalidBatchTransition)
        );
    }
}
