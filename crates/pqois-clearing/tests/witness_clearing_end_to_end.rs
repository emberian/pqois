//! The witness authority welded to clearing: one dark batch travels from shielded deposits
//! through `Seal`, `Cut` and `Release` into the equilibrium solver and out through `SETTLE`.

use pqois_clearing::bridge::{RevealedOrder, audit_cleared_batch, clear_single_good_batch};
use pqois_clearing::settle::{
    BatchResolutionState, BindWitness, DepositOpeningWitness, DepositTerms, MarketParams,
    MaskedOrderFields, OrderShape, SettlePublic, SettlementLedger, compute_payout_amounts,
    compute_total_order_fill, derive_validator_leaf_salt, note5_commit, settle_nullifier,
    share_leaf_hash,
};
use pqois_clearing::{ClearingError, Hash, root4_padded, take};
use pqois_witness::authority::{
    ChainDigest, CutRequest, FinalityCert, Roster, SealAggregator, SealTag, SignedCut,
    TurnCutOutcome, TurnRequestDisposition, WitnessSeat, verify_turn_consumed_cut,
};
use pqois_witness::commit::{BlockLengthTree, KeyTriedDict};
use pqois_witness::puncture::{
    EpochVoteLayout, EpochVoter, MemDurableStore, RecordName, StoreSink, Winternitz,
};
use pqois_witness::{CellId, MemberId, WitnessError, keccak256};
use std::collections::{BTreeMap, BTreeSet};
use zeroize::Zeroizing;

const BATCH: u64 = 7;
/// Evaluation point of committee member `j` on every trader's mask and pad polynomials.
const ALPHAS: [u32; 4] = [1, 2, 3, 4];
/// Members that act on this batch. Member 3 stays silent throughout: the one fault `f = 1` covers.
const ACTIVE: [usize; 3] = [0, 1, 2];
/// Slots a batch may reserve. Each seat commits one release share per slot before any order exists.
const SLOT_CAPACITY: u32 = 8;
/// Turn refusal code for an order whose release shares fell short of the threshold.
const RELEASE_WITHHELD: u32 = 1;

/// `(owner tag, limit level, lots, sell?)` over the price table `[100, 200, 300, 400]` at 50
/// atoms a lot. At level 1 the two upper buyers want 9 lots and the top seller keeps its 2,
/// against 9 lots brought in all; at level 2 the middle buyer is marginal and takes 2 of its 4.
const BOOK: [(u8, u64, u64, bool); 6] = [
    (0xA1, 3, 5, false),
    (0xA2, 2, 4, false),
    (0xA3, 0, 6, false),
    (0xB1, 0, 3, true),
    (0xB2, 1, 4, true),
    (0xB3, 3, 2, true),
];
/// Lots bought (buyers) or kept (sellers) at level 2.
const FILLS: [u64; 6] = [5, 2, 0, 0, 0, 2];
/// `(money, goods)` atoms each trader leaves with at level 2.
const PAYOUTS: [(u64, u64); 6] = [(500, 250), (600, 100), (600, 0), (900, 0), (1_200, 0), (0, 100)];
/// Position in the cut of the cheapest seller, the order a price-raising committee would drop.
const CENSORED: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct SeatSlot(u32);

impl RecordName for SeatSlot {
    fn record_name(&self) -> String {
        format!("seat-{}", self.0)
    }
    fn parse_name(name: &str) -> Option<Self> {
        name.strip_prefix("seat-")?.parse().ok().map(SeatSlot)
    }
}

/// Member `j`'s points `(Phi_0(alpha_j), Phi_1(alpha_j))`, by slot.
type DealtShares = BTreeMap<u32, (u32, u32)>;

/// What a trader keeps to itself: the opening of its deposit note.
struct Trader {
    terms: DepositTerms,
    asset: Hash,
    amount: u64,
    deposit_salt: [u8; 24],
    deposit_index: u32,
    cm_deposit: Hash,
}

/// The public half of a slot's order string, read back out of a custody blob.
struct PostedOrder {
    slot_id: u32,
    cm_deposit: Hash,
    kappa_hat: u32,
    delta: MaskedOrderFields,
}

fn epoch_voters(store: &mut MemDurableStore<SeatSlot>) -> Vec<EpochVoter> {
    let layout = EpochVoteLayout {
        instance_id: [0xA7; 32],
        epoch: 1,
        first_height: 1,
        num_heights: 2,
        views_per_height: 1,
        w: Winternitz::W32,
    };
    (0..4u32)
        .map(|m| {
            let mut sink = StoreSink::new(&mut *store, SeatSlot(m));
            EpochVoter::initialize(
                m,
                layout,
                Zeroizing::new([m as u8 + 1; 32]),
                Zeroizing::new([m as u8 + 51; 32]),
                &mut sink,
            )
            .unwrap()
        })
        .collect()
}

fn market(committee_id: Hash) -> MarketParams {
    MarketParams {
        money_asset: [0x10; 32],
        goods_asset: [0x20; 32],
        price_table: vec![100, 200, 300, 400],
        lot_atoms: 50,
        shape: OrderShape::block_256_q8(),
        mode_tag: 0,
        result_deadline: 1_000,
        post_window: 200,
        committee_id,
        pool_scope: [0xDD; 32],
    }
}

/// The market is the cell; a slot of this batch is one single-writer tag in it.
fn slot_tag(cell: &CellId, slot_id: u32) -> SealTag {
    SealTag {
        cell: *cell,
        seq: (BATCH << 32) | u64::from(slot_id),
    }
}

fn custody_digest(blob: &[u8]) -> Hash {
    keccak256(&[b"pqois/v1/custody-blob", blob])
}

/// Shield, deposit worst-case collateral, reserve a slot, post the masked order string, deal
/// every committee member its point, and collect the active members' `BIND` confirmations.
fn admit(
    ledger: &mut SettlementLedger,
    dealt: &mut [DealtShares],
    tag: u8,
    limit_level: u64,
    quantity: u64,
    side_sell: bool,
) -> Trader {
    let market = ledger.market.clone();
    let field = market.shape.field;
    let (owner, holder) = ([tag; 32], [tag ^ 0x80; 32]);
    let (asset, amount) = market.worst_case_collateral(limit_level, quantity, side_sell).unwrap();
    let (_, funding) = ledger.shield_ordinary_note(asset, amount + 7, owner, [tag; 24]).unwrap();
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

    let mask =
        MaskedOrderFields::from_order(&market.shape, u64::from(tag), tag & 1 == 1, u64::from(tag >> 1)).unwrap();
    let phi0 = vec![market.shape.pack_fields(&mask).unwrap(), 77 + u32::from(tag)];
    let phi1 = vec![123 + 3 * u32::from(tag), 45 + u32::from(tag)];
    let delta = MaskedOrderFields::from_order(&market.shape, limit_level, side_sell, quantity)
        .unwrap()
        .minus(&market.shape, &mask)
        .encode(&market.shape)
        .unwrap();
    let kappa_hat = field.sub(terms.pad_kappa, phi1[0]);
    let kem_secrets: Vec<[u8; 32]> = (0..4u8).map(|j| [tag.wrapping_add(j); 32]).collect();
    let leaf_salts: Vec<[u8; 24]> = kem_secrets
        .iter()
        .map(|k| derive_validator_leaf_salt(k, BATCH, slot_id))
        .collect();
    let points: Vec<(u32, u32)> = ALPHAS
        .iter()
        .map(|&a| (field.eval_poly(&phi0, a).unwrap(), field.eval_poly(&phi1, a).unwrap()))
        .collect();
    let leaves: Vec<Hash> = points
        .iter()
        .zip(&leaf_salts)
        .enumerate()
        .map(|(j, (&(y0, y1), salt))| share_leaf_hash(BATCH, slot_id, j as u32 + 1, y0, y1, salt))
        .collect();
    ledger
        .post_order_string(BATCH, slot_id, delta, kappa_hat, root4_padded(&leaves), true)
        .unwrap();
    for (inbox, &point) in dealt.iter_mut().zip(&points) {
        inbox.insert(slot_id, point);
    }

    let witness = BindWitness {
        asset_id: asset,
        amount,
        terms,
        deposit_salt,
        phi0_coeffs: phi0,
        phi1_coeffs: phi1,
        leaf_salts,
    };
    let root = ledger.pool_tree.root();
    let path = ledger.pool_tree.prove(deposit_index).unwrap();
    for j in ACTIVE {
        let (y0, y1) = dealt[j][&slot_id];
        ledger
            .validator_confirm_slot(BATCH, slot_id, j, &root, &path, &witness, y0, y1, &kem_secrets[j])
            .unwrap();
    }
    Trader {
        terms,
        asset,
        amount,
        deposit_salt,
        deposit_index,
        cm_deposit,
    }
}

/// The bytes a forced-inclusion request carries for one slot: its deposit and its public order
/// string, exactly as the ledger admitted them.
fn order_blob(ledger: &SettlementLedger, slot_id: u32) -> Vec<u8> {
    let slot = &ledger.batch_slots[&BATCH][slot_id as usize];
    let (delta, kappa_hat, shares_root) = slot.posted_string.as_ref().expect("a live slot carries a string");
    let mut out = Vec::new();
    out.extend_from_slice(&ledger.market.market_id());
    out.extend_from_slice(&BATCH.to_le_bytes());
    out.extend_from_slice(&slot_id.to_le_bytes());
    out.extend_from_slice(&slot.cm_deposit);
    out.extend_from_slice(&kappa_hat.to_le_bytes());
    out.extend_from_slice(shares_root);
    out.extend_from_slice(delta);
    out
}

fn parse_order_blob(market: &MarketParams, mut bytes: &[u8]) -> PostedOrder {
    assert_eq!(take(&mut bytes), Some(market.market_id()));
    assert_eq!(take(&mut bytes).map(u64::from_le_bytes), Some(BATCH));
    let slot_id = u32::from_le_bytes(take(&mut bytes).unwrap());
    let cm_deposit = take(&mut bytes).unwrap();
    let kappa_hat = u32::from_le_bytes(take(&mut bytes).unwrap());
    let _shares_root: Hash = take(&mut bytes).unwrap();
    PostedOrder {
        slot_id,
        cm_deposit,
        kappa_hat,
        delta: MaskedOrderFields::decode(&market.shape, bytes).unwrap(),
    }
}

/// Unmask a posted order from points on its mask and pad polynomials: `BIND` clauses 3 to 5
/// read backwards.
fn open_order(
    market: &MarketParams,
    posted: &PostedOrder,
    mask_points: &[(u32, u32)],
    pad_points: &[(u32, u32)],
) -> RevealedOrder {
    let field = market.shape.field;
    let mask = market.shape.unpack_fields(field.interpolate_at_zero(mask_points).unwrap()).unwrap();
    let (limit_level, quantity, side_sell) = posted.delta.invert_with_mask(&market.shape, &mask).unwrap();
    RevealedOrder {
        slot_id: posted.slot_id,
        cm_deposit: posted.cm_deposit,
        limit_level,
        quantity,
        side_sell,
        pad_kappa: field.add(posted.kappa_hat, field.interpolate_at_zero(pad_points).unwrap()),
        kappa_hat: posted.kappa_hat,
    }
}

/// The clearing turn over a signed cut. For each request, in cut order: take the order string
/// out of seat custody, ask every seat to release on the sealed tag, and open the order from
/// the points of the seats whose release share verified. An order short of `kappa` such seats
/// is refused and stays out of the book.
fn consume_cut(
    market: &MarketParams,
    cut: &SignedCut,
    cert: &FinalityCert,
    seats: &[WitnessSeat],
    dealt: &[DealtShares],
    kappa: usize,
) -> (Vec<RevealedOrder>, Vec<TurnCutOutcome>) {
    let mut book = Vec::new();
    let mut outcomes = Vec::new();
    for request in &cut.requests {
        let blob = seats
            .iter()
            .find_map(|seat| seat.get_custody_blob(&request.payload_digest))
            .expect("a signing seat keeps the payload");
        let posted = parse_order_blob(market, blob);
        let tag = slot_tag(&request.cell, posted.slot_id);
        // Neither crate has a threshold-decryption primitive: a verified release share gates
        // the hand-over of that seat's dealt point by this check, not by a key.
        let (mask_points, pad_points): (Vec<_>, Vec<_>) = seats
            .iter()
            .zip(dealt)
            .filter_map(|(seat, inbox)| {
                let dict_proof = seat.state_dict.prove(&tag.dict_key());
                let share = seat
                    .release_share(tag, request.payload_digest, cert, &dict_proof, kappa)
                    .ok()?;
                seat.release_commitment().verify_share(&share).ok()?;
                let (alpha, (y0, y1)) = (ALPHAS[share.member as usize], inbox[&posted.slot_id]);
                Some(((alpha, y0), (alpha, y1)))
            })
            .unzip();
        let disposition = if mask_points.len() >= kappa {
            book.push(open_order(market, &posted, &mask_points, &pad_points));
            TurnRequestDisposition::Consumed
        } else {
            TurnRequestDisposition::Refused {
                reason_code: RELEASE_WITHHELD,
            }
        };
        outcomes.push(TurnCutOutcome {
            request_id: request.request_id,
            payload_digest: custody_digest(blob),
            disposition,
        });
    }
    (book, outcomes)
}

/// `SETTLE` as the trader runs it: from its own deposit opening and nothing but what the
/// ledger resolved. Returns the `(money, goods)` atoms of the two payout notes.
fn settle(ledger: &mut SettlementLedger, trader: &Trader) -> (u64, u64) {
    let market = ledger.market.clone();
    let Some(BatchResolutionState::Resolved {
        clearing_price_p_star,
        entries_by_deposit,
    }) = ledger.batch_states.get(&BATCH)
    else {
        panic!("batch is not resolved");
    };
    let (p_star, entry) = (*clearing_price_p_star, entries_by_deposit[&trader.cm_deposit]);
    let t = &trader.terms;
    let fill = compute_total_order_fill(
        market.shape.field,
        t.limit_level,
        t.quantity,
        t.pad_kappa,
        p_star,
        entry.opened_z,
        entry.kappa_hat,
    )
    .unwrap();
    let (money, goods) =
        compute_payout_amounts(&market, t.limit_level, t.quantity, t.side_sell, p_star, fill).unwrap();
    let public = SettlePublic {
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
    };
    let opening = DepositOpeningWitness {
        asset_id: trader.asset,
        amount: trader.amount,
        terms: *t,
        deposit_salt: trader.deposit_salt,
        pool_path: ledger.pool_tree.prove(trader.deposit_index).unwrap(),
    };
    let (note_money, note_goods) = ledger.execute_settle(BATCH, &public, &opening).unwrap();
    (note_money.amount, note_goods.amount)
}

/// Six traders and a four-seat committee (`n = 4, q = 3, f = 1`) take one batch end to end:
/// deposits and `BIND` admission; `Seal` of every live order string into one finality
/// certificate; a signed `Cut` over those strings held in seat custody; a clearing turn that
/// consumes exactly the cut, opening each order only on `kappa` verified `Release` shares; the
/// least-price equilibrium of the opened book; `RESULT` / `POST` / `FINAL`; and every `SETTLE`,
/// with vault conservation held throughout. Along the way: an unratified release is refused,
/// a turn that drops or reorders a cut request is rejected, and a result cleared from a
/// censored book fails the audit against the cut-derived one.
#[test]
fn sealed_cut_is_released_cleared_and_settled_with_conservation() {
    // Committee: voters, then the roster, then one seat per member from that roster.
    let mut store = MemDurableStore::<SeatSlot>::new();
    let voters = epoch_voters(&mut store);
    let roster = Roster::new(voters.iter().map(|v| v.record().clone()).collect(), 4, 3, 1, 0).unwrap();
    let kappa = roster.q;
    let market = market(roster.digest());
    let cell: CellId = market.market_id();
    let slot_tags: Vec<SealTag> = (0..SLOT_CAPACITY).map(|o| slot_tag(&cell, o)).collect();
    let mut seats: Vec<WitnessSeat> = voters
        .into_iter()
        .map(|voter| {
            let seed = Zeroizing::new([voter.record().member as u8 + 101; 32]);
            WitnessSeat::new(
                voter,
                roster.clone(),
                ChainDigest::genesis(),
                BlockLengthTree::empty(),
                KeyTriedDict::empty(),
                seed,
                slot_tags.clone(),
            )
            .unwrap()
        })
        .collect();

    // Traders. Slot 0 goes to a squatter that never posts a string, so it is not live.
    let mut ledger = SettlementLedger::new(market.clone(), roster.f, ALPHAS.to_vec()).unwrap();
    let mut dealt = vec![DealtShares::new(); roster.n];
    let squatted = ledger.reserve_slot(BATCH, [0xEE; 32], [0xEF; 32]);
    let traders: Vec<Trader> = BOOK
        .iter()
        .map(|&(tag, level, lots, sell)| admit(&mut ledger, &mut dealt, tag, level, lots, sell))
        .collect();
    let live = ledger.decide_live_slots(BATCH);
    assert_eq!(live, [1, 2, 3, 4, 5, 6]);
    assert!(ledger.verify_conservation_invariant());

    // Seal: one admission per live slot, binding its tag to the digest of its order string.
    let blobs: Vec<(Hash, Vec<u8>)> = live
        .iter()
        .map(|&slot| {
            let blob = order_blob(&ledger, slot);
            (custody_digest(&blob), blob)
        })
        .collect();
    let admissions: Vec<(SealTag, Hash)> = live
        .iter()
        .zip(&blobs)
        .map(|(&slot, (digest, _))| (slot_tag(&cell, slot), *digest))
        .collect();
    let mut aggregator = SealAggregator::new(roster.clone());
    let mut steps = Vec::new();
    for m in ACTIVE {
        let mut sink = StoreSink::new(&mut store, SeatSlot(m as u32));
        let (payload, vote) = seats[m].seal_admit(&admissions, &mut sink).unwrap();
        steps.push(aggregator.ingest(payload, vote, kappa).unwrap().unwrap());
        // A sealed tag cannot be re-pointed at another order string.
        assert_eq!(
            seats[m].seal_admit(&[(admissions[0].0, admissions[1].1)], &mut sink),
            Err(WitnessError::ConflictingSealAdmission)
        );
    }
    let cert = steps.pop().unwrap().expect("kappa ratify votes certify the batch");
    assert!(steps.iter().all(Option::is_none));
    assert_eq!(cert.verify(&roster, kappa), Ok(BTreeSet::from([0, 1, 2])));

    // Cut: one forced-inclusion request per sealed order, payloads into seat custody.
    let requests: Vec<CutRequest> = admissions
        .iter()
        .map(|&(tag, digest)| CutRequest {
            cell,
            request_id: tag.dict_key(),
            payload_digest: digest,
        })
        .collect();
    assert_eq!(
        seats[0].sign_cut_and_custody(&requests, &[(blobs[0].0, blobs[1].1.clone())]),
        Err(WitnessError::InvalidEncoding)
    );
    let signatures: Vec<(MemberId, Vec<u8>)> = ACTIVE
        .iter()
        .map(|&m| seats[m].sign_cut_and_custody(&requests, &blobs).unwrap())
        .collect();
    let cut = SignedCut {
        instance_id: roster.instance_id,
        epoch: roster.epoch,
        cut_height: seats[0].blocks.len(),
        requests_root: SignedCut::compute_requests_root(&requests),
        requests,
        signatures,
    };
    assert_eq!(cut.verify(&roster, kappa), Ok(()));

    // Release is gated on ratification of exactly this tag and digest by this seat's roster.
    let (tag, digest) = admissions[0];
    let proof = seats[0].state_dict.prove(&tag.dict_key());
    assert_eq!(
        seats[0].release_share(tag, admissions[1].1, &cert, &proof, kappa),
        Err(WitnessError::ShareNotRatified)
    );
    let thin_cert = FinalityCert {
        payload: cert.payload,
        votes: cert.votes[..kappa - 1].to_vec(),
    };
    assert_eq!(
        seats[0].release_share(tag, digest, &thin_cert, &proof, kappa),
        Err(WitnessError::InsufficientQuorum {
            got: kappa - 1,
            need: kappa
        })
    );
    assert_eq!(
        seats[3].release_share(tag, digest, &cert, &proof, kappa),
        Err(WitnessError::ShareNotRatified)
    );
    let unsealed = slot_tag(&cell, squatted);
    assert_eq!(
        seats[0].release_share(unsealed, digest, &cert, &seats[0].state_dict.prove(&unsealed.dict_key()), kappa),
        Err(WitnessError::ShareNotRatified)
    );
    let share = seats[0].release_share(tag, digest, &cert, &proof, kappa).unwrap();
    assert_eq!(seats[0].release_commitment().verify_share(&share), Ok(()));
    assert_eq!(
        seats[1].release_commitment().verify_share(&share),
        Err(WitnessError::InvalidSignature)
    );
    let mut forged = share.clone();
    forged.share_bytes[0] ^= 1;
    assert_eq!(
        seats[0].release_commitment().verify_share(&forged),
        Err(WitnessError::InvalidSignature)
    );

    // With no seat releasing, the turn opens nothing.
    let (unopened, withheld) = consume_cut(&market, &cut, &thin_cert, &seats, &dealt, kappa);
    assert!(unopened.is_empty());
    assert!(withheld.iter().all(|o| o.disposition
        == TurnRequestDisposition::Refused {
            reason_code: RELEASE_WITHHELD
        }));
    // Refusing everything still covers the cut; the refusals are handed back for the cell to judge.
    let refused = verify_turn_consumed_cut(&cell, &cut, &roster, kappa, &withheld).unwrap();
    assert_eq!(refused.len(), traders.len());
    assert!(refused.iter().all(|&(_, code)| code == RELEASE_WITHHELD));

    // The turn consumes the cut: every request opened, in cut order, from custody.
    let (book, outcomes) = consume_cut(&market, &cut, &cert, &seats, &dealt, kappa);
    assert!(outcomes.iter().all(|o| o.disposition == TurnRequestDisposition::Consumed));
    assert_eq!(verify_turn_consumed_cut(&cell, &cut, &roster, kappa, &outcomes), Ok(Vec::new()));
    assert_eq!(book.iter().map(|o| o.slot_id).collect::<Vec<_>>(), live);
    assert_eq!(book.len(), traders.len());
    for (order, trader) in book.iter().zip(&traders) {
        let t = &trader.terms;
        assert_eq!(
            (order.cm_deposit, order.limit_level, order.quantity, order.side_sell, order.pad_kappa),
            (trader.cm_deposit, t.limit_level, t.quantity, t.side_sell, t.pad_kappa)
        );
    }

    // Censorship: a turn that drops or reorders a request does not consume the cut, and the
    // committee cannot pass off a smaller or under-signed cut in its place.
    let mut dropped = outcomes.clone();
    dropped.remove(CENSORED);
    assert_eq!(
        verify_turn_consumed_cut(&cell, &cut, &roster, kappa, &dropped),
        Err(WitnessError::UnconsumedCutRequest)
    );
    let mut reordered = outcomes.clone();
    reordered.swap(0, 1);
    assert_eq!(
        verify_turn_consumed_cut(&cell, &cut, &roster, kappa, &reordered),
        Err(WitnessError::UnconsumedCutRequest)
    );
    let mut shrunk = cut.clone();
    shrunk.requests.remove(CENSORED);
    shrunk.requests_root = SignedCut::compute_requests_root(&shrunk.requests);
    assert_eq!(
        verify_turn_consumed_cut(&cell, &shrunk, &roster, kappa, &dropped),
        Err(WitnessError::InvalidSignature)
    );
    let mut under_signed = cut.clone();
    under_signed.signatures.truncate(kappa - 1);
    assert_eq!(
        verify_turn_consumed_cut(&cell, &under_signed, &roster, kappa, &outcomes),
        Err(WitnessError::InsufficientQuorum {
            got: kappa - 1,
            need: kappa
        })
    );

    // Solve the opened book.
    let cleared = clear_single_good_batch(&market, BATCH, &book).unwrap();
    assert_eq!(cleared.result.clearing_price_p_star, 2);
    assert_eq!(cleared.fills, FILLS);
    audit_cleared_batch(&market, &book, &cleared.result, &cleared.entries).unwrap();

    // Without the cheapest seller the rest of the book clears one level higher. Against its
    // own censored book that result is a sound equilibrium; against the cut-derived book it
    // is not a result for this batch.
    let mut censored_book = book.clone();
    censored_book.remove(CENSORED);
    let censored = clear_single_good_batch(&market, BATCH, &censored_book).unwrap();
    assert_eq!(censored.result.clearing_price_p_star, 3);
    audit_cleared_batch(&market, &censored_book, &censored.result, &censored.entries).unwrap();
    assert_eq!(
        audit_cleared_batch(&market, &book, &censored.result, &censored.entries),
        Err(ClearingError::InvalidBatchTransition)
    );

    // RESULT / POST / FINAL, then every trader settles.
    ledger.post_result(100, cleared.result).unwrap();
    ledger.post_live_entries(110, BATCH, &cleared.entries).unwrap();
    ledger.finalize_batch(120, BATCH).unwrap();
    assert!(ledger.verify_conservation_invariant());

    let p_star = cleared.result.clearing_price_p_star;
    let level_price = market.price_table[p_star as usize];
    let (mut money_out, mut goods_out) = (0u128, 0u128);
    for (trader, expected) in traders.iter().zip(PAYOUTS) {
        let (money, goods) = settle(&mut ledger, trader);
        assert!(ledger.verify_conservation_invariant());
        assert_eq!((money, goods), expected);
        // The trader's own limit at the published level: nobody buys above or sells below it.
        let t = &trader.terms;
        if t.side_sell {
            let sold = (trader.amount - goods) / market.lot_atoms;
            assert!(sold == 0 || p_star >= t.limit_level);
            assert_eq!(money, level_price * sold);
        } else {
            let bought = goods / market.lot_atoms;
            assert!(bought == 0 || p_star <= t.limit_level);
            assert_eq!(trader.amount - money, level_price * bought);
        }
        money_out += u128::from(money);
        goods_out += u128::from(goods);
    }
    // Everything deposited as collateral came back out as payouts, asset by asset.
    let deposited = |sell: bool| -> u128 {
        traders
            .iter()
            .filter(|t| t.terms.side_sell == sell)
            .map(|t| u128::from(t.amount))
            .sum()
    };
    assert_eq!((money_out, goods_out), (deposited(false), deposited(true)));
}
