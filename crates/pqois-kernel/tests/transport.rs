//! Cells on ledgers with real witnesses: heterogeneous cells stitched in one step, implementations
//! replaced under them, and steps across authorities that share nothing.

mod common;

use common::{
    Holder, Receipts, Witnesses, admission, assets, hall, label, mapped, n, open_mint, open_state, sealed_step, sign_descriptor,
    step, w, wallet, words_of, ws,
};
use pqois_clearing::unimodular::{BasketShape, OrderSide, UnimodularOrder};
use pqois_kernel::cell::{Opening, Refusal, State, Turn, Upgrade, bundle_digest, state_root};
use pqois_kernel::certificate::{CertificateError, library};
use pqois_kernel::clearing::{Batch, CLEARING_VERIFIER, ClearingVerifier};
use pqois_kernel::ledger::{Arbitrated, Issue, Ledger, Seals, sealed_arbitrated_digest, sealed_bundle_digest};
use pqois_kernel::program::{ExternalVerifier, Keccak, Oracle};
use pqois_kernel::signature::SIGNATURE_WORDS;
use pqois_kernel::word::Word;
use pqois_witness::commit::{
    ArbiterEngine, Descriptor, Outcome, PanelVoteEvidence, ParticipantEngine, ParticipantLeg, SelfContainedReceipt,
};
use pqois_witness::{CellId, Hash, WitnessError};
use std::collections::{BTreeMap, BTreeSet};

fn seal(by: &mut Witnesses, turns: &[Turn]) -> SelfContainedReceipt {
    let d: Vec<_> = turns.iter().enumerate().map(|(i, t)| (t.cell, t.seq, sealed_bundle_digest(turns, i))).collect();
    by.seal(&d)
}

/// Seal and take steps that should go through.
fn go(l: &mut Ledger, by: &mut Witnesses, oracle: &dyn Oracle, turns: &[Turn]) {
    let r = seal(by, turns);
    l.stitch_and_transport(turns, &Seals::Local(&r), oracle).unwrap();
    assert!(l.supply_holds());
}

struct Town {
    ledger: Ledger,
    by: Witnesses,
    mint: Holder,
    ann: Holder,
    bo: Holder,
    mint_id: CellId,
    ann_id: CellId,
    bo_id: CellId,
    hall_id: CellId,
}

/// One authority, a mint that issued everything, two wallets, a hall. Ann runs `clear` and allows
/// verifiers 2 and 3, Bo runs `batched` and allows nothing.
fn town(heights: u32) -> Town {
    let by = Witnesses::new(7, heights);
    let (mint, ann, bo) = (Holder::new(1), Holder::new(2), Holder::new(3));
    let symbols = assets(&mint);
    let a = by.authority();
    let mut ledger = Ledger::new();
    let mint_id = open_mint(&mut ledger, &mint, wallet(&mint, symbols, a.clone(), &[]), [10_000, 500, 500]);
    let empty = |h: &Holder| open_state(vec![w(0), w(0), w(0), h.key()]);
    let trusting = wallet(&ann, symbols, a.clone(), &[label("attested"), label("shielded")]);
    let ann_id = ledger.open(trusting, &admission("clear"), empty(&ann), &[]).unwrap();
    let split = open_state([ws(&[0; 5]), vec![bo.key()]].concat());
    let bo_id = ledger.open(wallet(&bo, symbols, a.clone(), &[]), &admission("batched"), split, &[]).unwrap();
    let keeper = Holder::new(4);
    let hall_id = ledger.open(hall(&keeper, symbols, a, mint_id), &admission("hall"), empty(&keeper), &[]).unwrap();
    Town { ledger, by, mint, ann, bo, mint_id, ann_id, bo_id, hall_id }
}

impl Town {
    fn step(&self, id: CellId, inn: [u128; 3], out: [u128; 3]) -> Turn {
        step(self.ledger.cell(&id).unwrap(), inn, out, vec![])
    }
    /// `from` pays `to`, unsigned.
    fn pay(&self, from: CellId, to: CellId, what: [u128; 3]) -> [Turn; 2] {
        [self.step(from, [0; 3], what), self.step(to, what, [0; 3])]
    }
    /// Ann pays Bo money, signed.
    fn ann_pays(&self, money: u128) -> [Turn; 2] {
        let mut turns = self.pay(self.ann_id, self.bo_id, [money, 0, 0]);
        self.ann.sign_turn(&self.ledger, &mut turns, 0);
        turns
    }
    /// The mint pays: Ann in money, Bo in goods.
    fn fund(&mut self) {
        let mut turns = [
            self.step(self.mint_id, [0; 3], [3_000, 40, 60]),
            self.step(self.ann_id, [3_000, 0, 0], [0; 3]),
            self.step(self.bo_id, [0, 40, 60], [0; 3]),
        ];
        self.mint.sign_turn(&self.ledger, &mut turns, 0);
        go(&mut self.ledger, &mut self.by, &Keccak::alone(), &turns);
    }
    fn held(&self, id: CellId) -> Vec<Word> {
        self.ledger.cell(&id).unwrap().held()[..3].to_vec()
    }
    fn seal_upgrade(&mut self, u: &Upgrade) -> SelfContainedReceipt {
        self.by.seal(&[(u.cell, u.seq, u.sealed_digest())])
    }
    fn upgrade(&mut self, u: &Upgrade) {
        let r = self.seal_upgrade(u);
        self.ledger.upgrade(u, &r, &Keccak::alone()).unwrap();
        assert!(self.ledger.supply_holds());
    }
}

/// Ann buys complete sets and first goods from Bo, who sells each good, at the prices the hall finds.
fn book() -> Batch {
    let o = |b, s, p, q| UnimodularOrder::limit(b, s, p, q).unwrap();
    Batch::clear(
        2,
        vec![
            o(BasketShape::CompleteSet, OrderSide::Buy, 50, 10),
            o(BasketShape::SingleGood(0), OrderSide::Buy, 25, 5),
            o(BasketShape::SingleGood(0), OrderSide::Sell, 20, 30),
            o(BasketShape::SingleGood(1), OrderSide::Sell, 15, 30),
        ],
    )
    .unwrap()
}

/// Ann's and Bo's sides of the batch, and the hall's, for `money` in place of what the batch says.
fn batch_turns(t: &Town, b: &Batch, money: Option<u128>) -> [Turn; 3] {
    let f = b.verify().unwrap();
    let (pays, gets) = (money.unwrap_or(f.inn[0]), money.unwrap_or(f.out[0]));
    let hall = t.ledger.cell(&t.hall_id).unwrap();
    let mut turns = [
        t.step(t.ann_id, [0, f.out[1], f.out[2]], [pays, 0, 0]),
        t.step(t.bo_id, [gets, 0, 0], [0, f.inn[1], f.inn[2]]),
        step(hall, [pays, f.inn[1], f.inn[2]], [gets, f.out[1], f.out[2]], vec![b.digest()]),
    ];
    t.ann.sign_turn(&t.ledger, &mut turns, 0);
    t.bo.sign_turn(&t.ledger, &mut turns, 1);
    turns
}

#[test]
fn three_kinds_of_cell_clear_a_batch_in_one_step() {
    let mut t = town(4);
    t.fund();
    let b = book();
    let f = b.verify().unwrap();
    assert_eq!((f.inn[1], f.inn[2]), (15, 10));
    assert_eq!(f.inn, f.out);
    let mut clearing = ClearingVerifier::new();
    let turns = batch_turns(&t, &b, None);

    // A node that has not seen the batch decides nothing, and may not void the step.
    let oracle = Keccak::alone().with(CLEARING_VERIFIER, &clearing);
    assert_eq!(t.ledger.judge(&turns, &oracle), Err(Refusal::EvidenceMissing(t.hall_id)));
    clearing.insert(b.clone());
    // The same flows at a price that clears and is not the least, and flows of no batch at all.
    let mut dear = b.clone();
    dear.solution.certificate.prices[0] += 1;
    let named = clearing.insert(dear);
    let oracle = Keccak::alone().with(CLEARING_VERIFIER, &clearing);
    let mut other = turns.clone();
    other[2].proof = vec![vec![named]];
    assert_eq!(t.ledger.judge(&other, &oracle), Err(Refusal::Rejected(t.hall_id)));
    let cheap = batch_turns(&t, &b, Some(f.inn[0] - 1));
    assert_eq!(t.ledger.judge(&cheap, &oracle), Err(Refusal::Rejected(t.hall_id)));

    let r = seal(&mut t.by, &turns);
    let transport = t.ledger.stitch_and_transport(&turns, &Seals::Local(&r), &oracle).unwrap();
    // The ports were matched by symbol alone: three assets, each across all three cells.
    assert_eq!(transport.assets.len(), 3);
    assert!(transport.assets.values().all(|m| m.len() == 3));
    assert_eq!(t.held(t.ann_id), ws(&[3_000 - f.inn[0], 15, 10]));
    assert_eq!(t.held(t.bo_id), ws(&[f.inn[0], 25, 50]));
    assert_eq!(t.held(t.hall_id), ws(&[0, 0, 0]));
    assert!(t.ledger.supply_holds());
    // Once.
    let again = t.ledger.stitch_and_transport(&turns, &Seals::Local(&r), &oracle);
    assert_eq!(again, Err(Refusal::WrongSequence(t.ann_id)));
}

#[test]
fn a_step_is_refused_for_what_is_wrong_with_it() {
    let mut t = town(4);
    t.fund();
    let none = Keccak::alone();
    let money = t.ledger.cell(&t.ann_id).unwrap().identity().ports[0].symbol;
    let good = t.ann_pays(100);
    t.ledger.judge(&good, &none).unwrap();
    // More comes in than goes out, and less.
    for inn in [101, 99] {
        let mut turns = [good[0].clone(), t.step(t.bo_id, [inn, 0, 0], [0; 3])];
        t.ann.sign_turn(&t.ledger, &mut turns, 0);
        assert_eq!(t.ledger.judge(&turns, &none), Err(Refusal::Unbalanced(money)));
    }
    // More than Ann has: her balance would wrap around.
    let mut greedy = t.pay(t.ann_id, t.bo_id, [3_001, 0, 0]);
    greedy[0].post[0] = Word::ZERO.sub(Word::ONE);
    t.ann.sign_turn(&t.ledger, &mut greedy, 0);
    assert_eq!(t.ledger.judge(&greedy, &none), Err(Refusal::Rejected(t.ann_id)));
    // Ann's payment without anyone to take it, and one cell twice.
    assert_eq!(t.ledger.judge(&good[..1], &none), Err(Refusal::Unbalanced(money)));
    assert_eq!(t.ledger.judge(&[good[0].clone(), good[0].clone()], &none), Err(Refusal::BadBundle));
    assert_eq!(t.ledger.judge(&[], &none), Err(Refusal::BadBundle));
    // Balances that do not follow from the flows, by one good against the other: the money is right and the
    // two goods' errors would cancel if both challenges were the same.
    let mut traded = t.pay(t.ann_id, t.bo_id, [100, 0, 0]);
    traded[1].post[3] = w(41);
    traded[1].post[4] = w(59);
    t.ann.sign_turn(&t.ledger, &mut traded, 0);
    assert_eq!(t.ledger.judge(&traded, &none), Err(Refusal::Rejected(t.bo_id)));
    // Another state, generation or shape.
    let mut stale = good.clone();
    stale[1].pre_root = w(1);
    assert_eq!(t.ledger.judge(&stale, &none), Err(Refusal::StaleState(t.bo_id)));
    type Change = fn(&mut Turn);
    let changes: [Change; 4] = [
        |t| t.post.push(Word::ZERO),
        |t| t.auth.push(Word::ZERO),
        |t| t.inn[3] = Word::ONE,
        |t| t.proof[0] = vec![Word::ZERO; 65_537],
    ];
    for change in changes {
        let mut bent = good.clone();
        change(&mut bent[1]);
        assert_eq!(t.ledger.judge(&bent, &none), Err(Refusal::BadShape(t.bo_id)));
    }

    // A seal for other steps.
    let other = t.ann_pays(99);
    let r = seal(&mut t.by, &other);
    let wrong = t.ledger.stitch_and_transport(&good, &Seals::Local(&r), &none);
    assert_eq!(wrong, Err(Refusal::Witness(WitnessError::InvalidEncoding)));
    assert_eq!(t.held(t.ann_id)[0], w(3_000));
}

/// Whoever sees a signed step before it is sealed has a signature for that step in that bundle, and for
/// nothing else.
#[test]
fn a_signature_cannot_be_put_on_another_step() {
    let mut t = town(6);
    t.fund();
    let none = Keccak::alone();
    let mal = Holder::new(66);
    let symbols = assets(&t.mint);
    let state = open_state(vec![w(0), w(0), w(0), mal.key()]);
    let mal_id = t.ledger.open(wallet(&mal, symbols, t.by.authority(), &[]), &admission("clear"), state, &[]).unwrap();
    let seen = t.ann_pays(100);
    t.ledger.judge(&seen, &none).unwrap();
    let refused = Err(Refusal::Rejected(t.ann_id));

    // The very step Ann signed, word for word, with somebody else at the other end.
    let redirected = [seen[0].clone(), t.step(mal_id, [100, 0, 0], [0; 3])];
    assert_eq!(redirected[0], seen[0]);
    assert_eq!(t.ledger.judge(&redirected, &none), refused);
    // Beside somebody who takes a part of it.
    let mut shared = [seen[0].clone(), t.step(t.bo_id, [40, 0, 0], [0; 3]), t.step(mal_id, [60, 0, 0], [0; 3])];
    assert_eq!(t.ledger.judge(&shared, &none), refused);
    shared.swap(1, 2);
    assert_eq!(t.ledger.judge(&shared, &none), refused);
    // Another amount.
    let mut more = t.pay(t.ann_id, t.bo_id, [200, 0, 0]);
    more[0].auth.clone_from(&seen[0].auth);
    assert_eq!(t.ledger.judge(&more, &none), refused);
    // The same payment, with the key of the state after exchanged.
    let mut taken = seen.clone();
    taken[0].post[3] = mal.key();
    assert_eq!(t.ledger.judge(&taken, &none), refused);
    // The key alone, without paying anyone.
    let mut stolen = [t.step(t.ann_id, [0; 3], [0; 3])];
    stolen[0].post[3] = mal.key();
    stolen[0].auth.clone_from(&seen[0].auth);
    assert_eq!(t.ledger.judge(&stolen, &none), refused);
    // Not signed, signed by another key, or with one word of the signature changed.
    for i in [0, 40, SIGNATURE_WORDS - 1] {
        let mut bent = seen.clone();
        bent[0].auth[i] = bent[0].auth[i].add(Word::ONE);
        assert_eq!(t.ledger.judge(&bent, &none), refused);
    }
    let mut unsigned = t.pay(t.ann_id, t.bo_id, [100, 0, 0]);
    assert_eq!(t.ledger.judge(&unsigned, &none), refused);
    mal.sign_turn(&t.ledger, &mut unsigned, 0);
    assert_eq!(t.ledger.judge(&unsigned, &none), refused);
    // The next time, though the payment is the same.
    go(&mut t.ledger, &mut t.by, &none, &seen);
    let mut replayed = t.pay(t.ann_id, t.bo_id, [100, 0, 0]);
    replayed[0].auth.clone_from(&seen[0].auth);
    assert_eq!(t.ledger.judge(&replayed, &none), refused);
    // Ann can change her key, by a step she signs, and then the old one opens nothing.
    let new = Holder::new(22);
    let mut turns = [t.step(t.ann_id, [0; 3], [0; 3])];
    turns[0].post[3] = new.key();
    t.ann.sign_turn(&t.ledger, &mut turns, 0);
    go(&mut t.ledger, &mut t.by, &none, &turns);
    assert_eq!(t.ledger.judge(&t.ann_pays(100), &none), refused);
    let mut turns = t.pay(t.ann_id, t.bo_id, [100, 0, 0]);
    new.sign_turn(&t.ledger, &mut turns, 0);
    t.ledger.judge(&turns, &none).unwrap();
}

#[test]
fn a_sealed_step_that_is_refused_for_good_costs_a_sequence_number() {
    let mut t = town(4);
    t.fund();
    let none = Keccak::alone();
    // Ann signed, and Bo's side is wrong.
    let mut bad = t.pay(t.ann_id, t.bo_id, [100, 0, 0]);
    bad[1].post[3] = w(1_000);
    t.ann.sign_turn(&t.ledger, &mut bad, 0);
    let r = seal(&mut t.by, &bad);
    assert!(t.ledger.stitch_and_transport(&bad, &Seals::Local(&r), &none).is_err());
    // The digest is taken, so nothing else can be sealed at these numbers: without this, both cells stop.
    let before = (t.held(t.ann_id), t.held(t.bo_id));
    assert_eq!(t.ledger.void_refused(&bad, &Seals::Local(&r), &none), Ok(Refusal::Rejected(t.bo_id)));
    assert_eq!((t.held(t.ann_id), t.held(t.bo_id)), before);
    // Ann's key is the same, and her next signature is by another of its one-time keys.
    let good = t.ann_pays(100);
    assert_ne!(good[0].seq, bad[0].seq);
    let r = seal(&mut t.by, &good);
    assert_eq!(t.ledger.void_refused(&good, &Seals::Local(&r), &none), Err(Refusal::NotVoid));
    t.ledger.stitch_and_transport(&good, &Seals::Local(&r), &none).unwrap();
}

#[test]
fn what_runs_a_cell_changes_and_what_it_is_does_not() {
    let mut t = town(8);
    t.fund();
    let none = Keccak::alone();
    let id = t.ann_id;
    let (was, reading) = {
        let c = t.ledger.cell(&id).unwrap();
        (c.digests(), c.reading())
    };
    let u = t.ann.upgrade(t.ledger.cell(&id).unwrap(), "batched", "clear-batched", BTreeSet::new());
    let r = t.seal_upgrade(&u);
    // Anyone can hold the certificate. Only the owner asks.
    let mut asked = u.clone();
    t.bo.ask(&mut asked);
    assert_eq!(t.ledger.upgrade(&asked, &r, &Keccak::alone()), Err(Refusal::NotAsked));
    t.ledger.upgrade(&u, &r, &Keccak::alone()).unwrap();
    let c = t.ledger.cell(&id).unwrap();
    assert_eq!((c.generation(), words_of(c).len()), (1, 6));
    assert_eq!(c.reading(), reading);
    assert_eq!(c.identity().cell_id(), id);
    let now = c.digests();
    assert_ne!(was.verifier_code_digest, now.verifier_code_digest);
    assert_ne!(was.interpretation_digest, now.interpretation_digest);
    assert_ne!(was.state_root, now.state_root);

    // The cell goes on under its new verifier, with the same key and the same counterparties.
    let turns = t.ann_pays(700);
    go(&mut t.ledger, &mut t.by, &none, &turns);
    // And back.
    let u = t.ann.upgrade(t.ledger.cell(&id).unwrap(), "clear", "batched-clear", BTreeSet::new());
    t.upgrade(&u);
    assert_eq!(t.held(id), ws(&[2_300, 0, 0]));

    // A program with no certificate: the owner asks, the authority seals, the kernel refuses.
    let mut dead = t.ann.upgrade(t.ledger.cell(&id).unwrap(), "clear", "clear-batched", BTreeSet::new());
    let program = library::refutations().remove("dead").unwrap().0;
    dead.admission.0.shard = program.shard;
    dead.admission.0.subject = program.subject;
    dead.admission.0.proof = program.proof;
    t.ann.ask(&mut dead);
    let r = t.seal_upgrade(&dead);
    assert!(matches!(t.ledger.upgrade(&dead, &r, &Keccak::alone()), Err(Refusal::Certificate(CertificateError::Kernel(_)))));
    assert!(matches!(t.ledger.void_upgrade(&dead, &r, &Keccak::alone()), Ok(Refusal::Certificate(_))));
    assert_eq!(t.ledger.cell(&id).unwrap().generation(), 2);
}

/// A verifier that accepts whatever names this proof.
struct Says(u128);
impl ExternalVerifier for Says {
    fn verify(&self, _: &Word, proof: &Word) -> Option<bool> {
        Some(*proof == w(self.0))
    }
}

#[test]
fn an_assumption_is_labelled_permitted_and_remembered() {
    let mut t = town(8);
    t.fund();
    let assumed = label("attested");
    let id = t.ann_id;
    // Bo's identity does not permit verifier 2, whatever the labels say.
    let u = t.bo.upgrade(t.ledger.cell(&t.bo_id).unwrap(), "attested", "batched-attested", [assumed].into());
    let r = t.seal_upgrade(&u);
    assert_eq!(t.ledger.upgrade(&u, &r, &Keccak::alone()), Err(Refusal::TrustNotPermitted { cell: t.bo_id, label: assumed }));
    t.ledger.void_upgrade(&u, &r, &Keccak::alone()).unwrap();
    // Ann's does. The step must still say what it adds, and nothing it does not.
    let cell = t.ledger.cell(&id).unwrap();
    let silent = t.ann.upgrade(cell, "attested", "clear-attested", BTreeSet::new());
    let padded = t.ann.upgrade(cell, "attested", "clear-attested", [assumed, [9; 32]].into());
    let plain = t.ann.upgrade(cell, "attested", "clear-attested", [assumed].into());
    let r = t.seal_upgrade(&plain);
    assert_eq!(t.ledger.upgrade(&silent, &r, &Keccak::alone()), Err(Refusal::Unlabelled(assumed)));
    assert_eq!(t.ledger.upgrade(&padded, &r, &Keccak::alone()), Err(Refusal::LabelNotNeeded([9; 32])));
    t.ledger.upgrade(&plain, &r, &Keccak::alone()).unwrap();

    // Verifier 2 vouches for a step that makes money. The floor is looked at as well, and the refusal says
    // which assumption was false.
    let says = Says(77);
    let oracle = Keccak::alone().with(2, &says);
    let mut theft = step(t.ledger.cell(&id).unwrap(), [0; 3], [0; 3], vec![w(77)]);
    theft.post[0] = w(5_000);
    let broken = |port| Err(Refusal::FloorBroken { cell: id, port, resting_on: [assumed].into() });
    assert_eq!(t.ledger.judge(&[theft], &oracle), broken(0));
    // And for one that lets it out without the key.
    let mut out = t.pay(id, t.mint_id, [5, 0, 0]);
    out[0].proof = vec![vec![w(77)]];
    let label = assumed;
    assert_eq!(t.ledger.judge(&out, &oracle), Err(Refusal::TrustNotPermitted { cell: t.mint_id, label }));

    // Bo takes nothing from a cell whose history rests on verifier 2.
    let turns = t.ann_pays(5);
    let refused = Err(Refusal::TrustNotPermitted { cell: t.bo_id, label });
    assert_eq!(t.ledger.judge(&turns, &oracle), refused);
    assert_eq!(t.ledger.cell(&id).unwrap().spent(), &[label].into());
}

/// Ann's cell with its state under a commitment, and the state.
fn sealed_town() -> (Town, Opening) {
    let mut t = town(8);
    t.fund();
    let id = t.ann_id;
    let mut u = t.ann.upgrade(t.ledger.cell(&id).unwrap(), "sealed", "clear-sealed", BTreeSet::new());
    let state = Opening { blinding: w(0xB11D), words: words_of(t.ledger.cell(&id).unwrap()).to_vec() };
    *mapped(&mut u).1 = state.blinding;
    t.ann.ask(&mut u);
    t.upgrade(&u);
    let root = state_root(state.blinding, &state.words);
    let held = [ws(&[3_000, 0, 0, 0])].concat();
    assert_eq!(t.ledger.cell(&id).unwrap().state(), &State::Committed { root, held, pending: None });
    assert_eq!(t.ledger.cell(&id).unwrap().reading(), None);
    (t, state)
}

#[test]
fn a_cell_under_a_commitment_trades_with_open_ones() {
    let (mut t, state) = sealed_town();
    let none = Keccak::alone();
    let id = t.ann_id;
    let pay = |t: &Town, state: &Opening, money: u128, blinding: u128| {
        let (turn, next) = sealed_step(t.ledger.cell(&id).unwrap(), state, [0; 3], [money, 0, 0], w(blinding));
        let mut turns = [turn, t.step(t.bo_id, [money, 0, 0], [0; 3])];
        t.ann.sign_turn(&t.ledger, &mut turns, 0);
        (turns, next)
    };
    let (turns, next) = pay(&t, &state, 250, 0xB11E);
    t.ledger.judge(&turns, &none).unwrap();
    let refused = Err(Refusal::Rejected(id));
    // Another state under the root before, one with the same balances and Ann's key replaced.
    let mut other = state.clone();
    other.words[3] = t.bo.key();
    assert_eq!(t.ledger.judge(&pay(&t, &other, 250, 0xB11E).0, &none), refused);
    // A root after that is not of the state shown, signed or not.
    let mut bent = turns.clone();
    bent[0].post[0] = bent[0].post[0].add(Word::ONE);
    assert_eq!(t.ledger.judge(&bent, &none), refused);
    t.ann.sign_turn(&t.ledger, &mut bent, 0);
    assert_eq!(t.ledger.judge(&bent, &none), refused);
    // The signature binds the root after, so nobody else can choose the blinding.
    let (mut swapped, _) = pay(&t, &state, 250, 0xBAD);
    swapped[0].auth.clone_from(&turns[0].auth);
    assert_eq!(t.ledger.judge(&swapped, &none), refused);
    // More than is there.
    assert_eq!(t.ledger.judge(&pay(&t, &state, 3_001, 0xB11E).0, &none), refused);

    go(&mut t.ledger, &mut t.by, &none, &turns);
    assert_eq!(t.held(id), ws(&[2_750, 0, 0]));
    assert_eq!(t.held(t.bo_id), ws(&[250, 40, 60]));
    // Money goes to it with its key, since whoever saw the state could otherwise commit it under a word
    // that Ann does not know.
    let (turn, next) = sealed_step(t.ledger.cell(&id).unwrap(), &next, [50, 0, 0], [0; 3], w(3));
    let mut turns = [t.step(t.bo_id, [0; 3], [50, 0, 0]), turn];
    t.bo.sign_turn(&t.ledger, &mut turns, 0);
    assert_eq!(t.ledger.judge(&turns, &none), Err(Refusal::Rejected(id)));
    t.ann.sign_turn(&t.ledger, &mut turns, 1);
    go(&mut t.ledger, &mut t.by, &none, &turns);
    let (turns, last) = pay(&t, &next, 2_800, 4);
    go(&mut t.ledger, &mut t.by, &none, &turns);
    assert_eq!(n(last.words[0]), 0);
    assert_eq!(t.held(id), ws(&[0, 0, 0]));
}

#[test]
fn a_committed_state_moves_without_being_shown_or_is_shown_to_be_rewritten() {
    let (mut t, state) = sealed_town();
    let id = t.ann_id;
    let assumed = label("shielded");
    let cell = |t: &Town| t.ledger.cell(&id).unwrap().clone();
    // To another verifier of the same states: the root stays, and nobody opens it.
    let was = cell(&t).state().clone();
    let u = t.ann.upgrade(&cell(&t), "shielded", "sealed-shielded", [assumed].into());
    t.upgrade(&u);
    assert_eq!(cell(&t).state(), &was);

    // Verifier 3 vouches for whatever it is shown. The chain sees no state, and still no more leaves than
    // came in.
    let says = Says(33);
    let oracle = Keccak::alone().with(3, &says);
    let vouched = |money: u128, inn: [u128; 3]| {
        let (mut turn, _) = sealed_step(&cell(&t), &state, inn, [money, 0, 0], w(5));
        turn.proof = vec![vec![w(33)]];
        turn
    };
    let all = [vouched(3_000, [0; 3])];
    let money = cell(&t).identity().ports[0].symbol;
    assert_eq!(t.ledger.judge(&all, &oracle), Err(Refusal::Unbalanced(money)));
    t.ledger.judge(&[vouched(0, [0; 3])], &oracle).unwrap();

    // Back to an open state: the owner shows it.
    let u = t.ann.upgrade(&cell(&t), "sealed", "shielded-sealed", BTreeSet::new());
    t.upgrade(&u);
    let mut u = t.ann.upgrade(&cell(&t), "clear", "sealed-clear", BTreeSet::new());
    let r = t.seal_upgrade(&u);
    assert_eq!(t.ledger.upgrade(&u, &r, &Keccak::alone()), Err(Refusal::NotOpened));
    let mut other = state.clone();
    other.words[0] = w(9_999);
    *mapped(&mut u).0 = Some(other);
    t.ann.ask(&mut u);
    assert_eq!(t.ledger.upgrade(&u, &r, &Keccak::alone()), Err(Refusal::NotOpened));
    t.ledger.void_upgrade(&u, &r, &Keccak::alone()).unwrap_err();
    // The refused change was not the sealed one. The sealed one is void, and the next is right.
    *mapped(&mut u).0 = None;
    t.ann.ask(&mut u);
    t.ledger.void_upgrade(&u, &r, &Keccak::alone()).unwrap();
    let mut u = t.ann.upgrade(&cell(&t), "clear", "sealed-clear", BTreeSet::new());
    *mapped(&mut u).0 = Some(state.clone());
    t.ann.ask(&mut u);
    t.upgrade(&u);
    assert_eq!(cell(&t).state(), &State::Open(state.words));
    assert_eq!(cell(&t).spent(), &[assumed].into());
}

/// A cell whose verifier is wrong, among cells that allowed it: what it can take is what it was given.
#[test]
fn no_more_leaves_a_commitment_than_came_in() {
    let mut by = Witnesses::new(9, 4);
    let (mint, thief) = (Holder::new(1), Holder::new(2));
    let symbols = assets(&mint);
    let trust = [label("shielded")];
    let mut l = Ledger::new();
    let mint_id = open_mint(&mut l, &mint, wallet(&mint, symbols, by.authority(), &trust), [1_000, 0, 0]);
    let state = Opening { blinding: w(8), words: vec![w(0), w(0), w(0), thief.key()] };
    let id =
        l.open(wallet(&thief, symbols, by.authority(), &trust), &admission("shielded"), state.clone(), &[]).unwrap();
    let mut turns = {
        let (turn, _) = sealed_step(l.cell(&id).unwrap(), &state, [100, 0, 0], [0; 3], w(9));
        [step(l.cell(&mint_id).unwrap(), [0; 3], [100, 0, 0], vec![]), turn]
    };
    mint.sign_turn(&l, &mut turns, 0);
    thief.sign_turn(&l, &mut turns, 1);
    go(&mut l, &mut by, &Keccak::alone(), &turns);
    let says = Says(33);
    let oracle = Keccak::alone().with(3, &says);
    let take = |l: &Ledger, money: u128| {
        let (mut turn, _) = sealed_step(l.cell(&id).unwrap(), &state, [0; 3], [money, 0, 0], w(9));
        turn.proof = vec![vec![w(33)]];
        [turn, step(l.cell(&mint_id).unwrap(), [money, 0, 0], [0; 3], vec![])]
    };
    let broken = Refusal::FloorBroken { cell: id, port: 0, resting_on: trust.into() };
    assert_eq!(l.judge(&take(&l, 101), &oracle), Err(broken));
    l.judge(&take(&l, 100), &oracle).unwrap();
    assert!(l.supply_holds());
}

#[test]
fn everything_leaves_by_the_exit() {
    let mut t = town(6);
    t.fund();
    let none = Keccak::alone();
    // Ann and Bo each leave for the mint, whatever runs them: the holder's signature is enough.
    for id in [t.ann_id, t.bo_id] {
        let held = t.held(id);
        let mut turns = t.pay(id, t.mint_id, [n(held[0]), n(held[1]), n(held[2])]);
        assert_eq!(t.ledger.judge(&turns, &none), Err(Refusal::Rejected(id)));
        let holder = if id == t.ann_id { &t.ann } else { &t.bo };
        holder.sign_turn(&t.ledger, &mut turns, 0);
        go(&mut t.ledger, &mut t.by, &none, &turns);
        assert_eq!(t.held(id), ws(&[0, 0, 0]));
    }
    assert_eq!(t.held(t.mint_id), ws(&[10_000, 500, 500]));
}

#[test]
fn anyone_sweeps_a_hall_home_and_nowhere_else() {
    let mut t = town(4);
    let mut clearing = ClearingVerifier::new();
    t.fund();
    // A book nobody buys the second good of: the seller gives it up at price zero, and the hall holds it.
    let o = |b, s, p, q| UnimodularOrder::limit(b, s, p, q).unwrap();
    let b = Batch::clear(
        2,
        vec![
            o(BasketShape::SingleGood(0), OrderSide::Buy, 30, 5),
            o(BasketShape::CompleteSet, OrderSide::Sell, 0, 8),
        ],
    )
    .unwrap();
    clearing.insert(b.clone());
    let f = b.verify().unwrap();
    assert!(f.inn[2] > f.out[2]);
    let oracle = Keccak::alone().with(CLEARING_VERIFIER, &clearing);
    let turns = batch_turns(&t, &b, None);
    go(&mut t.ledger, &mut t.by, &oracle, &turns);
    let left = t.held(t.hall_id);
    assert!(!left[2].is_zero());
    let all = [n(left[0]), n(left[1]), n(left[2])];
    assert_eq!(t.ledger.judge(&t.pay(t.hall_id, t.ann_id, all), &oracle), Err(Refusal::NotHome(t.hall_id)));
    let home = t.pay(t.hall_id, t.mint_id, all);
    go(&mut t.ledger, &mut t.by, &oracle, &home);
    assert_eq!(t.held(t.hall_id), ws(&[0, 0, 0]));
}

#[test]
fn a_cell_opens_only_on_what_it_is_shown_and_holds_only_what_is_issued() {
    let t = town(2);
    let mut ledger = Ledger::new();
    let h = Holder::new(9);
    let symbols = assets(&h);
    let id = wallet(&h, symbols, t.by.authority(), &[]);
    let state = |m: u128| open_state(vec![w(m), w(0), w(0), h.key()]);
    let issue = [Issue { port: 0, nonce: [0; 32] }];
    let clear = &admission("clear");
    // Money that is somebody else's to issue, or that the opening does not claim to issue.
    let foreign = wallet(&h, assets(&t.mint), t.by.authority(), &[]);
    let theirs = foreign.ports[0].symbol;
    assert_eq!(ledger.open(foreign, clear, state(5), &issue), Err(Refusal::Unissued(theirs)));
    assert_eq!(ledger.open(id.clone(), clear, state(5), &[]), Err(Refusal::Unissued(symbols[0])));
    // An assumption the identity does not permit, another signature, a state without the invariant.
    let r = ledger.open(id.clone(), &admission("attested"), state(0), &[]);
    assert_eq!(r, Err(Refusal::TrustNotPermitted { cell: id.cell_id(), label: label("attested") }));
    let mut other = id.clone();
    other.genesis_env_root = [1; 32];
    assert_eq!(ledger.open(other, clear, state(0), &[]), Err(Refusal::ForeignSignature));
    let torn = open_state([ws(&[1, 1, 3, 0, 0]), vec![h.key()]].concat());
    assert_eq!(ledger.open(id.clone(), &admission("batched"), torn, &issue), Err(Refusal::BadState));
    let large = open_state(vec![Word::power(64), w(0), w(0), h.key()]);
    assert_eq!(ledger.open(id.clone(), clear, large, &issue), Err(Refusal::BadState));
    // A blinding word for a state that is open.
    let blind = Opening { blinding: w(1), ..state(5) };
    assert_eq!(ledger.open(id.clone(), clear, blind, &issue), Err(Refusal::BadState));
    // A free exit has a home, and a keyed one has none.
    let mut homeless = id.clone();
    homeless.fire_exit.rule = pqois_kernel::theory::ExitRule::Free;
    assert_eq!(ledger.open(homeless, clear, state(0), &[]), Err(Refusal::BadIdentity));

    let first = ledger.open(id.clone(), clear, state(5), &issue).unwrap();
    assert_eq!(ledger.open(id.clone(), clear, state(5), &issue), Err(Refusal::CellExists));
    let mut twin = id;
    twin.nonce = [1; 32];
    assert_eq!(ledger.open(twin.clone(), clear, state(5), &issue), Err(Refusal::Unissued(symbols[0])));
    // One symbol under two kinds: an action in the twin, money in the first.
    twin.ports[3].symbol = symbols[0];
    let twin = ledger.open(twin, clear, state(0), &[]).unwrap();
    let pay = step(ledger.cell(&first).unwrap(), [0; 3], [1, 0, 0], vec![]);
    let take = step(ledger.cell(&twin).unwrap(), [1, 0, 0], [0; 3], vec![]);
    assert_eq!(ledger.judge(&[pay, take], &Keccak::alone()), Err(Refusal::PortMismatch(symbols[0])));
}

// ----- across authorities -----

struct Apart {
    ledger: Ledger,
    here: Witnesses,
    there: Witnesses,
    judge: Witnesses,
    ann: Holder,
    bo: Holder,
    ann_id: CellId,
    bo_id: CellId,
    /// Bo's state, which is under a commitment.
    state: Opening,
}

/// Ann under one authority, Bo under another, and an arbiter both accept. Ann runs `clear`, Bo `sealed`.
fn apart() -> Apart {
    let (here, there, judge) = (Witnesses::new(11, 5), Witnesses::new(12, 5), Witnesses::new(13, 3));
    let (ann, bo) = (Holder::new(21), Holder::new(22));
    let symbols = assets(&ann);
    let arbiters: BTreeSet<Hash> = [judge.authority().digest()].into();
    let mut ledger = Ledger::new();
    let mut a = wallet(&ann, symbols, here.authority(), &[]);
    a.arbiters = arbiters.clone();
    let ann_id = open_mint(&mut ledger, &ann, a, [900, 0, 0]);
    let mut b = wallet(&bo, symbols, there.authority(), &[]);
    b.arbiters = arbiters;
    let state = Opening { blinding: w(1), words: vec![w(0), w(0), w(0), bo.key()] };
    let bo_id = ledger.open(b, &admission("sealed"), state.clone(), &[]).unwrap();
    Apart { ledger, here, there, judge, ann, bo, ann_id, bo_id, state }
}

struct Deal {
    turns: [Turn; 2],
    descriptor: Descriptor,
    seals: BTreeMap<CellId, SelfContainedReceipt>,
    confirmations: Receipts,
    outcomes: BTreeMap<[u8; 32], PanelVoteEvidence>,
}

impl Deal {
    fn evidence(&self) -> Arbitrated<'_> {
        Arbitrated {
            descriptor: &self.descriptor,
            seals: &self.seals,
            confirmations: &self.confirmations,
            outcomes: &self.outcomes,
        }
    }
}

/// Ann pays Bo 250 through the engines of `pqois-witness`, to the outcome asked for.
fn deal(x: &mut Apart, outcome: Outcome) -> Deal {
    let mut turns = [
        step(x.ledger.cell(&x.ann_id).unwrap(), [0; 3], [250, 0, 0], vec![]),
        sealed_step(x.ledger.cell(&x.bo_id).unwrap(), &x.state, [250, 0, 0], [0; 3], w(2)).0,
    ];
    x.ann.sign_turn(&x.ledger, &mut turns, 0);
    x.bo.sign_turn(&x.ledger, &mut turns, 1);
    let bundle = bundle_digest(&turns);
    let named = [x.here.authority(), x.there.authority(), x.judge.authority()];
    let leg = |t: &Turn, by: &Witnesses, h: &Holder| ParticipantLeg {
        instance: by.instance,
        object_id: t.cell,
        version: t.seq,
        max_lock_height: 50,
        owner_vk: h.vk(),
        commit_effect_digest: t.digest(bundle),
    };
    let mut descriptor = Descriptor {
        participants: vec![leg(&turns[0], &x.here, &x.ann), leg(&turns[1], &x.there, &x.bo)],
        arbiters: vec![x.judge.instance],
        r1_deadline_height: if outcome == Outcome::Commit { 5 } else { 0 },
        checkpoints: named.iter().map(|a| (a.checkpoint.instance_id(), a.checkpoint.clone())).collect(),
        threshold_rules: named.iter().map(|a| (a.checkpoint.instance_id(), a.rule)).collect(),
        owner_signatures: vec![],
    };
    let tx = sign_descriptor(&mut descriptor, &[&x.ann, &x.bo]);

    let mut seals = BTreeMap::new();
    let mut engines = Vec::new();
    let mut locks = Receipts::new();
    for (t, by) in turns.iter().zip([&mut x.here, &mut x.there]) {
        // The seal comes first: from here on this sequence number is this step or nothing.
        seals.insert(t.cell, by.seal(&[(t.cell, t.seq, sealed_arbitrated_digest(&t.digest(bundle), &tx))]));
        let mut e = ParticipantEngine::new(by.instance, false);
        e.blocks = by.seats[0].blocks.clone();
        e.state_dict = by.seats[0].state_dict.clone();
        e.current_height = e.blocks.len();
        e.register_object(t.cell, t.seq);
        e.lock(&descriptor).unwrap();
        locks.insert(by.instance, by.certify(&e.blocks, &e.state_dict));
        engines.push(e);
    }
    let mut confirmations = Receipts::new();
    for (e, by) in engines.iter_mut().zip([&mut x.here, &mut x.there]) {
        e.confirm(&descriptor, &locks).unwrap();
        confirmations.insert(by.instance, by.certify(&e.blocks, &e.state_dict));
    }
    let mut r1 = ArbiterEngine::new(x.judge.instance, false);
    match outcome {
        Outcome::Commit => r1.r1_commit(&descriptor, &confirmations).unwrap(),
        Outcome::Fail => r1.r1_fail(&descriptor).unwrap(),
    };
    let said = x.judge.certify(&r1.blocks, &r1.state_dict);
    let outcomes = [(x.judge.instance, PanelVoteEvidence::SignedAccept(said))].into();
    Deal { turns, descriptor, seals, confirmations, outcomes }
}

#[test]
fn authorities_that_share_nothing_carry_one_step() {
    let mut x = apart();
    let d = deal(&mut x, Outcome::Commit);
    let none = Keccak::alone();
    let refused = |x: &mut Apart, d: &Deal, want: Refusal| {
        let r = x.ledger.stitch_and_transport(&d.turns, &Seals::Arbitrated(d.evidence()), &none);
        assert_eq!(r, Err(want));
    };
    // One authority's receipt cannot speak for the other's cell.
    let r = d.seals[&x.ann_id].clone();
    let local = x.ledger.stitch_and_transport(&d.turns, &Seals::Local(&r), &none);
    assert!(matches!(local, Err(Refusal::Witness(_) | Refusal::SeparateAuthorities)));
    // Nor is a commit a failure.
    assert!(matches!(x.ledger.void_failed(&d.turns, d.evidence()), Err(Refusal::Witness(_))));
    // Without the arbiter, a confirmation, or a seal.
    let whole = d.outcomes.clone();
    let mut d = d;
    d.outcomes.clear();
    refused(&mut x, &d, Refusal::Witness(WitnessError::InsufficientQuorum { got: 0, need: 1 }));
    d.outcomes = whole;
    let confirmed = d.confirmations.remove(&x.there.instance).unwrap();
    refused(&mut x, &d, Refusal::Witness(WitnessError::MissingParticipantReceipts));
    d.confirmations.insert(x.there.instance, confirmed);
    let sealed = d.seals.remove(&x.bo_id).unwrap();
    refused(&mut x, &d, Refusal::DescriptorMismatch);
    d.seals.insert(x.bo_id, sealed);
    // A descriptor both owners signed that names other steps, or an authority of its own making.
    let original = d.descriptor.clone();
    d.descriptor.participants[0].commit_effect_digest = [1; 32];
    sign_descriptor(&mut d.descriptor, &[&x.ann, &x.bo]);
    refused(&mut x, &d, Refusal::DescriptorMismatch);
    d.descriptor = original.clone();
    let fake = Witnesses::new(99, 2);
    d.descriptor.arbiters = vec![fake.instance];
    d.descriptor.checkpoints.insert(fake.instance, fake.authority().checkpoint);
    d.descriptor.threshold_rules.insert(fake.instance, fake.authority().rule);
    sign_descriptor(&mut d.descriptor, &[&x.ann, &x.bo]);
    let ann = x.ann_id;
    refused(&mut x, &d, Refusal::ArbiterNotAccepted(ann));
    d.descriptor = original;

    let t = x.ledger.stitch_and_transport(&d.turns, &Seals::Arbitrated(d.evidence()), &none).unwrap();
    assert_eq!(t.assets.len(), 3);
    assert_eq!(x.ledger.cell(&x.ann_id).unwrap().held()[0], w(650));
    assert_eq!(x.ledger.cell(&x.bo_id).unwrap().held()[0], w(250));
    assert!(x.ledger.supply_holds());
}

#[test]
fn a_failed_step_across_authorities_changes_nothing_and_frees_both_cells() {
    let mut x = apart();
    let d = deal(&mut x, Outcome::Fail);
    let none = Keccak::alone();
    let r = x.ledger.stitch_and_transport(&d.turns, &Seals::Arbitrated(d.evidence()), &none);
    assert!(matches!(r, Err(Refusal::Witness(_))));
    x.ledger.void_failed(&d.turns, d.evidence()).unwrap();
    for (id, held) in [(x.ann_id, 900), (x.bo_id, 0)] {
        let c = x.ledger.cell(&id).unwrap();
        assert_eq!((c.seq(), c.held()[0]), (1, w(held)));
    }
    assert!(x.ledger.supply_holds());
    assert_eq!(x.ledger.void_failed(&d.turns, d.evidence()), Err(Refusal::WrongSequence(x.ann_id)));
}
