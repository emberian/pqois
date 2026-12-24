//! Committed states that change their layout and are shown to nobody who did not see them before.

mod common;

use common::{
    Holder, WALLET, Witnesses, admission, after, assets, mapped, open_mint, step, turn, w, wallet, ws,
};
use pqois_kernel::cell::{
    Change, Offer, Offers, Opening, Refusal, Settling, State, SymbolicCell, Turn, Upgrade, bundle_digest, state_root,
};
use pqois_kernel::certificate::{CertificateError, library};
use pqois_kernel::kernels::KernelError;
use pqois_kernel::ledger::{Ledger, Seals, sealed_bundle_digest};
use pqois_kernel::program::{Crossing, ExternalVerifier, Keccak, Oracle, Store, Tapes};
use pqois_kernel::theory::ExitRule;
use pqois_kernel::word::Word;
use pqois_witness::commit::SelfContainedReceipt;
use pqois_witness::{CellId, Hash};
use std::cell::RefCell;
use std::collections::BTreeSet;

/// Words of a state with these balances and this key, as `name` keeps them.
fn words(name: &str, held: [u128; 3], key: Word) -> Vec<Word> {
    let part = |i: usize| w(held[i]).shl(w(64 * i as u128));
    let balances = part(0).add(part(1)).add(part(2));
    match name {
        "sealed" | "laden" => [ws(&held), vec![key]].concat(),
        "packed" => vec![balances, key],
        "flipped" => vec![key, balances],
        _ => unreachable!("a committed implementation"),
    }
}

/// The message that shows the states before and after.
fn shown(name: &str, states: [&Opening; 2]) -> Vec<Word> {
    let unused = if ["sealed", "laden"].contains(&name) { vec![Word::ZERO] } else { vec![] };
    states.iter().fold(unused, |m, o| [&m[..], &[o.blinding], &o.words].concat())
}

/// What Ann remembers of her cell.
#[derive(Clone, Copy)]
struct Purse {
    held: [u128; 3],
    blinding: Word,
}
impl Purse {
    fn state(&self, name: &str, key: Word) -> Opening {
        Opening { blinding: self.blinding, words: words(name, self.held, key) }
    }
}

/// External verifier 4, of a proof system whose proofs say nothing: whoever knows a state gets a word for the
/// crossing it makes.
#[derive(Default)]
struct Prover(RefCell<BTreeSet<(Word, Word)>>);
impl Prover {
    fn prove(&self, cell: &SymbolicCell, from: &Opening, to: &Opening) -> Vec<Vec<Word>> {
        assert_eq!(state_root(from.blinding, &from.words), cell.state().root());
        assert_eq!(from.blinding, to.blinding);
        let x = Crossing {
            cell: Word::from_le_bytes(&cell.identity().cell_id()),
            seq: Word::from(cell.seq()),
            pre: cell.state().root(),
            post: state_root(to.blinding, &to.words),
        };
        let proof = w(0x9_0000 + self.0.borrow().len() as u128);
        self.0.borrow_mut().insert((x.digest(&Keccak::alone()), proof));
        vec![vec![proof]]
    }
}
impl ExternalVerifier for Prover {
    fn verify(&self, statement: &Word, proof: &Word) -> Option<bool> {
        Some(self.0.borrow().contains(&(*statement, *proof)))
    }
}

struct Town {
    ledger: Ledger,
    by: Witnesses,
    mint: Holder,
    ann: Holder,
    mint_id: CellId,
    id: CellId,
    purse: Purse,
}

fn verifier_4() -> Hash {
    let admitted = |n: &str| admission(n).check(&WALLET, ExitRule::Keyed).unwrap();
    let by = library::passages()["sealed-flipped"].check(&admitted("sealed"), &admitted("flipped")).unwrap();
    *by.trust().first().unwrap()
}

/// A mint, and Ann, whose cell runs `name` under a commitment and takes offers that save a third.
fn town(name: &str, trust: &[Hash]) -> Town {
    let by = Witnesses::new(9, 16);
    let (mint, ann) = (Holder::new(1), Holder::new(2));
    let mut ledger = Ledger::new();
    let mint_id = open_mint(&mut ledger, &mint, wallet(&mint, assets(&mint), by.authority(), trust), [900, 80, 7]);
    let mut id = wallet(&ann, assets(&mint), by.authority(), trust);
    id.offers = Some(Offers { least_gain: 33 });
    let purse = Purse { held: [0; 3], blinding: w(0xB11D) };
    let id = ledger.open(id, &admission(name), purse.state(name, ann.key()), &[]).unwrap();
    let mut t = Town { ledger, by, mint, ann, mint_id, id, purse };
    let (turns, next) = t.move_(name, [500, 80, 7], [0; 3], None);
    t.go(&turns, next, &Keccak::alone());
    t
}

impl Town {
    fn cell(&self) -> &SymbolicCell {
        self.ledger.cell(&self.id).unwrap()
    }

    /// Ann's step under `name`, with the mint at the other end, both signed. It settles if it says how.
    fn move_(&self, name: &str, inn: [u128; 3], out: [u128; 3], settling: Option<Settling>) -> ([Turn; 2], Purse) {
        let (now, key) = (self.purse.state(name, self.ann.key()), self.ann.key());
        let blinding = self.purse.blinding.add(Word::ONE);
        let next = Purse { held: after(&ws(&self.purse.held), inn, out), blinding };
        let then = next.state(name, key);
        let mut mine = turn(self.cell(), vec![state_root(blinding, &then.words)], inn, out, shown(name, [&now, &then]));
        mine.pre_root = state_root(now.blinding, &now.words);
        mine.settling = settling;
        let mut turns = [mine, step(self.ledger.cell(&self.mint_id).unwrap(), out, inn, vec![])];
        self.sign(&mut turns);
        (turns, next)
    }
    fn sign(&self, turns: &mut [Turn; 2]) {
        self.ann.sign_turn(&self.ledger, turns, 0);
        self.mint.sign_turn(&self.ledger, turns, 1);
    }

    fn seal(&mut self, turns: &[Turn]) -> SelfContainedReceipt {
        let d: Vec<_> = (0..turns.len()).map(|i| (turns[i].cell, turns[i].seq, sealed_bundle_digest(turns, i))).collect();
        self.by.seal(&d)
    }
    fn go(&mut self, turns: &[Turn], next: Purse, oracle: &dyn Oracle) {
        let seal = self.seal(turns);
        self.ledger.stitch_and_transport(turns, &Seals::Local(&seal), oracle).unwrap();
        self.purse = next;
        assert_eq!(self.cell().held()[..3], ws(&next.held));
        assert!(self.ledger.supply_holds());
    }

    fn offer(&self, to: &str, how: &str) -> Offer {
        let (seq, generation) = (self.cell().seq(), self.cell().generation());
        let optimization = library::optimizations().remove(how).unwrap();
        Offer { cell: self.id, seq, generation, admission: admission(to), optimization }
    }
    /// A stranger's offer, sealed.
    fn accept(&mut self, to: &str, how: &str) -> Result<(), Refusal> {
        let o = self.offer(to, how);
        let seal = self.by.seal(&[(o.cell, o.seq, o.sealed_digest())]);
        self.ledger.accept(&o, &seal)
    }
    fn upgrade(&mut self, u: &Upgrade, oracle: &dyn Oracle) -> Result<(), Refusal> {
        let seal = self.by.seal(&[(u.cell, u.seq, u.sealed_digest())]);
        self.ledger.upgrade(u, &seal, oracle)
    }

    /// Ann shows her state to the checker, which wants its word and its words.
    fn openly(&self) -> Settling {
        let now = self.purse.state("laden", self.ann.key());
        Settling {
            settlement: library::settlements().remove("openly").unwrap(),
            proof: vec![[&[now.blinding], &now.words[..]].concat()],
        }
    }
    fn asking(&self, by: &Prover) -> Settling {
        let [from, to] = ["laden", "flipped"].map(|n| self.purse.state(n, self.ann.key()));
        Settling {
            settlement: library::settlements().remove("asking").unwrap(),
            proof: by.prove(self.cell(), &from, &to),
        }
    }
    /// The private change of `sealed` to `flipped`, signed.
    fn private(&self, by: &Prover, labels: BTreeSet<Hash>) -> Upgrade {
        let [from, to] = ["sealed", "flipped"].map(|n| self.purse.state(n, self.ann.key()));
        let mut u = Upgrade {
            cell: self.id,
            seq: self.cell().seq(),
            generation: self.cell().generation(),
            admission: admission("flipped"),
            change: Change::Proved {
                passage: library::passages().remove("sealed-flipped").unwrap(),
                root: state_root(to.blinding, &to.words),
                proof: by.prove(self.cell(), &from, &to),
            },
            labels,
            signature: vec![],
        };
        self.ann.ask(&mut u);
        u
    }
}

/// The program that a cell runs, by name.
fn runs(cell: &SymbolicCell, name: &str) -> bool {
    *cell.running() == admission(name).check(&WALLET, ExitRule::Keyed).unwrap()
}

#[test]
fn strangers_improve_a_committed_cell_and_its_holder_crosses_when_she_likes() {
    let mut t = town("laden", &[]);
    let none = Keccak::alone();
    let before = t.cell().clone();
    t.accept("packed", "laden-packed").unwrap();
    // Nobody opened anything: the root and what runs are as they were, and an offer waits.
    assert_eq!((t.cell().state().root(), t.cell().held()), (before.state().root(), before.held()));
    assert_eq!((t.cell().generation(), t.cell().seq()), (0, before.seq() + 1));
    assert_eq!(t.cell().pending().unwrap().maps.len(), 1);
    // Ann may not have noticed. She goes on, and it still waits.
    let (turns, next) = t.move_("laden", [0; 3], [100, 0, 0], None);
    t.go(&turns, next, &none);
    assert!(runs(t.cell(), "laden") && t.cell().pending().is_some());

    // The next offer improves on the one that waits, and not on what runs.
    assert_eq!(t.accept("packed", "laden-packed"), Err(Refusal::NotCheaper));
    // That number is sealed to the refused offer, which is passed over.
    let o = t.offer("packed", "laden-packed");
    let seal = Witnesses::new(9, 16).seal(&[(o.cell, o.seq, o.sealed_digest())]);
    assert_eq!(t.ledger.void_offer(&o, &seal), Ok(Refusal::NotCheaper));
    t.accept("flipped", "packed-flipped").unwrap();
    let pending = t.cell().pending().unwrap();
    assert_eq!(pending.maps.len(), 2);
    assert_eq!(pending.next, admission("flipped").check(&WALLET, ExitRule::Keyed).unwrap());
    let (turns, next) = t.move_("laden", [1, 0, 0], [0; 3], None);
    t.go(&turns, next, &none);

    // Over both at once, in a step that also pays.
    let steps = t.cell().running().program().load().steps;
    let (turns, next) = t.move_("flipped", [0; 3], [1, 30, 0], Some(t.openly()));
    t.go(&turns, next, &none);
    assert!(runs(t.cell(), "flipped") && t.cell().pending().is_none());
    assert_eq!(t.cell().generation(), 1);
    assert!(t.cell().running().program().load().steps * 2 < steps);
    // And everything leaves under it.
    let (turns, next) = t.move_("flipped", [0; 3], t.purse.held, None);
    t.go(&turns, next, &none);
    assert_eq!(t.cell().held(), ws(&[0; 4]));
}

#[test]
fn a_step_settles_what_is_pending_and_nothing_else() {
    let label = verifier_4();
    let mut t = town("laden", &[label]);
    let none = Keccak::alone();
    let kernel = |r: &Result<_, Refusal>| {
        matches!(r, Err(Refusal::Certificate(CertificateError::Kernel(KernelError::Refused(_) | KernelError::Exhausted))))
    };
    let pay = |t: &Town, name: &str, how: Option<Settling>| t.move_(name, [0; 3], [1, 0, 0], how).0;
    let id = t.id;
    // Nothing waits. One map waits, and the checker is for two.
    assert_eq!(t.ledger.judge(&pay(&t, "flipped", Some(t.openly())), &none), Err(Refusal::NothingPending(id)));
    t.accept("packed", "laden-packed").unwrap();
    assert!(kernel(&t.ledger.judge(&pay(&t, "packed", Some(t.openly())), &none)));
    t.accept("flipped", "packed-flipped").unwrap();

    let good = pay(&t, "flipped", Some(t.openly()));
    t.ledger.judge(&good, &none).unwrap();
    // The new layout without a word on how it came to be, and the new messages under the old root.
    let mut silent = good.clone();
    silent[0].settling = None;
    assert_eq!(t.ledger.judge(&silent, &none), Err(Refusal::StaleState(id)));
    silent[0].pre_root = t.cell().state().root();
    assert_eq!(t.ledger.judge(&silent, &none), Err(Refusal::Rejected(id)));
    // To the right state under another word, to a richer one, and from one that is not Ann's.
    let crossed = |change: fn(&mut Purse)| {
        let mut other = Purse { ..t.purse };
        change(&mut other);
        let there = other.state("flipped", t.ann.key());
        let mut turns = good.clone();
        turns[0].pre_root = state_root(there.blinding, &there.words);
        turns
    };
    let not = || Err(Refusal::NotCrossed(id));
    assert_eq!(t.ledger.judge(&crossed(|p| p.blinding = w(5)), &none), not());
    assert_eq!(t.ledger.judge(&crossed(|p| p.held[0] += 1), &none), not());
    let mut bent = good.clone();
    bent[0].settling.as_mut().unwrap().proof[0][1] = w(1_000);
    assert_eq!(t.ledger.judge(&bent, &none), not());
    // More messages than the checker has rounds for.
    bent[0].settling.as_mut().unwrap().proof.push(vec![]);
    assert_eq!(t.ledger.judge(&bent, &none), Err(Refusal::BadShape(id)));
    // Which checker it is, is signed.
    let mut swapped = good.clone();
    swapped[0].settling.as_mut().unwrap().settlement.0.proof.push('x');
    assert_ne!(bundle_digest(&swapped), bundle_digest(&good));
    // The proof is sealed with the step.
    let mut other = good.clone();
    other[0].settling.as_mut().unwrap().proof[0].push(w(0));
    let bundle = bundle_digest(&good);
    assert_eq!(bundle_digest(&other), bundle);
    assert_ne!(other[0].digest(bundle), good[0].digest(bundle));

    // A step asks nobody, so it adds no assumption, also not one that the cell permits.
    let prover = Prover::default();
    let oracle = Keccak::alone().with(4, &prover);
    let private = pay(&t, "flipped", Some(t.asking(&prover)));
    assert_eq!(t.ledger.judge(&private, &oracle), Err(Refusal::TrustNotPermitted { cell: id, label }));

    // A bad crossing that was sealed costs a number, and the offers still wait.
    let bad = crossed(|p| p.held[0] += 1);
    let seal = t.seal(&bad);
    assert_eq!(t.ledger.void_refused(&bad, &Seals::Local(&seal), &none), Ok(Refusal::NotCrossed(id)));
    assert!(runs(t.cell(), "laden") && t.cell().pending().unwrap().maps.len() == 2);
    // A crossing is about one number.
    assert_eq!(t.ledger.judge(&good, &none), Err(Refusal::WrongSequence(id)));
    let (turns, next) = t.move_("flipped", [0; 3], [1, 0, 0], Some(t.openly()));
    t.go(&turns, next, &none);
}

#[test]
fn a_private_state_changes_its_layout_and_nobody_sees_it() {
    let label = verifier_4();
    let mut t = town("sealed", &[label]);
    let prover = Prover::default();
    let oracle = Keccak::alone().with(4, &prover);
    let was = t.cell().clone();
    let seal = |u: &Upgrade| Witnesses::new(9, 16).seal(&[(u.cell, u.seq, u.sealed_digest())]);
    let try_ = |t: &mut Town, u: &Upgrade, o: &dyn Oracle| t.ledger.upgrade(u, &seal(u), o);

    // What it rests on is said, and its owner signs for the root.
    let silent = t.private(&prover, BTreeSet::new());
    assert_eq!(try_(&mut t, &silent, &oracle), Err(Refusal::Unlabelled(label)));
    let good = t.private(&prover, [label].into());
    let bend = |t: &Town, sign: bool| {
        let mut u = good.clone();
        let Change::Proved { root, .. } = &mut u.change else { unreachable!() };
        *root = root.add(Word::ONE);
        if sign {
            t.ann.ask(&mut u);
        }
        u
    };
    let (unsigned, signed) = (bend(&t, false), bend(&t, true));
    assert_eq!(try_(&mut t, &unsigned, &oracle), Err(Refusal::NotAsked));
    assert_eq!(try_(&mut t, &signed, &oracle), Err(Refusal::NotCrossed(t.id)));
    let receipt = seal(&good);
    // A node without the verifier says nothing about it, and so does not pass over it.
    let missing = Refusal::EvidenceMissing(t.id);
    assert_eq!(t.ledger.upgrade(&good, &receipt, &Keccak::alone()), Err(missing.clone()));
    assert_eq!(t.ledger.void_upgrade(&good, &receipt, &Keccak::alone()), Err(missing));

    // All that is said of the state: a root and a word that is a proof.
    let Change::Proved { root, proof, .. } = &good.change else { unreachable!() };
    let after = t.purse.state("flipped", t.ann.key());
    assert_eq!((*root, proof.concat().len()), (state_root(after.blinding, &after.words), 1));
    t.upgrade(&good, &oracle).unwrap();
    let held = was.held();
    assert_eq!(t.cell().state(), &State::Committed { root: *root, held, pending: None });
    assert!(runs(t.cell(), "flipped"));
    assert_eq!((t.cell().generation(), t.cell().spent()), (1, &[label].into()));

    // The cell goes on under it.
    let (turns, next) = t.move_("flipped", [0; 3], [100, 0, 3], None);
    t.go(&turns, next, &oracle);

    // Now that the history rests on verifier 4, what strangers offer is settled in private too. For that the
    // state has to be back at what they improve on, which here is done for all to see.
    let mut back = t.ann.upgrade(t.cell(), "laden", "flipped-laden", BTreeSet::new());
    *mapped(&mut back).0 = Some(t.purse.state("flipped", t.ann.key()));
    *mapped(&mut back).1 = w(77);
    t.ann.ask(&mut back);
    t.upgrade(&back, &oracle).unwrap();
    t.purse.blinding = w(77);
    assert_eq!(t.cell().state().root(), state_root(w(77), &words("laden", t.purse.held, t.ann.key())));
    t.accept("packed", "laden-packed").unwrap();
    t.accept("flipped", "packed-flipped").unwrap();
    let settling = t.asking(&prover);
    assert_eq!(settling.proof.concat().len(), 1);
    let (turns, next) = t.move_("flipped", [0; 3], [1, 1, 1], Some(settling));
    assert_eq!(t.ledger.judge(&turns, &Keccak::alone()), Err(Refusal::EvidenceMissing(t.id)));
    t.go(&turns, next, &oracle);
    assert!(runs(t.cell(), "flipped") && t.cell().pending().is_none());
    assert_eq!(t.cell().spent(), &[label].into());
}

#[test]
fn the_owner_changes_what_runs_and_what_was_pending_is_dropped() {
    let mut t = town("laden", &[]);
    t.accept("packed", "laden-packed").unwrap();
    let root = t.cell().state().root();
    let u = t.ann.upgrade(t.cell(), "sealed", "laden-sealed", BTreeSet::new());
    t.upgrade(&u, &Keccak::alone()).unwrap();
    assert!(runs(t.cell(), "sealed") && t.cell().pending().is_none());
    assert_eq!(t.cell().state().root(), root);
    let (turns, next) = t.move_("sealed", [0; 3], [5, 0, 0], None);
    t.go(&turns, next, &Keccak::alone());
}

/// What `ParetoOptimizes` says of messages, on a real step and the one that is like it, and what a holder
/// needs for it: her key, once more, since the roots are other ones.
#[test]
fn transcripts_of_committed_states_go_over_and_back() {
    let t = town("laden", &[]);
    let admitted = |n: &str| admission(n).check(&WALLET, ExitRule::Keyed).unwrap();
    let (laden, packed) = (admitted("laden"), admitted("packed"));
    let rewrite = library::optimizations()["laden-packed"].check(&laden, &packed).unwrap().rewrite().clone();
    let [old, new] = ["laden", "packed"].map(|n| t.move_(n, [0; 3], [200, 5, 7], None).0);
    let oracle = Keccak::alone();
    let write = |by: &pqois_kernel::program::Translator, from: &[Turn; 2], to: &pqois_kernel::program::Implementation| {
        let (turn, bundle) = (&from[0], bundle_digest(from));
        let context = turn.context(Store::Committed, bundle);
        let tapes = Tapes {
            pre: &[turn.pre_root],
            post: &turn.post,
            inn: &turn.inn,
            out: &turn.out,
            ctx: &context,
            auth: &turn.auth,
            messages: &turn.proof,
            ..Tapes::default()
        };
        by.write(to, &turn.statement(bundle), tapes, &oracle).unwrap()
    };
    assert_eq!(write(&rewrite.wit, &old, packed.program()), new[0].proof);
    assert_eq!(write(&rewrite.wit_back, &new, laden.program()), old[0].proof);
    t.ledger.judge(&old, &oracle).unwrap();
}
