//! Offers of something cheaper that nobody signed.

mod common;

use common::{Holder, WALLET, Witnesses, admission, assets, open_mint, open_state, step, w, wallet};
use pqois_kernel::cell::{Offer, Offers, Refusal, Turn, bundle_digest, state_root};
use pqois_kernel::certificate::{Admission, Admitted, CertificateError, Optimization, library};
use pqois_kernel::kernels::KernelError;
use pqois_kernel::ledger::{Ledger, Seals, sealed_bundle_digest};
use pqois_kernel::program::{Keccak, ProgramError, Stm, Store, Tapes, Tm};
use pqois_kernel::theory::ExitRule;
use pqois_kernel::word::Word;
use pqois_witness::CellId;

fn admit(name: &str) -> Admitted {
    admission(name).check(&WALLET, ExitRule::Keyed).unwrap()
}
fn wordy_to_clear() -> Optimization {
    library::optimizations().remove("wordy-clear").unwrap()
}

struct Town {
    ledger: Ledger,
    by: Witnesses,
    mint: Holder,
    ann: Holder,
    mint_id: CellId,
    ann_id: CellId,
}

/// A mint, and Ann, whose wallet does everything twice and takes offers that save a third.
fn town(offers: Option<Offers>) -> Town {
    let by = Witnesses::new(9, 8);
    let (mint, ann) = (Holder::new(1), Holder::new(2));
    let mut ledger = Ledger::new();
    let mint_id = open_mint(&mut ledger, &mint, wallet(&mint, assets(&mint), by.authority(), &[]), [900, 0, 0]);
    let mut id = wallet(&ann, assets(&mint), by.authority(), &[]);
    id.offers = offers;
    let ann_id = ledger.open(id, &admission("wordy"), open_state(vec![w(0), w(0), w(0), ann.key()]), &[]).unwrap();
    Town { ledger, by, mint, ann, mint_id, ann_id }
}

impl Town {
    /// `from` pays `to`, and Ann's wallet says the digest if it still wants to hear it.
    fn pay(&mut self, from: CellId, to: CellId, by: &Holder) -> Result<[Turn; 2], Refusal> {
        let l = &self.ledger;
        let mut turns = [(from, [0; 3], [100, 0, 0]), (to, [100, 0, 0], [0; 3])]
            .map(|(id, inn, out)| step(l.cell(&id).unwrap(), inn, out, vec![]));
        by.sign_turn(l, &mut turns, 0);
        let bundle = bundle_digest(&turns);
        for t in &mut turns {
            t.proof = vec![vec![t.context(Store::Opened, bundle)[5]]];
        }
        let digests: Vec<_> = (0..2).map(|i| (turns[i].cell, turns[i].seq, sealed_bundle_digest(&turns, i))).collect();
        self.ledger.judge(&turns, &Keccak::alone())?;
        let seal = self.by.seal(&digests);
        self.ledger.stitch_and_transport(&turns, &Seals::Local(&seal), &Keccak::alone())?;
        Ok(turns)
    }

    fn offer(&self, admission: Admission, optimization: Optimization) -> Offer {
        let c = self.ledger.cell(&self.ann_id).unwrap();
        Offer { cell: self.ann_id, seq: c.seq(), generation: c.generation(), admission, optimization }
    }
    fn accept(&mut self, o: &Offer) -> Result<(), Refusal> {
        let seal = self.by.seal(&[(o.cell, o.seq, o.sealed_digest())]);
        self.ledger.accept(o, &seal)
    }
    /// Why an offer is refused, sealed or not. The witnesses here would seal it, on another ledger.
    fn refuse(&mut self, o: &Offer) -> Refusal {
        let seal = Witnesses::new(9, 8).seal(&[(o.cell, o.seq, o.sealed_digest())]);
        self.ledger.accept(o, &seal).unwrap_err()
    }
}

const A_THIRD: Option<Offers> = Some(Offers { least_gain: 33 });

#[test]
fn a_stranger_makes_a_cell_cheaper_and_its_holder_goes_on() {
    let mut t = town(A_THIRD);
    let (mint, ann) = (Holder::new(1), Holder::new(2));
    t.pay(t.mint_id, t.ann_id, &mint).unwrap();
    let before = t.ledger.cell(&t.ann_id).unwrap().clone();
    let o = t.offer(admission("clear"), wordy_to_clear());
    t.accept(&o).unwrap();
    let after = t.ledger.cell(&t.ann_id).unwrap();
    assert_eq!((after.reading(), after.held()), (before.reading(), before.held()));
    assert_eq!((after.generation(), after.seq()), (1, before.seq() + 1));
    assert!(after.running().program().load().steps * 3 < before.running().program().load().steps * 2);
    // Nothing is asked of Ann but what was asked before, and her key still takes everything out.
    t.pay(t.ann_id, t.mint_id, &ann).unwrap();
    assert!(t.ledger.supply_holds());
    // Once is enough: the next offer is about another generation, and there is nothing to save.
    assert_eq!(t.refuse(&o), Refusal::WrongSequence(t.ann_id));
    let same = t.offer(admission("clear"), wordy_to_clear());
    assert_eq!(t.refuse(&same), Refusal::NotCheaper);
}

#[test]
fn a_cell_that_takes_no_offers_gets_none() {
    let mut t = town(None);
    let o = t.offer(admission("clear"), wordy_to_clear());
    assert_eq!(t.refuse(&o), Refusal::NotAsked);
    let id = |offers| {
        let mut id = wallet(&t.ann, assets(&t.mint), t.by.authority(), &[]);
        id.offers = offers;
        id
    };
    assert_ne!(id(None).cell_id(), id(A_THIRD).cell_id());
    for least_gain in [0, 100] {
        let bad = id(Some(Offers { least_gain }));
        let state = open_state(vec![w(0), w(0), w(0), t.ann.key()]);
        assert_eq!(Ledger::new().open(bad, &admission("wordy"), state, &[]), Err(Refusal::BadIdentity));
    }
    // What saves less than the cell asks for.
    let mut t = town(Some(Offers { least_gain: 90 }));
    let o = t.offer(admission("clear"), wordy_to_clear());
    assert_eq!(t.refuse(&o), Refusal::NotCheaper);
}

/// The two ways to hold a cell to ransom: by a hash, which already fails to be admitted, and by a number whose
/// factors somebody knows, **which is admitted**, reads the same at every port and is cheaper.
#[test]
fn a_cell_is_not_held_to_ransom() {
    let mut t = town(A_THIRD);
    let refused = |r: &Refusal| matches!(r, Refusal::Certificate(CertificateError::Kernel(KernelError::Refused(_))));

    let ransom = Admission(library::refutations().remove("ransom").unwrap().0);
    let o = t.offer(ransom, wordy_to_clear());
    assert!(refused(&t.refuse(&o)));

    let (wordy, hostage) = (admit("wordy"), admit("hostage"));
    assert!(hostage.program().load().undercuts(&wordy.program().load(), 33));
    let o = t.offer(admission("hostage"), wordy_to_clear());
    let seal = t.by.seal(&[(o.cell, o.seq, o.sealed_digest())]);
    assert!(refused(&t.ledger.accept(&o, &seal).unwrap_err()));
    // A sealed offer that is no good costs a number and nothing else.
    assert!(refused(&t.ledger.void_offer(&o, &seal).unwrap()));
    assert_eq!(t.ledger.cell(&t.ann_id).unwrap().generation(), 0);
    let mint = Holder::new(1);
    t.pay(t.mint_id, t.ann_id, &mint).unwrap();
}

#[test]
fn hostile_offers_have_a_proof_that_no_certificate_exists() {
    let mut all = library::offer_refutations();
    let wordy = admit("wordy");
    let ransom = all.remove("wordy-ransom").unwrap();
    let program = ransom.check(&WALLET, wordy.program()).unwrap();
    program.validate(4).unwrap();
    assert!(program.load().undercuts(&wordy.program().load(), 33));
    // It is about what is offered for `wordy`.
    assert!(ransom.check(&WALLET, admit("clear").program()).is_err());

    // A fifth word, that `clear` would forget while it keeps every port.
    let erasure = all.remove("tagged-clear").unwrap();
    let mut tagged = admit("clear").program().clone();
    let word = |tape| Tm::Read(tape, Tm::Lit(w(4)).into());
    let kept = Tm::Op(
        pqois_kernel::program::Op::Eq,
        pqois_kernel::program::Size::Full,
        word(pqois_kernel::program::Tape::Post).into(),
        word(pqois_kernel::program::Tape::Pre).into(),
    );
    tagged.check = Stm::Seq(Stm::Check(kept).into(), tagged.check.into());
    tagged.width = 5;
    assert_eq!(&erasure.check(&WALLET, &tagged).unwrap(), admit("clear").program());
}

/// What the theorem says of messages, on real ones.
#[test]
fn transcripts_go_over_and_back() {
    let (wordy, clear) = (admit("wordy"), admit("clear"));
    let rewrite = wordy_to_clear().check(&wordy, &clear).unwrap().rewrite().clone();
    let mut t = town(A_THIRD);
    let mint = Holder::new(1);
    let pre = t.ledger.cell(&t.ann_id).unwrap().state().shown();
    let turns = t.pay(t.mint_id, t.ann_id, &mint).unwrap();
    let bundle = bundle_digest(&turns);
    let ann = &turns[1];
    assert_eq!(ann.pre_root, state_root(Word::ZERO, &pre));
    let (context, statement, oracle) = (ann.context(Store::Opened, bundle), ann.statement(bundle), Keccak::alone());
    let said = ann.proof.clone();
    let tapes = |messages| Tapes {
        pre: &pre,
        post: &ann.post,
        inn: &ann.inn,
        out: &ann.out,
        ctx: &context,
        auth: &ann.auth,
        messages,
        ..Tapes::default()
    };
    let over = rewrite.wit.write(clear.program(), &statement, tapes(&said), &oracle).unwrap();
    assert_eq!(over, vec![vec![]]);
    assert_eq!(clear.program().accepts(&statement, tapes(&over), &oracle), Ok(true));
    assert_eq!(wordy.program().accepts(&statement, tapes(&over), &oracle), Ok(false));
    let back = rewrite.wit_back.write(wordy.program(), &statement, tapes(&over), &oracle).unwrap();
    assert_eq!(back, said);
    assert_eq!(wordy.program().accepts(&statement, tapes(&back), &oracle), Ok(true));
    // A rewrite is bounded before anyone runs it.
    let with = |change: fn(&mut pqois_kernel::program::Rewrite)| {
        let mut r = rewrite.clone();
        change(&mut r);
        r.validate(wordy.program(), clear.program())
    };
    assert_eq!(with(|_| {}), Ok(()));
    assert_eq!(with(|r| r.wit.sizes.push(1)), Err(ProgramError::OutOfScope));
    assert_eq!(with(|r| r.wit.sizes[0] = 1 << 20), Err(ProgramError::TooLarge));
    assert_eq!(with(|r| r.wit_back.word = Stm::Loop(u32::MAX, 0, Stm::Skip.into())), Err(ProgramError::TooLong));
    let asks = |r: &mut pqois_kernel::program::Rewrite| {
        r.wit.word = Stm::Set(0, Tm::External(1, Tm::Reg(0).into(), Tm::Reg(0).into()));
    };
    assert_eq!(with(asks), Err(ProgramError::OutOfScope));
    assert_eq!(with(|r| drop(r.back.pop())), Err(ProgramError::OutOfScope));
}
