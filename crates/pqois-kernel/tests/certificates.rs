//! Certificates against the implementations they are and are not about.

mod common;

use common::{HALL, WALLET, admission, migration, w};
use pqois_kernel::certificate::{Admission, Admitted, CertificateError, Migration, Passage, Settlement, check_transport, library};
use pqois_kernel::export::GateError;
use pqois_kernel::kernels::KernelError;
use pqois_kernel::program::{Op, ProgramError, Size, Stm, Store, Tape, Tm};
use pqois_kernel::theory::ExitRule;
use pqois_kernel::word::Word;
use std::collections::BTreeMap;

fn admit(name: &str) -> Admitted {
    let (ports, exit) = if name == "hall" { (&HALL, ExitRule::Free) } else { (&WALLET, ExitRule::Keyed) };
    admission(name).check(ports, exit).unwrap()
}

/// Whether the kernel, and not the gate before it, said no.
fn by_kernel<T>(r: &Result<T, CertificateError>) -> bool {
    matches!(r, Err(CertificateError::Kernel(KernelError::Refused(..))))
}

/// The same, or that it looked for a reason to say yes until its budget was spent. Two layouts can be unfolded
/// for long before they differ.
fn never<T>(r: &Result<T, CertificateError>) -> bool {
    by_kernel(r) || matches!(r, Err(CertificateError::Kernel(KernelError::Exhausted)))
}

#[test]
fn every_library_certificate_checks_and_says_what_it_assumes() {
    let admitted: BTreeMap<_, _> = library::admissions().into_keys().map(|n| (n, admit(n))).collect();
    for (name, a) in &admitted {
        let assumes = usize::from(["attested", "shielded"].contains(name));
        assert_eq!(a.trust().len(), assumes, "{name}");
        let committed = ["sealed", "shielded", "laden", "packed", "flipped"].contains(name);
        assert_eq!(a.program().store, if committed { Store::Committed } else { Store::Opened }, "{name}");
    }
    assert_ne!(admitted["attested"].trust(), admitted["shielded"].trust());
    assert_eq!(admitted["batched"].program().rounds, 2);
    for (name, m) in library::migrations() {
        let (old, new) = name.split_once('-').unwrap();
        assert!(m.check(&admitted[old], &admitted[new]).unwrap().trust().is_empty(), "{name}");
    }
    for (name, o) in library::optimizations() {
        let (old, new) = name.split_once('-').unwrap();
        assert!(o.check(&admitted[old], &admitted[new]).unwrap().trust().is_empty(), "{name}");
    }
}

#[test]
fn a_certificate_is_about_one_identity_and_one_program() {
    // Another floor, another exit.
    assert!(by_kernel(&admission("clear").check(&HALL, ExitRule::Keyed)));
    assert!(by_kernel(&admission("clear").check(&WALLET, ExitRule::Free)));
    assert!(by_kernel(&admission("hall").check(&WALLET, ExitRule::Keyed)));
    // The proof for one program under the code of another: `hostage`'s, which has the factors of 221, with the
    // number exchanged.
    let hostage = admission("hostage");
    hostage.check(&WALLET, ExitRule::Keyed).unwrap();
    let mut prime = hostage.clone();
    prime.0.shard = hostage.0.shard.replace("\"natVal\":\"221\"", "\"natVal\":\"223\"");
    assert_ne!(prime, hostage);
    assert!(by_kernel(&prime.check(&WALLET, ExitRule::Keyed)));
    // A migration the other way round, and with the map of another.
    let (clear, batched) = (admit("clear"), admit("batched"));
    migration("clear-batched").check(&clear, &batched).unwrap();
    assert_eq!(migration("clear-batched").check(&batched, &clear).unwrap_err(), CertificateError::Map);
    assert_eq!(migration("batched-clear").check(&clear, &batched).unwrap_err(), CertificateError::Map);
    // To an implementation with as many words that are other ones: `sealed` for `batched` before the change.
    assert!(by_kernel(&migration("clear-sealed").check(&batched, &admit("sealed"))));
}

#[test]
fn broken_programs_have_a_proof_that_no_certificate_exists() {
    for (name, r) in library::refutations() {
        // The program is one the chain could run. Only the proof is missing.
        let program = r.check(&WALLET, ExitRule::Keyed).unwrap();
        program.validate(4).unwrap();
        // The refutation is no admission.
        assert!(by_kernel(&Admission(r.0.clone()).check(&WALLET, ExitRule::Keyed)), "{name}");
        // Nor is it a refutation for cells of another kind.
        assert!(r.check(&HALL, ExitRule::Free).is_err());
    }
    // An admission refutes nothing.
    let clear = pqois_kernel::certificate::Refutation(admission("clear").0);
    assert!(by_kernel(&clear.check(&WALLET, ExitRule::Keyed)));
}

#[test]
fn an_assumption_is_listed_exactly_when_it_is_used() {
    let check = |a: &Admission| a.check(&WALLET, ExitRule::Keyed);
    // Not listed: the theorem still asks for it, and the goal does not have it.
    let mut hidden = admission("attested");
    let name = hidden.0.trust.pop().unwrap();
    assert!(by_kernel(&check(&hidden)));
    // Listed twice, and listed by a theorem that does not take it.
    let mut twice = admission("attested");
    twice.0.trust.push(name.clone());
    assert_eq!(check(&twice), Err(CertificateError::IdleTrust(name.clone())));
    let mut idle = admission("attested");
    let clear = admission("clear").0;
    idle.0.proof = clear.proof.clone();
    // `attested` is proved from lemmas about `clear`, and not from its admission.
    assert_eq!(check(&idle), Err(GateError::Missing(clear.proof).into()));
    // Something that is no proposition about an oracle, and something that is not there.
    let mut wrong = admission("attested");
    wrong.0.trust = vec!["Pq.attested".into()];
    assert_eq!(check(&wrong), Err(CertificateError::NotTrust("Pq.attested".into())));
    wrong.0.trust = vec!["Pq.Verifier9Right".into()];
    assert_eq!(check(&wrong), Err(GateError::Missing("Pq.Verifier9Right".into()).into()));
    // The label is what the assumption says and not what it is called alone.
    let labels = |a: &Admission| check(a).unwrap().trust().clone();
    let mut renamed = admission("attested");
    renamed.0.shard = renamed.0.shard.replace("\"Verifier2Right\"", "\"Verifier9Right\"");
    renamed.0.trust = vec!["Pq.Verifier9Right".into()];
    assert_ne!(labels(&renamed), labels(&admission("attested")));
}

#[test]
fn a_program_is_bounded_before_it_is_run() {
    let program = admit("batched").program().clone();
    program.validate(4).unwrap();
    let lit = |n: u64| Tm::Lit(Word::from(n));
    let with = |s: Stm| {
        let mut p = program.clone();
        p.check = Stm::Seq(s.into(), p.check.into());
        p.validate(4)
    };
    let hash = Stm::Set(1, Tm::Hash(Tm::Reg(1).into(), Tm::Reg(0).into()));
    // 134 queries against a tree of 24 levels, over a tape of openings.
    let level = Tm::Op(Op::Add, Size::Full, Tm::Reg(0).into(), Tm::Reg(2).into());
    let up = Stm::Set(1, Tm::Hash(Tm::Reg(1).into(), Tm::Msg(lit(0).into(), level.into()).into()));
    with(Stm::Loop(134, 2, Stm::Loop(24, 0, up.into()).into())).unwrap();
    // Loops within loops: a count that no node waits for.
    let nested = Stm::Loop(1 << 16, 0, Stm::Loop(1 << 16, 2, hash.clone().into()).into());
    assert_eq!(with(nested), Err(ProgramError::TooLong));
    let mut deep = hash.clone();
    for _ in 0..40 {
        deep = Stm::Loop(u32::MAX, 0, deep.into());
    }
    assert_eq!(with(deep), Err(ProgramError::TooLong));
    let long = (0..14_000).fold(Stm::Skip, |s, _| Stm::Seq(hash.clone().into(), s.into()));
    // On a stack such as the kernel's threads have: a term this deep does not pass the gate.
    let r = std::thread::scope(|s| {
        let big = std::thread::Builder::new().stack_size(1 << 28);
        let r = big.spawn_scoped(s, || {
            let r = with(long);
            r.map_err(|e| (e, ()))
        });
        r.unwrap().join().unwrap()
    });
    assert_eq!(r, Err((ProgramError::TooLarge, ())));
    // A register that is not there, and views that read more than a state.
    assert_eq!(with(Stm::Set(64, lit(0))), Err(ProgramError::OutOfScope));
    for t in [Tm::Reg(0), Tm::Read(Tape::Post, lit(0).into()), Tm::External(1, lit(0).into(), lit(0).into())] {
        let mut p = program.clone();
        p.invariant = t;
        assert_eq!(p.validate(4), Err(ProgramError::OutOfScope));
    }
    let mut p = program.clone();
    p.view.pop();
    assert_eq!(p.validate(4), Err(ProgramError::ViewLength));
    // 2^128 bad challenges in 2^256 is the most a round may have.
    let mut p = program;
    p.bound = Word::power(128);
    assert_eq!(p.validate(4), Ok(()));
    p.bound = p.bound.add(w(1));
    assert_eq!(p.validate(4), Err(ProgramError::WeakRound));
}

/// The maps of two offers, one after the other, and checkers for a state that crosses by both.
#[test]
fn a_checker_is_for_these_maps_and_these_implementations() {
    let (laden, packed, flipped) = (admit("laden"), admit("packed"), admit("flipped"));
    let map = |name: &str, old, new| library::optimizations()[name].check(old, new).unwrap().rewrite().map.clone();
    let maps = [map("laden-packed", &laden, &packed), map("packed-flipped", &packed, &flipped)];
    let all = library::settlements();
    let (openly, asking) = (all["openly"].check(4, &maps).unwrap(), all["asking"].check(4, &maps).unwrap());
    assert!(openly.trust().is_empty());
    // What the private one assumes is what the private change assumes: one verifier, one label.
    let (sealed, passage) = (admit("sealed"), &library::passages()["sealed-flipped"]);
    let by = passage.check(&sealed, &flipped).unwrap();
    assert_eq!((by.trust().len(), by.trust()), (1, asking.trust()));
    assert_eq!(by.checker(), asking.checker());

    let [pack, flip] = maps;
    for (width, maps) in [
        (4, vec![pack.clone()]),
        (4, vec![flip.clone()]),
        (4, vec![flip.clone(), pack.clone()]),
        (4, vec![pack.clone(), flip.clone(), flip.clone()]),
        (4, vec![]),
        (5, vec![pack, flip]),
    ] {
        for by in ["openly", "asking"] {
            assert!(never(&all[by].check(width, &maps)), "{by}, {width}, {} maps", maps.len());
        }
    }
    // To a layout that the maps do not lead to, from an open state, and to one.
    let clear = admit("clear");
    for (old, new) in [(&sealed, &packed), (&clear, &flipped), (&sealed, &clear), (&flipped, &sealed)] {
        assert!(never(&passage.check(old, new)));
    }
    // A checker that believes everybody, under the proof for another and with a proof against it.
    let credulous = &library::passage_refutations()["sealed-flipped"];
    let accepts_all = credulous.check(sealed.program(), flipped.program()).unwrap();
    assert_eq!((&accepts_all.check, accepts_all.validate()), (&Stm::Skip, Ok(())));
    let mut lie = passage.clone();
    lie.0.shard.clone_from(&credulous.0.shard);
    lie.0.subject.clone_from(&credulous.0.subject);
    lie.0.proof.clone_from(&credulous.0.proof);
    lie.0.trust.clear();
    assert!(never(&lie.check(&sealed, &flipped)));
    // An assumption that is used and not said.
    let mut silent = passage.clone();
    silent.0.trust.clear();
    assert!(never(&silent.check(&sealed, &flipped)));
}

#[test]
fn transport_composes_only_asset_ports() {
    let (clear, batched, hall, sealed) = (admit("clear"), admit("batched"), admit("hall"), admit("sealed"));
    check_transport(&[(&clear, 0), (&batched, 0), (&hall, 0), (&sealed, 0)]).unwrap();
    // One cell at two of its ports, and a group of nobody.
    check_transport(&[(&clear, 1), (&clear, 2)]).unwrap();
    check_transport(&[]).unwrap();
    // The guard of a wallet holds no balance, and a port past the last holds nothing.
    for bad in [vec![(&clear, 0), (&batched, 3)], vec![(&hall, 3)], vec![(&clear, 4)]] {
        assert!(matches!(check_transport(&bad), Err(KernelError::Refused(..))));
    }
}

#[test]
fn certificates_travel() {
    for a in library::admissions().into_values() {
        let bytes = a.encode();
        assert_eq!(Admission::decode(&bytes).unwrap(), a);
        assert!(Migration::decode(&bytes).is_none());
        assert!(Admission::decode(&bytes[..bytes.len() - 1]).is_none());
        assert!(Admission::decode(&[&bytes[..], &[0]].concat()).is_none());
    }
    let (passage, settlement) = (&library::passages()["sealed-flipped"], &library::settlements()["asking"]);
    assert_eq!(Passage::decode(&passage.encode()).as_ref(), Some(passage));
    assert_eq!(Settlement::decode(&settlement.encode()).as_ref(), Some(settlement));
    assert!(Passage::decode(&settlement.encode()).is_none() && Settlement::decode(&passage.encode()).is_none());
}
