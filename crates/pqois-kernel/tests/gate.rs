//! What a certificate may not put before the kernels, and that either kernel alone sees a false proof.

mod common;

use common::{WALLET, admission};
use pqois_kernel::certificate::{Admission, CertificateError};
use pqois_kernel::export::{Export, GateError, MAX_DEPTH};
use pqois_kernel::kernels::{Kernel, KernelError, check_with};
use pqois_kernel::theory::ExitRule;
use std::sync::LazyLock;

const GENESIS: &str = include_str!("../artifacts/genesis.ndjson");

fn genesis() -> Export {
    static READ: LazyLock<Export> = LazyLock::new(|| Export::genesis(GENESIS).unwrap());
    READ.clone()
}

/// The signature continued by these lines. In them, `N0`, `L0` and `E0` stand for the first free places.
fn continued(lines: &str) -> Result<Export, GateError> {
    let mut e = genesis();
    let next = |key: &str| {
        let last = GENESIS.lines().rev().find_map(|l| {
            let at = l.find(&format!("\"{key}\":"))? + key.len() + 3;
            l[at..].split([',', '}']).next()?.parse::<u32>().ok()
        });
        last.unwrap() + 1
    };
    let mut text = lines.to_owned();
    for (letter, key) in [("N", "in"), ("L", "il"), ("E", "ie")] {
        for i in 0..10 {
            text = text.replace(&format!("{letter}{i}"), &(next(key) + i).to_string());
        }
    }
    e.extend(&text)?;
    Ok(e)
}

/// The place of a constant's name.
fn name(dotted: &str) -> u32 {
    genesis().find(dotted).unwrap()
}

/// A theorem `foo` of type `False` with this proof, which is at place `E1`. The type is at `E0`, as
/// `let _ := Prop; False`, since an expression has one place and `False` may have it already.
fn proves_false(proof: &str) -> String {
    let falsity = place(&format!("{{\"const\":{{\"name\":{},\"us\":[]}},", name("False")));
    let (prop, ty) = (sort0(), place("{\"ie\":0,"));
    format!(
        "{{\"in\":N0,\"str\":{{\"pre\":0,\"str\":\"foo\"}}}}\n\
         {{\"ie\":E0,\"letE\":{{\"body\":{falsity},\"name\":0,\"nondep\":false,\"type\":{ty},\"value\":{prop}}}}}\n\
         {proof}\
         {{\"thm\":{{\"all\":[N0],\"levelParams\":[],\"name\":N0,\"type\":E0,\"value\":E1}}}}\n"
    )
}

/// The place of the expression whose line starts so.
fn place(start: &str) -> u32 {
    let line = GENESIS.lines().find(|l| l.starts_with(start)).unwrap();
    let at = line.find("\"ie\":").unwrap() + 5;
    line[at..].split([',', '}']).next().unwrap().parse().unwrap()
}
fn sort0() -> u32 {
    let line = GENESIS.lines().find(|l| l.ends_with(",\"sort\":0}")).unwrap();
    line["{\"ie\":".len()..].split(',').next().unwrap().parse().unwrap()
}

#[test]
fn either_kernel_alone_refuses_a_false_proof() {
    // `True.intro : False`.
    let intro = place(&format!("{{\"const\":{{\"name\":{},\"us\":[]}},", name("True.intro")));
    let proof = format!(
        "{{\"ie\":E1,\"letE\":{{\"body\":{intro},\"name\":0,\"nondep\":false,\"type\":{},\"value\":{}}}}}\n",
        place("{\"ie\":0,"),
        sort0()
    );
    let e = continued(&proves_false(&proof)).unwrap();
    for k in [Kernel::ConRon, Kernel::Nanoda] {
        assert!(matches!(check_with(k, e.text()), Err(KernelError::Refused(by, _)) if by == k), "{k:?}");
        check_with(k, GENESIS).unwrap();
    }
}

#[test]
fn a_certificate_declares_no_axiom() {
    let ty = sort0();
    for bad in ["sorryAx", "foo", "propext2"] {
        let lines = format!(
            "{{\"in\":N0,\"str\":{{\"pre\":0,\"str\":\"{bad}\"}}}}\n\
             {{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":N0,\"type\":{ty}}}}}\n"
        );
        assert_eq!(continued(&lines).err(), Some(GateError::NotAllowed(bad.into())));
    }
    let def = |dotted: &str, safety: &str| {
        let (pre, last) = dotted.rsplit_once('.').map_or((0, dotted), |(p, l)| (name(p), l));
        format!(
            "{{\"in\":N0,\"str\":{{\"pre\":{pre},\"str\":\"{last}\"}}}}\n\
             {{\"def\":{{\"all\":[N0],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":N0,\"safety\":\"{safety}\",\
             \"type\":{ty},\"value\":{ty}}}}}\n"
        )
    };
    continued(&def("foo", "safe")).unwrap();
    for s in ["unsafe", "partial"] {
        assert_eq!(continued(&def("foo", s)).err(), Some(GateError::NotAllowed("foo".into())));
    }
    let opaque = format!(
        "{{\"in\":N0,\"str\":{{\"pre\":0,\"str\":\"foo\"}}}}\n\
         {{\"opaque\":{{\"all\":[N0],\"isUnsafe\":false,\"levelParams\":[],\"name\":N0,\"type\":{ty},\"value\":{ty}}}}}\n"
    );
    assert_eq!(continued(&opaque).err(), Some(GateError::NotAllowed("foo".into())));
    // Names that a kernel gives a meaning to by itself.
    for n in ["sorryAx", "Lean.reduceNat", "Lean.ofReduceBool"] {
        assert_eq!(continued(&def(n, "safe")).err(), Some(GateError::Reserved(n.into())));
    }
    // Twice.
    let twice = def("foo", "safe");
    let again = twice.lines().last().unwrap();
    assert_eq!(continued(&format!("{twice}{again}\n")).err(), Some(GateError::Redeclared("foo".into())));
    let redefined = format!(
        "{{\"def\":{{\"all\":[{0}],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":{0},\"safety\":\"safe\",\
         \"type\":{ty},\"value\":{ty}}}}}\n",
        name("Pq.Admits")
    );
    assert_eq!(continued(&redefined).err(), Some(GateError::Redeclared("Pq.Admits".into())));
}

#[test]
fn a_declaration_mentions_only_what_came_before_it() {
    // `theorem foo : False := foo`.
    let circular = proves_false("{\"const\":{\"name\":N0,\"us\":[]},\"ie\":E1}\n");
    assert_eq!(continued(&circular).err(), Some(GateError::Ungrounded("foo".into())));
    let unknown = "{\"in\":N1,\"str\":{\"pre\":0,\"str\":\"bar\"}}\n{\"const\":{\"name\":N1,\"us\":[]},\"ie\":E1}\n";
    assert_eq!(continued(&proves_false(unknown)).err(), Some(GateError::Ungrounded("bar".into())));
}

/// One of the kernels ends the process on some of these.
#[test]
fn a_line_has_one_text() {
    let good = "{\"in\":N0,\"str\":{\"pre\":0,\"str\":\"foo\"}}\n";
    continued(good).unwrap();
    let sort = sort0();
    for bad in [
        // Spaces, another order, a field more, an entry under another place, an entry there already.
        "{\"in\":N0, \"str\":{\"pre\":0,\"str\":\"foo\"}}\n".to_owned(),
        "{\"str\":{\"pre\":0,\"str\":\"foo\"},\"in\":N0}\n".into(),
        "{\"in\":N0,\"str\":{\"pre\":0,\"str\":\"foo\",\"x\":1}}\n".into(),
        "{\"in\":N0,\"str\":{\"pre\":0,\"str\":\"foo\"},\"num\":{\"i\":0,\"pre\":0}}\n".into(),
        "{\"in\":N1,\"str\":{\"pre\":0,\"str\":\"foo\"}}\n".into(),
        "{\"in\":N0,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n".into(),
        format!("{good}{}", good.replace("N0", "N1")),
        // A character by its number, a name that reads as another, the end of the file within a line.
        "{\"in\":N0,\"str\":{\"pre\":0,\"str\":\"\\u0066oo\"}}\n".into(),
        "{\"in\":N0,\"str\":{\"pre\":0,\"str\":\"Pq.Admits\"}}\n".into(),
        "{\"in\":N0,\"str\":{\"pre\":0,\"str\":\"7\"}}\n".into(),
        good.trim_end().into(),
        "\n".into(),
        // Places that are not there.
        "{\"in\":N0,\"str\":{\"pre\":N0,\"str\":\"foo\"}}\n".into(),
        "{\"app\":{\"arg\":E0,\"fn\":0},\"ie\":E0}\n".into(),
        "{\"il\":L0,\"succ\":L0}\n".into(),
        "{\"ie\":E0,\"sort\":L0}\n".into(),
        // Numerals in another form, a string, an annotation, another header.
        "{\"ie\":E0,\"natVal\":\"007\"}\n".into(),
        "{\"ie\":E0,\"natVal\":\"\"}\n".into(),
        "{\"ie\":E0,\"natVal\":\"-7\"}\n".into(),
        "{\"ie\":E0,\"strVal\":\"foo\"}\n".into(),
        "{\"ie\":E0,\"mdata\":{\"data\":{},\"expr\":0}}\n".into(),
        format!("{}\n", GENESIS.lines().next().unwrap()),
        format!("{{\"ie\":E0,\"letE\":{{\"body\":{sort},\"name\":0,\"nondep\":true,\"type\":{sort},\"value\":{sort}}}}}\n"),
    ] {
        assert!(matches!(continued(&bad).err(), Some(GateError::Malformed(_))), "{bad}");
    }
    let long = format!("{{\"ie\":E0,\"natVal\":\"{}\"}}\n", "9".repeat(2_000));
    assert_eq!(continued(&long).err(), Some(GateError::TooLarge));
    // An expression deeper than the kernels are asked to go.
    let (mut e, mut at) = (genesis(), sort);
    for _ in 0..=MAX_DEPTH {
        at = e.expr(pqois_kernel::export::Expr::App(at, sort)).unwrap();
    }
    let tail = e.text()[GENESIS.len()..].to_owned();
    assert_eq!(continued(&tail).err(), Some(GateError::TooLarge));
}

/// Certificates with one digit of one line changed: the gate or a kernel refuses, or what is accepted is a
/// proof for the same program.
#[test]
fn a_changed_certificate_does_not_admit_another_program() {
    let good = admission("clear");
    let admitted = good.check(&WALLET, ExitRule::Keyed).unwrap();
    let digits: Vec<usize> =
        good.0.shard.bytes().enumerate().filter(|(_, b)| b.is_ascii_digit()).map(|(i, _)| i).collect();
    let (mut accepted, mut by_kernels) = (0, 0);
    for i in digits.iter().step_by(digits.len() / 80) {
        let mut shard = good.0.shard.clone().into_bytes();
        shard[*i] = b'0' + (shard[*i] - b'0' + 1) % 10;
        let mut c = good.0.clone();
        c.shard = String::from_utf8(shard).unwrap();
        match Admission(c).check(&WALLET, ExitRule::Keyed) {
            Ok(a) => {
                assert_eq!(a.program(), admitted.program());
                accepted += 1;
            }
            Err(CertificateError::Kernel(KernelError::Refused(..))) => by_kernels += 1,
            Err(_) => {}
        }
    }
    assert!(accepted < 20 && by_kernels > 3, "{accepted} accepted, {by_kernels} refused by the kernels");
}
