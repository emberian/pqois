//! The kernels in another process. This file is a process of its own, since the choice is for a process.

mod common;

use common::{WALLET, admission};
use pqois_kernel::cell::Refusal;
use pqois_kernel::certificate::{Admission, CertificateError, library};
use pqois_kernel::kernels::{Kernel, KernelError, isolate};
use pqois_kernel::theory::ExitRule;
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::Duration;

#[test]
fn a_worker_process_gives_the_kernels_verdicts() {
    let worker = env!("CARGO_BIN_EXE_pqois-check");
    assert!(isolate(worker.into(), Duration::from_secs(60)));
    assert!(!isolate("/nowhere".into(), Duration::ZERO));
    admission("clear").check(&WALLET, ExitRule::Keyed).unwrap();
    let dead = Admission(library::refutations().remove("dead").unwrap().0);
    let r = dead.check(&WALLET, ExitRule::Keyed);
    assert!(matches!(r, Err(CertificateError::Kernel(KernelError::Refused(Kernel::ConRon, ref why))) if !why.is_empty()));
    assert!(Refusal::from(r.unwrap_err()).is_final());
    // What a node did not get to decide, it does not hold against the certificate.
    let undecided = CertificateError::Kernel(KernelError::Undecided("not done".into()));
    assert!(!Refusal::from(undecided).is_final());

    // Nanoda ends the process on a file like this one. In a worker that is no verdict either.
    let mut child = Command::new(worker).stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(b"{\"nonsense\":0}\n").unwrap();
    assert_ne!(child.wait().unwrap().code(), Some(10));
}
