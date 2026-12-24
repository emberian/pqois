//! The kernel against kernels that begin each time from nothing.

mod whole;

use pqois_kernel::certificate::{Certificate, library};
use pqois_kernel::export::Export;
use pqois_kernel::kernels::{KernelError, MAX_FRAMES, MAX_STEPS};
use pqois_kernel::theory::Genesis;
use std::sync::{Arc, LazyLock};
use std::time::Instant;

/// Every shipped certificate.
fn certificates() -> Vec<(&'static str, Certificate)> {
    let mut all: Vec<_> = library::admissions().into_iter().map(|(n, c)| (n, c.0)).collect();
    all.extend(library::migrations().into_iter().map(|(n, c)| (n, c.0)));
    all.extend(library::optimizations().into_iter().map(|(n, c)| (n, c.0)));
    all.extend(library::passages().into_iter().map(|(n, c)| (n, c.0)));
    all.extend(library::settlements().into_iter().map(|(n, c)| (n, c.0)));
    all.extend(library::passage_refutations().into_iter().map(|(n, c)| (n, c.0)));
    all.extend(library::refutations().into_iter().map(|(n, c)| (n, c.0)));
    all.extend(library::offer_refutations().into_iter().map(|(n, c)| (n, c.0)));
    all
}

fn read(shard: &str) -> Option<Export> {
    static SIGNATURE: LazyLock<Arc<Export>> = LazyLock::new(|| Arc::new(Export::genesis(whole::GENESIS).unwrap()));
    let mut e = Export::continued(&SIGNATURE);
    e.extend(shard).ok()?;
    Some(e)
}

/// `check` on each of these, three at a time.
fn all<T: Sync>(of: &[T], check: impl Fn(&T) + Sync) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..3 {
            s.spawn(|| {
                while let Some(x) = of.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    check(x);
                }
            });
        }
    });
}

#[test]
fn certificates_check_over_the_frozen_signature_as_they_do_from_nothing() {
    let base = Genesis::get().base();
    all(&certificates(), |(name, c)| {
        let start = Instant::now();
        let file = read(&c.shard).unwrap();
        let gate = start.elapsed();
        let cost = base.extend(file.text()).unwrap();
        println!("{name:16} {:7} bytes {:9} steps {:4} frames, gate {gate:.1?}, all {:.1?}", c.shard.len(), cost.steps, cost.frames, start.elapsed());
        // Room for certificates that are harder than any here.
        assert!(cost.steps < MAX_STEPS / 2 && cost.frames < MAX_FRAMES / 2, "{name}: {cost:?}");
        assert_eq!(base.extend(file.text()), Ok(cost));
        assert_eq!(whole::verdicts(&c.shard), [true; 2], "{name}");
    });
}

/// Certificates with one digit of one line changed, of which some are still proofs.
#[test]
fn changed_certificates_get_one_verdict() {
    let shard = library::admissions().remove("clear").unwrap().0.shard;
    let digits: Vec<usize> = shard.bytes().enumerate().filter(|(_, b)| b.is_ascii_digit()).map(|(i, _)| i).collect();
    let changed = digits.iter().step_by(digits.len() / 160).filter_map(|i| {
        let mut bytes = shard.clone().into_bytes();
        bytes[*i] = b'0' + (bytes[*i] - b'0' + 1) % 10;
        read(&String::from_utf8(bytes).unwrap())
    });
    let changed: Vec<Export> = changed.take(24).collect();
    let refused = std::sync::atomic::AtomicUsize::new(0);
    all(&changed, |file| {
        let says = Genesis::get().base().extend(file.text());
        assert!(matches!(says, Ok(_) | Err(KernelError::Refused(_))), "{says:?}");
        refused.fetch_add(usize::from(says.is_err()), std::sync::atomic::Ordering::Relaxed);
        assert_eq!(whole::verdicts(file.text()), [says.is_ok(); 2]);
    });
    assert!(refused.into_inner() > 5);
}
