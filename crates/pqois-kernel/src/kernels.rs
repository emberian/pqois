//! The two kernels, and both have to say yes.
//!
//! `con-ron-core` is a port of a Lean kernel with a consistency proof, itself proved against that kernel.
//! `nanoda_lib` is written independently of it. Each reads the whole file and checks every declaration in
//! it from nothing, Lean's own library included.
//!
//! What a kernel says of a file does not depend on the node. Whether it gets to say it does: neither kernel
//! counts its steps, and a proof can be made to need more time or memory than a node has. A node that runs
//! its kernels in another process ([`isolate`]) stops them at a limit and has then decided nothing
//! ([`KernelError::Undecided`]).

use crate::export::{GateError, LEAN_AXIOMS};
use con_ron_core::arena::monad::AState;
use con_ron_core::arena::store::PersTier;
use con_ron_core::arena::{checker, pins, stream_index};
use con_ron_core::frontend::{export_c, nat_op_ground::DeclUsedConsts, prelude, prepare};
use con_ron_core::kernel::{core_types::CheckError, env::CheckMode, pins_decode};
use con_ron_core::ron::nat;
use pqois_witness::{Hash, keccak256};
use std::collections::HashSet;
use std::io::{Read, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::{Duration, Instant};

/// Address space of a checking thread's stack, which is used as far as a proof needs it.
const STACK_BYTES: usize = 1 << 30;
/// Largest numeral a proof may compute.
const MAX_NAT_BYTES: u64 = 4_096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kernel {
    ConRon,
    Nanoda,
}

/// Why a proof is not accepted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KernelError {
    /// The gate lets the file through to neither kernel.
    Gate(GateError),
    /// A kernel says no, in its own words.
    Refused(Kernel, String),
    /// The kernels did not get to an answer on this node.
    Undecided(String),
}

impl From<GateError> for KernelError {
    fn from(e: GateError) -> Self {
        Self::Gate(e)
    }
}

/// The program that runs the kernels for this process, and how long it may take.
static WORKER: OnceLock<(PathBuf, Duration)> = OnceLock::new();

/// From now on run the kernels in processes of `worker` (this crate's binary `pqois-check`), each at most
/// for `limit`. Returns whether this is the first call, which alone counts.
pub fn isolate(worker: PathBuf, limit: Duration) -> bool {
    WORKER.set((worker, limit)).is_ok()
}

/// Whether both kernels accept every declaration of an export file. Files accepted before are remembered.
pub(crate) fn check(text: &str) -> Result<(), KernelError> {
    static ACCEPTED: Mutex<Option<HashSet<Hash>>> = Mutex::new(None);
    let remembered = || ACCEPTED.lock().unwrap_or_else(PoisonError::into_inner);
    let digest = keccak256(&[text.as_bytes()]);
    if remembered().as_ref().is_some_and(|s| s.contains(&digest)) {
        return Ok(());
    }
    match WORKER.get() {
        Some((worker, limit)) => check_in(worker, *limit, text)?,
        None => check_here(text)?,
    }
    remembered().get_or_insert_default().insert(digest);
    Ok(())
}

/// Run both kernels in this process.
fn check_here(text: &str) -> Result<(), KernelError> {
    check_with(Kernel::ConRon, text)?;
    check_with(Kernel::Nanoda, text)
}

/// Run one kernel in this process. One alone decides nothing for the chain.
pub fn check_with(kernel: Kernel, text: &str) -> Result<(), KernelError> {
    let run = match kernel {
        Kernel::ConRon => con_ron,
        Kernel::Nanoda => nanoda,
    };
    let verdict: Result<(), String> = std::thread::scope(|s| {
        let spawned = std::thread::Builder::new().stack_size(STACK_BYTES).spawn_scoped(s, || {
            // Nanoda says no by a panic.
            catch_unwind(AssertUnwindSafe(|| run(text))).unwrap_or_else(|p| {
                let said = p.downcast_ref::<String>().cloned();
                Err(said.or_else(|| p.downcast_ref::<&str>().map(|s| (*s).into())).unwrap_or_default())
            })
        });
        let thread = spawned.map_err(|e| KernelError::Undecided(e.to_string()))?;
        thread.join().map_err(|_| KernelError::Undecided("the checking thread died".into()))
    })?;
    verdict.map_err(|why| KernelError::Refused(kernel, why))
}

/// The stages of `con-ron`'s own driver, in its order, over a file in memory.
fn con_ron(text: &str) -> Result<(), String> {
    struct Whole<'a>(&'a [u8]);
    impl export_c::ChunkSource for Whole<'_> {
        fn next_chunk(&mut self) -> Vec<u8> {
            std::mem::take(&mut self.0).to_vec()
        }
    }
    let say = |e: CheckError| {
        let (CheckError::NotImplemented(m) | CheckError::Invalid(m) | CheckError::Internal(m) | CheckError::Native(m)) =
            e;
        m.into_iter().filter_map(char::from_u32).collect::<String>()
    };
    let at = |(e, i): (CheckError, u64)| format!("{} [{i}]", say(e));
    let (tier, mut st) = (PersTier::empty(), AState::empty());
    pins::intern_reserved_pins(&tier, &mut st).map_err(say)?;
    let built_in = prelude::builtin_prelude_e(&tier, &mut st).map_err(at)?;
    let parsed = export_c::parse_source(&tier, &mut st, &mut Whole(text.as_bytes())).map_err(at)?;
    let prepared = prepare::prepare_d(&tier, &mut st, built_in, parsed.decls, &DeclUsedConsts).map_err(say)?;
    let operations = pins_decode::decode_embedded().map_err(say)?;
    let operations =
        checker::intern_all_pins(&tier, &mut st, &operations, &nat::from_u64(MAX_NAT_BYTES)).map_err(say)?;
    let index = stream_index::build_index(&tier, &mut st, stream_index::stream_index_empty(), &prepared.decls, 0);
    let frozen = checker::freeze_tier(&mut st.store, index.map_err(at)?);
    let mut worker = checker::worker_state(&st.pins);
    (0..prepared.decls.len() as u64).try_for_each(|k| {
        checker::run_job(&frozen, &mut worker, &CheckMode::Verified, &operations, None, &prepared.decls, k).map_err(at)
    })
}

fn nanoda(text: &str) -> Result<(), String> {
    let config = nanoda_lib::util::Config {
        export_file_path: None,
        use_stdin: false,
        permitted_axioms: Some(LEAN_AXIOMS.map(String::from).to_vec()),
        unpermitted_axiom_hard_error: true,
        num_threads: 1,
        stack_size_bytes: STACK_BYTES,
        nat_extension: true,
        string_extension: false,
        pp_declars: None,
        unknown_pp_declar_hard_error: true,
        pp_options: Default::default(),
        pp_output_path: None,
        pp_to_stdout: false,
        print_success_message: false,
        print_axioms: false,
        unsafe_permit_all_axioms: false,
    };
    let (file, _) = nanoda_lib::parser::parse_export_file(text.as_bytes(), config).map_err(|e| e.to_string())?;
    file.check_all_declars_serial();
    Ok(())
}

// ----- in another process -----

const REFUSED: [(Kernel, u8); 2] = [(Kernel::ConRon, 11), (Kernel::Nanoda, 12)];

/// The body of the worker: check the file on standard input. The exit code is the verdict, and a refusal's
/// words are on standard output.
pub fn worker() -> std::process::ExitCode {
    let mut text = String::new();
    if std::io::stdin().read_to_string(&mut text).is_err() {
        return 2.into();
    }
    match check_here(&text) {
        Ok(()) => 10.into(),
        Err(KernelError::Refused(kernel, why)) => {
            print!("{why}");
            REFUSED.iter().find(|(k, _)| *k == kernel).map_or(2, |(_, c)| *c).into()
        }
        Err(_) => 2.into(),
    }
}

fn check_in(worker: &PathBuf, limit: Duration, text: &str) -> Result<(), KernelError> {
    let undecided = |e: std::io::Error| KernelError::Undecided(e.to_string());
    let (input, output) = (Stdio::piped(), Stdio::piped());
    let mut child = Command::new(worker).stdin(input).stdout(output).stderr(Stdio::null()).spawn().map_err(undecided)?;
    let (stdin, stdout) = (child.stdin.take(), child.stdout.take());
    std::thread::scope(|s| {
        // A worker that stops early closes its end, and its exit code says the rest.
        s.spawn(move || stdin.map(|mut i| i.write_all(text.as_bytes())));
        let said = s.spawn(move || {
            let mut words = String::new();
            stdout.map(|o| o.take(1 << 16).read_to_string(&mut words));
            words
        });
        let start = Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait().map_err(undecided)? {
                break status;
            }
            if start.elapsed() > limit {
                child.kill().and_then(|()| child.wait()).map_err(undecided)?;
                return Err(KernelError::Undecided(format!("not done after {limit:?}")));
            }
            std::thread::sleep(Duration::from_millis(5));
        };
        let words = said.join().unwrap_or_default();
        let code = status.code();
        if code == Some(10) {
            return Ok(());
        }
        match REFUSED.iter().find(|(_, c)| code == Some(i32::from(*c))) {
            Some((kernel, _)) => Err(KernelError::Refused(*kernel, words)),
            None => Err(KernelError::Undecided(format!("the worker ended with {status}"))),
        }
    })
}
