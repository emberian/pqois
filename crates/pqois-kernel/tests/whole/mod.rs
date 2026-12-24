//! Two kernels that check a whole file from nothing: `con-ron-core` as published, by its own driver's stages
//! and without a budget, and `nanoda_lib`, written independently of it. The chain asks neither.
#![allow(dead_code)]

use con_ron_published::arena::monad::AState;
use con_ron_published::arena::store::PersTier;
use con_ron_published::arena::{checker, pins, stream_index};
use con_ron_published::frontend::{export_c, nat_op_ground::DeclUsedConsts, prelude, prepare};
use con_ron_published::kernel::{env::CheckMode, pins_decode};
use con_ron_published::ron::nat;
use pqois_kernel::export::LEAN_AXIOMS;
use pqois_kernel::kernels::MAX_NAT_BYTES;
use std::panic::{AssertUnwindSafe, catch_unwind};

pub const GENESIS: &str = include_str!("../../artifacts/genesis.ndjson");

/// What each of them says of the signature continued by these lines.
pub fn verdicts(lines: &str) -> [bool; 2] {
    let text = format!("{GENESIS}{lines}");
    [published, nanoda].map(|kernel| {
        std::thread::scope(|s| {
            let big = std::thread::Builder::new().stack_size(1 << 30);
            big.spawn_scoped(s, || catch_unwind(AssertUnwindSafe(|| kernel(&text)))).unwrap().join().unwrap()
        })
        .unwrap_or(false)
    })
}

fn published(text: &str) -> bool {
    let check = || {
        let (tier, mut st) = (PersTier::empty(), AState::empty());
        pins::intern_reserved_pins(&tier, &mut st).ok()?;
        let built_in = prelude::builtin_prelude_e(&tier, &mut st).ok()?;
        let parsed = export_c::parse_bytes(&tier, &mut st, text.as_bytes()).ok()?;
        let prepared = prepare::prepare_d(&tier, &mut st, built_in, parsed.decls, &DeclUsedConsts).ok()?;
        let operations = pins_decode::decode_embedded().ok()?;
        let operations = checker::intern_all_pins(&tier, &mut st, &operations, &nat::from_u64(MAX_NAT_BYTES)).ok()?;
        let index = stream_index::stream_index_empty();
        let index = stream_index::build_index(&tier, &mut st, index, &prepared.decls, 0).ok()?;
        let frozen = checker::freeze_tier(&mut st.store, index);
        let mut worker = checker::worker_state(&st.pins);
        let mut job = |k| {
            checker::run_job(&frozen, &mut worker, &CheckMode::Verified, &operations, None, &prepared.decls, k).ok()
        };
        (0..prepared.decls.len() as u64).try_for_each(&mut job)
    };
    check().is_some()
}

/// It says no by a panic.
fn nanoda(text: &str) -> bool {
    let config = nanoda_lib::util::Config {
        export_file_path: None,
        use_stdin: false,
        permitted_axioms: Some(LEAN_AXIOMS.map(String::from).to_vec()),
        unpermitted_axiom_hard_error: true,
        num_threads: 1,
        stack_size_bytes: 1 << 30,
        nat_extension: true,
        string_extension: true,
        pp_declars: None,
        unknown_pp_declar_hard_error: true,
        pp_options: Default::default(),
        pp_output_path: None,
        pp_to_stdout: false,
        print_success_message: false,
        print_axioms: false,
        unsafe_permit_all_axioms: false,
    };
    let Ok((file, _)) = nanoda_lib::parser::parse_export_file(text.as_bytes(), config) else { return false };
    file.check_all_declars_serial();
    true
}
