//! Signed inputs shaped like BFT certificates, for the Dovetail CLI.
//!
//! Not part of Dovetail.  Copy to `crates/dovetail-cli/examples/bft_scenarios.rs` in a checkout of
//! a16z/dovetail (tested at 2beef369) and build with
//! `cargo build --release --locked -p dovetail-cli --example bft_scenarios`.
//! Keys are derived from public seeds: test use only.
//!
//! usage: bft_scenarios 44|65 OUTDIR N M NI
//!   N   validators of the single instance (n = 3f+1)
//!   M   number of instances in the "cut" scenario, each with NI validators
//!
//! Files written to OUTDIR (each a Dovetail signed input, padded to the next supported batch size
//! by repeating its first record):
//!   qc_a.bin        2f+1 votes for digest A in (instance 7, view 42), signers 0..2f
//!   qc_b.bin        2f+1 votes for digest B in the same view, signers f..3f   (overlap: f+1 signers)
//!   tc.bin          2f+1 timeout messages for view 43, each naming the signer's own highest QC view
//!   cut.bin         for each of M instances, 2f_i+1 signatures on that instance's head
//!   pad_attack.bin  one valid vote for digest A repeated 256 times
//!   registry.bin    the N public keys of the single instance, in validator order
//!   cut_registry.bin  the M*NI public keys of the cut scenario, instance by instance
//!   manifest.json   sizes, thresholds, messages and the expected culprit set
#![forbid(unsafe_code)]
#![allow(clippy::duplicate_mod, clippy::pedantic)]

type Error = Box<dyn std::error::Error + Send + Sync>;

macro_rules! scenarios {
    ($set:ident, $marker:ident) => {
        pub mod $set {
            use dovetail_cli::$set::input::{SignedInput, SIGNATURE_BYTES};
            use dovetail_mldsa::{bounded::BoundedVerifyingKey, scheme, Error as MlError};
            use dovetail_types::{ParamSet, $marker};
            use rayon::prelude::*;
            use std::{fs, path::Path};
            type PublicRecord = dovetail_types::PublicRecordFor<$marker>;
            type Statement = dovetail_types::StatementFor<$marker>;
            const SET: dovetail_types::ParameterSet = $marker::SET;
            type Res<T> = Result<T, super::Error>;
            type Row = (Vec<u8>, Vec<u8>, [u8; SIGNATURE_BYTES]);

            pub struct Validator {
                pub pk: Vec<u8>,
                sk: Vec<u8>,
            }

            fn validator(tag: u32, index: u32) -> Res<Validator> {
                let mut seed = [0u8; 32];
                seed[..11].copy_from_slice(b"pqois-agg-1");
                seed[12..16].copy_from_slice(&tag.to_le_bytes());
                seed[16..20].copy_from_slice(&index.to_le_bytes());
                for attempt in 0..=u32::MAX {
                    seed[20..24].copy_from_slice(&attempt.to_le_bytes());
                    let (pk, sk) = scheme::keygen_internal(SET, &seed);
                    match BoundedVerifyingKey::new(SET, &pk) {
                        Err(MlError::MatrixCapacity) => continue,
                        other => {
                            other?;
                        }
                    }
                    return Ok(Validator { pk, sk: sk.to_vec() });
                }
                Err("key generation exhausted".into())
            }

            fn sign(v: &Validator, msg: &[u8]) -> Res<Row> {
                let bounded = BoundedVerifyingKey::new(SET, &v.pk)?;
                for attempt in 0..=u32::MAX {
                    let mut rnd = [0u8; 32];
                    rnd[..4].copy_from_slice(&attempt.to_le_bytes());
                    let sig = scheme::sign(SET, &v.sk, msg, b"", &rnd)?;
                    match bounded.prepare(msg, &sig) {
                        Err(MlError::ChallengeCapacity) => continue,
                        other => {
                            other?;
                        }
                    }
                    let sig: [u8; SIGNATURE_BYTES] =
                        sig.try_into().map_err(|_| "unexpected signature width")?;
                    return Ok((v.pk.clone(), msg.to_vec(), sig));
                }
                Err("signing exhausted".into())
            }

            fn write_batch(path: &Path, mut rows: Vec<Row>) -> Res<(usize, usize)> {
                let real = rows.len();
                let mut size = 256usize;
                while size < real {
                    size *= 2;
                }
                let first = rows[0].clone();
                while rows.len() < size {
                    rows.push(first.clone());
                }
                let mut publics = Vec::with_capacity(size);
                let mut sigs = Vec::with_capacity(size);
                for (pk, msg, sig) in rows {
                    publics.push(PublicRecord::new(&pk, &msg)?);
                    sigs.push(sig);
                }
                let input = SignedInput::new(Statement::new(publics)?, sigs)?;
                fs::write(path, input.encode())?;
                Ok((real, size))
            }

            pub fn run(out: &Path, n: u32, m: u32, ni: u32) -> Res<serde_json::Value> {
                fs::create_dir_all(out)?;
                let f = (n - 1) / 3;
                let q = 2 * f + 1;
                let vals: Vec<Validator> =
                    (0..n).into_par_iter().map(|i| validator(1, i)).collect::<Res<_>>()?;
                fs::write(out.join("registry.bin"), vals.iter().flat_map(|v| v.pk.clone()).collect::<Vec<u8>>())?;

                let msg_a = b"pqois/vote/v1|inst=7|view=42|digest=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_vec();
                let msg_b = b"pqois/vote/v1|inst=7|view=42|digest=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb".to_vec();
                let a_signers: Vec<u32> = (0..q).collect();
                let b_signers: Vec<u32> = (n - q..n).collect();
                let rows_a: Vec<Row> = a_signers.par_iter().map(|&i| sign(&vals[i as usize], &msg_a)).collect::<Res<_>>()?;
                let rows_b: Vec<Row> = b_signers.par_iter().map(|&i| sign(&vals[i as usize], &msg_b)).collect::<Res<_>>()?;
                let pad = vec![rows_a[0].clone()];
                let qa = write_batch(&out.join("qc_a.bin"), rows_a)?;
                let qb = write_batch(&out.join("qc_b.bin"), rows_b)?;
                let pa = write_batch(&out.join("pad_attack.bin"), pad)?;

                let rows_tc: Vec<Row> = a_signers
                    .par_iter()
                    .map(|&i| {
                        let msg = format!("pqois/timeout/v1|inst=7|view=43|high_qc_view={}", 40 + (i % 3));
                        sign(&vals[i as usize], msg.as_bytes())
                    })
                    .collect::<Res<_>>()?;
                let tc = write_batch(&out.join("tc.bin"), rows_tc)?;

                let fi = (ni - 1) / 3;
                let qi = 2 * fi + 1;
                let mut cut_registry = Vec::new();
                let mut cut_rows: Vec<Row> = Vec::new();
                let mut heads = Vec::new();
                for j in 0..m {
                    let inst: Vec<Validator> =
                        (0..ni).into_par_iter().map(|i| validator(100 + j, i)).collect::<Res<_>>()?;
                    for v in &inst {
                        cut_registry.extend_from_slice(&v.pk);
                    }
                    let head = format!("pqois/head/v1|inst={j}|epoch=3|height=1000|root={:064x}", u64::from(j) * 0x9e37_79b9 + 1);
                    let rows: Vec<Row> = (0..qi)
                        .into_par_iter()
                        .map(|i| sign(&inst[i as usize], head.as_bytes()))
                        .collect::<Res<_>>()?;
                    cut_rows.extend(rows);
                    heads.push(head);
                }
                fs::write(out.join("cut_registry.bin"), cut_registry)?;
                let cut = write_batch(&out.join("cut.bin"), cut_rows)?;

                let culprits: Vec<u32> = (n - q..q).collect();
                Ok(serde_json::json!({
                    "parameter_set": SET.name(), "n": n, "f": f, "q": q,
                    "msg_a": String::from_utf8_lossy(&msg_a), "msg_b": String::from_utf8_lossy(&msg_b),
                    "qc_a": {"signers": qa.0, "records": qa.1}, "qc_b": {"signers": qb.0, "records": qb.1},
                    "tc": {"signers": tc.0, "records": tc.1},
                    "pad_attack": {"signers": pa.0, "records": pa.1},
                    "cut": {"instances": m, "n_i": ni, "q_i": qi, "signatures": cut.0, "records": cut.1, "heads": heads},
                    "expected_culprits": culprits,
                }))
            }
        }
    };
}

scenarios!(mldsa44, MlDsa44);
scenarios!(mldsa65, MlDsa65);

fn main() -> Result<(), Error> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [set, out, n, m, ni] = args.as_slice() else {
        return Err("usage: bft_scenarios 44|65 OUTDIR N M NI".into());
    };
    let (n, m, ni): (u32, u32, u32) = (n.parse()?, m.parse()?, ni.parse()?);
    let out = std::path::Path::new(out);
    let report = match set.as_str() {
        "44" => mldsa44::run(out, n, m, ni)?,
        "65" => mldsa65::run(out, n, m, ni)?,
        _ => return Err("expected parameter set 44 or 65".into()),
    };
    std::fs::write(out.join("manifest.json"), serde_json::to_vec_pretty(&report)?)?;
    println!("{report}");
    Ok(())
}
