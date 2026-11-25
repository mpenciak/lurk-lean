//! Reproducible Rust `lurk-beta` comparison benchmark for Lurk 2.0 (`docs/benchmarks.md`).
//!
//! Runs the exact same Lurk benchmark suite on upstream `lurk-beta` over the Pallas/Vesta curve
//! cycle (`pasta_curves::pallas::Scalar`, Nova `RecursiveSNARK`) at both `rc = 1` (1 Lurk step
//! per Nova fold cycle, matching Lean Lurk 2.0's 1 step/cycle) and `rc = 10` (`lurk-beta`'s
//! standard batching), plus upstream `lurk-beta`'s `sha256_ivc` coprocessor benchmark.
//!
//! ## How to run
//!
//! ```bash
//! git clone --depth 1 https://github.com/lurk-lab/lurk-beta.git /tmp/lurk-beta
//! cp bench/lurk_beta_compare.rs /tmp/lurk-beta/examples/lurk2_compare.rs
//! cd /tmp/lurk-beta
//! # (If building with a newer Rust toolchain / crates.io index, pin legacy transitive crates:)
//! # cargo update -p sppark --precise 0.1.8
//! # cargo update -p ruint --precise 1.12.3
//! # cargo update -p proptest --precise 1.5.0
//! # cargo update -p rand_chacha@0.10.0 --precise 0.3.1
//! cargo +1.91.0 run --release --example lurk2_compare
//! ```

use bellpepper_core::Circuit;
use pasta_curves::pallas::Scalar as PallasScalar;
use std::{sync::Arc, time::Instant};

use lurk::{
    coprocessor::sha256::{Sha256Coproc, Sha256Coprocessor},
    dual_channel::dummy_terminal,
    lang::{Coproc, Lang},
    lem::{
        eval::{eval_step, evaluate, make_eval_step_from_config, EvalConfig},
        multiframe::MultiFrame,
        store::Store,
    },
    proof::{
        nova::{self, NovaProver},
        supernova::FoldingConfig,
        Prover, RecursiveSNARKTrait,
    },
    state::user_sym,
};

struct BenchCase {
    name: &'static str,
    src: &'static str,
    expected_num: Option<u64>,
    expected_u64: Option<u64>,
}

const BENCH_CASES: &[BenchCase] = &[
    BenchCase {
        name: "fib-3",
        src: r#"
(let ((fib (lambda (target)
              (letrec ((next (lambda (a b target)
                               (if (= 0 target)
                                   a
                                   (next b (+ a b) (- target 1))))))
                (next 0 1 target)))))
  (fib 3))
"#,
        expected_num: Some(2),
        expected_u64: None,
    },
    BenchCase {
        name: "go-base-10-1",
        src: r#"
(let ((foo (lambda (a b)
              (letrec ((aux (lambda (i a x)
                              (if (= i b)
                                  x
                                  (let ((x (+ x a))
                                        (a (+ a (* b 2))))
                                    (aux (+ i 1) a x))))))
                (let ((x (+ (* a b) 4)))
                  (aux 0 a x))))))
  (foo 10 1))
"#,
        expected_num: Some(24),
        expected_u64: None,
    },
    BenchCase {
        name: "func-comm",
        src: r#"
(let ((f (lambda (x) (+ (* 3 (* x x)) (+ (* 9 x) 2)))))
  ((open (commit f)) 5))
"#,
        expected_num: Some(122),
        expected_u64: None,
    },
    BenchCase {
        name: "minroot-vdf-1",
        src: r#"
(let ((fifth (lambda (n)
               (let ((n2 (* n n)))
                 (* (* n2 n2) n)))))
  (let ((inv-round (lambda (state)
                     (let ((x (car state))
                           (y (car (cdr state)))
                           (i (car (cdr (cdr state))))
                           (new-i (- i 1))
                           (new-x (- y new-i))
                           (new-y (- (fifth x) new-x)))
                       (cons new-x (cons new-y (cons new-i nil)))))))
    (letrec ((minroot-inv (lambda (state rounds)
                            (if (= rounds 0)
                                state
                                (minroot-inv (inv-round state) (- rounds 1))))))
      (car (minroot-inv '(123 456 3) 1)))))
"#,
        expected_num: Some(454),
        expected_u64: None,
    },
    BenchCase {
        name: "sha256-mix-1",
        src: r#"
(let ((mod32 4294967296u64))
  (let ((add32 (lambda (a b) (% (+ a b) mod32)))
        (rotr7 (lambda (x) (+ (/ x 128u64) (* (% x 128u64) 33554432u64))))
        (rotr18 (lambda (x) (+ (/ x 262144u64) (* (% x 262144u64) 16384u64)))))
    (let ((mix-round (lambda (a b k)
                       (let ((s (add32 (rotr7 a) (rotr18 b))))
                         (add32 (add32 s k) (if (< a b) 1u64 0u64))))))
      (letrec ((loop (lambda (n a b)
                       (if (= n 0u64)
                           a
                           (loop (- n 1u64) (mix-round a b 1116352408u64) a)))))
        (loop 1u64 1779033703u64 3144134277u64)))))
"#,
        expected_num: None,
        expected_u64: Some(4244615742),
    },
];

fn run_core_suite(rc: usize) {
    println!("\n================================================================");
    println!("Rust lurk-beta (Pallas/Vesta Nova, rc = {rc})");
    println!("================================================================");

    let lang = Lang::<PallasScalar>::new();
    let lang_rc = Arc::new(lang);
    let store = Arc::new(Store::<PallasScalar>::default());

    let step_constraints_1 = eval_step().num_constraints(&store);
    let folding_config = Arc::new(FoldingConfig::new_ivc(lang_rc.clone(), rc));
    let blank_mf = MultiFrame::<PallasScalar, Coproc<PallasScalar>>::blank(folding_config, 0);
    let mut cs = bellpepper::util_cs::metric_cs::MetricCS::<PallasScalar>::new();
    blank_mf.synthesize(&mut cs).unwrap();
    let lurk_mf_constraints = cs.num_constraints();

    let t_pp0 = Instant::now();
    let pp = nova::public_params::<PallasScalar, Coproc<PallasScalar>>(rc, lang_rc.clone());
    let t_pp = t_pp0.elapsed();

    let t_pk0 = Instant::now();
    let _ = pp.pk();
    let _ = pp.vk();
    let t_pk = t_pk0.elapsed();

    let (prim_cons, sec_cons) = pp.pp.num_constraints();
    let (prim_vars, sec_vars) = pp.pp.num_variables();
    let prim_nova_overhead = prim_cons.saturating_sub(lurk_mf_constraints);

    println!("Circuit sizes (rc = {rc}):");
    println!("  Lurk step (1 frame, eval_step):  {step_constraints_1} constraints");
    println!("  Lurk MultiFrame ({rc} frames):     {lurk_mf_constraints} constraints");
    println!("  Primary Nova overhead:           {prim_nova_overhead} constraints");
    println!("  Primary total (Lurk + Nova):     {prim_cons} constraints, {prim_vars} vars");
    println!("  Secondary total (Nova):          {sec_cons} constraints, {sec_vars} vars");
    println!(
        "  Combined (Primary + Secondary):  {} constraints, {} vars",
        prim_cons + sec_cons,
        prim_vars + sec_vars
    );
    println!("  PublicParams setup time:         {:.2} ms", t_pp.as_secs_f64() * 1000.0);
    println!("  CompressedSNARK pk/vk setup:     {:.2} ms", t_pk.as_secs_f64() * 1000.0);

    let prover = NovaProver::<PallasScalar, Coproc<PallasScalar>>::new(rc, lang_rc.clone());

    println!("\n| Benchmark | Frames | Cycles | Eval (ms) | Prove (ms) | ms/Frame | ms/Cycle | Verify (ms) | Compress (ms) | CompVerify (ms) | Size (B) | Result |");
    println!("| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |");

    for case in BENCH_CASES {
        let expr = store.read_with_default_state(case.src).unwrap();

        let t_eval0 = Instant::now();
        let frames = evaluate::<PallasScalar, Coproc<PallasScalar>>(
            None,
            expr,
            &store,
            100_000,
            &dummy_terminal(),
        )
        .unwrap();
        let t_eval = t_eval0.elapsed();
        let num_frames = frames.len();

        let t_prove0 = Instant::now();
        let (proof, z0, zi, num_steps) = prover
            .prove_from_frames(&pp, &frames, &store, None)
            .unwrap();
        let t_prove = t_prove0.elapsed();

        let t_ver0 = Instant::now();
        let ok = proof.verify(&pp, &z0, &zi).unwrap();
        let t_ver = t_ver0.elapsed();
        assert!(ok, "verification failed for {}", case.name);

        let t_comp0 = Instant::now();
        let compressed = proof.compress(&pp).unwrap();
        let t_comp = t_comp0.elapsed();

        let t_cver0 = Instant::now();
        let comp_ok = compressed.verify(&pp, &z0, &zi).unwrap();
        let t_cver = t_cver0.elapsed();
        assert!(comp_ok, "compressed verification failed for {}", case.name);

        let comp_size = match compressed.as_ref() {
            nova::Proof::Compressed(cs, _, _) => bincode::serialized_size(cs.as_ref()).unwrap(),
            nova::Proof::Recursive(..) => panic!("expected compressed Nova proof"),
        };

        let out_ptr = frames.last().unwrap().output[0];
        let out_str = if let Some(n) = store.fetch_num(&out_ptr) {
            if let Some(exp) = case.expected_num {
                assert_eq!(*n, PallasScalar::from(exp), "mismatch on {}", case.name);
            }
            format!("{n:?}")
        } else if let Some(u) = store.fetch_u64(&out_ptr) {
            if let Some(exp) = case.expected_u64 {
                assert_eq!(u, exp, "mismatch on {}", case.name);
            }
            format!("{u}u64")
        } else {
            format!("{out_ptr:?}")
        };

        let prove_ms = t_prove.as_secs_f64() * 1000.0;
        println!(
            "| {} | {} | {} | {:.2} | {:.2} | {:.2} | {:.2} | {:.2} | {:.2} | {:.2} | {} | {} |",
            case.name,
            num_frames,
            num_steps,
            t_eval.as_secs_f64() * 1000.0,
            prove_ms,
            prove_ms / (num_frames as f64),
            prove_ms / (num_steps as f64),
            t_ver.as_secs_f64() * 1000.0,
            t_comp.as_secs_f64() * 1000.0,
            t_cver.as_secs_f64() * 1000.0,
            comp_size,
            out_str,
        );
    }
}

fn run_sha256_coproc(rc: usize) {
    println!("\n================================================================");
    println!("Rust lurk-beta upstream sha256_ivc coprocessor (Pallas/Vesta Nova, arity=1, rc={rc})");
    println!("================================================================");

    let arity = 1usize;
    let store = Arc::new(Store::<PallasScalar>::default());
    let cproc_sym = user_sym(&format!("sha256_ivc_{arity}"));
    let mut lang = Lang::<PallasScalar, Sha256Coproc<PallasScalar>>::new();
    lang.add_coprocessor(cproc_sym, Sha256Coprocessor::new(arity));
    let lang_rc = Arc::new(lang.clone());

    let lurk_step = make_eval_step_from_config(&EvalConfig::new_ivc(&lang));

    let folding_config = Arc::new(FoldingConfig::new_ivc(lang_rc.clone(), rc));
    let blank_mf = MultiFrame::<PallasScalar, Sha256Coproc<PallasScalar>>::blank(folding_config, 0);
    let mut cs = bellpepper::util_cs::metric_cs::MetricCS::<PallasScalar>::new();
    blank_mf.synthesize(&mut cs).unwrap();
    let lurk_mf_constraints = cs.num_constraints();

    let t_pp0 = Instant::now();
    let pp = nova::public_params::<PallasScalar, Sha256Coproc<PallasScalar>>(rc, lang_rc.clone());
    let t_pp = t_pp0.elapsed();

    let t_pk0 = Instant::now();
    let _ = pp.pk();
    let _ = pp.vk();
    let t_pk = t_pk0.elapsed();

    let (prim_cons, sec_cons) = pp.pp.num_constraints();
    let (prim_vars, sec_vars) = pp.pp.num_variables();
    let prim_nova_overhead = prim_cons.saturating_sub(lurk_mf_constraints);

    println!("Circuit sizes (sha256_ivc_1, rc = {rc}):");
    println!("  Lurk+SHA256 MultiFrame ({rc} frames): {lurk_mf_constraints} constraints");
    println!("  Primary Nova overhead:              {prim_nova_overhead} constraints");
    println!("  Primary total:                      {prim_cons} constraints, {prim_vars} vars");
    println!("  Secondary total:                    {sec_cons} constraints, {sec_vars} vars");
    println!(
        "  Combined (Primary + Secondary):     {} constraints, {} vars",
        prim_cons + sec_cons,
        prim_vars + sec_vars
    );
    println!("  PublicParams setup time:            {:.2} ms", t_pp.as_secs_f64() * 1000.0);
    println!("  CompressedSNARK pk/vk setup:        {:.2} ms", t_pk.as_secs_f64() * 1000.0);

    let program = format!(
        r#"
(letrec ((encode-1 (lambda (term)
            (let ((type (car term))
                  (value (cdr term)))
                (if (eq 'sha256 type)
                    (eval (cons 'sha256_ivc_{arity} value))
                    (if (eq 'lurk type)
                        (commit value)
                        (if (eq 'id type)
                            value))))))
         (encode (lambda (input)
                   (if input
                       (cons
                           (encode-1 (car input))
                           (encode (cdr input)))))))
  (encode '((sha256 . (0)))))
"#
    );
    let expr = store.read_with_default_state(&program).unwrap();

    let t_eval0 = Instant::now();
    let frames = evaluate(
        Some((&lurk_step, &[], &lang)),
        expr,
        &store,
        10_000,
        &dummy_terminal(),
    )
    .unwrap();
    let t_eval = t_eval0.elapsed();
    let num_frames = frames.len();

    let prover = NovaProver::<PallasScalar, Sha256Coproc<PallasScalar>>::new(rc, lang_rc.clone());
    let t_prove0 = Instant::now();
    let (proof, z0, zi, num_steps) = prover
        .prove_from_frames(&pp, &frames, &store, None)
        .unwrap();
    let t_prove = t_prove0.elapsed();

    let t_ver0 = Instant::now();
    let ok = proof.verify(&pp, &z0, &zi).unwrap();
    let t_ver = t_ver0.elapsed();
    assert!(ok, "sha256_ivc verification failed");

    let t_comp0 = Instant::now();
    let compressed = proof.compress(&pp).unwrap();
    let t_comp = t_comp0.elapsed();

    let t_cver0 = Instant::now();
    let comp_ok = compressed.verify(&pp, &z0, &zi).unwrap();
    let t_cver = t_cver0.elapsed();
    assert!(comp_ok, "sha256_ivc compressed verification failed");

    let comp_size = match compressed.as_ref() {
        nova::Proof::Compressed(cs, _, _) => bincode::serialized_size(cs.as_ref()).unwrap(),
        nova::Proof::Recursive(..) => panic!("expected compressed Nova proof"),
    };

    let prove_ms = t_prove.as_secs_f64() * 1000.0;
    println!(
        "sha256_ivc_1 (rc={rc}): frames={num_frames}, cycles={num_steps}, eval={:.2} ms, prove={:.2} ms ({:.2} ms/frame, {:.2} ms/cycle), verify={:.2} ms, compress={:.2} ms, comp_verify={:.2} ms, size={} B",
        t_eval.as_secs_f64() * 1000.0,
        prove_ms,
        prove_ms / (num_frames as f64),
        prove_ms / (num_steps as f64),
        t_ver.as_secs_f64() * 1000.0,
        t_comp.as_secs_f64() * 1000.0,
        t_cver.as_secs_f64() * 1000.0,
        comp_size,
    );
}

fn main() {
    run_core_suite(1);
    run_core_suite(10);
    run_sha256_coproc(1);
    run_sha256_coproc(10);
}
