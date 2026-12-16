use std::hint::black_box;

use ark_bls12_381::{Bls12_381, Fr};
use ark_std::{
    UniformRand,
    rand::{SeedableRng, rngs::StdRng},
};
use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};
use qanizk::{
    crs::Crs,
    or2, orn,
    params::{DhStatement, Params},
    sphf::Sphf,
    switchers::{self, DisjunctionSphf, SwitcherParams},
};

type E = Bls12_381;

fn bench_or2(c: &mut Criterion) {
    let rng = &mut StdRng::seed_from_u64(1);
    let params = Params::<E>::setup(rng);
    let (crs, td) = Crs::generate(&params, rng);
    let r = Fr::rand(rng);
    let stmt = or2::Statement {
        c1: DhStatement::from_witness(&params, &r),
        c2: DhStatement::random(rng),
    };
    let proof = or2::prove(&crs, &stmt, &or2::Witness::Left(r), rng).unwrap();

    let mut g = c.benchmark_group("or2");
    g.bench_function("prove", |b| {
        b.iter(|| or2::prove(&crs, &stmt, &or2::Witness::Left(r), rng).unwrap())
    });
    g.bench_function("simulate", |b| {
        b.iter(|| or2::simulate(&crs, &td, &stmt, rng))
    });
    g.bench_function("verify", |b| {
        b.iter(|| black_box(or2::verify(&crs, &stmt, &proof)))
    });
    g.bench_function("verify_batched", |b| {
        b.iter(|| black_box(or2::verify_batched(&crs, &stmt, &proof, rng)))
    });
    g.finish();
}

fn bench_orn(c: &mut Criterion) {
    let rng = &mut StdRng::seed_from_u64(2);
    let params = Params::<E>::setup(rng);
    let (crs, _) = Crs::generate(&params, rng);

    let mut g = c.benchmark_group("orn");
    for n in [2usize, 4, 8, 16] {
        let r = Fr::rand(rng);
        let stmts: Vec<_> = (0..n)
            .map(|i| {
                if i == 0 {
                    DhStatement::from_witness(&params, &r)
                } else {
                    DhStatement::random(rng)
                }
            })
            .collect();
        let proof = orn::prove(&crs, &stmts, 0, &r, rng).unwrap();
        g.bench_with_input(BenchmarkId::new("prove", n), &n, |b, _| {
            b.iter(|| orn::prove(&crs, &stmts, 0, &r, rng).unwrap())
        });
        g.bench_with_input(BenchmarkId::new("verify", n), &n, |b, _| {
            b.iter(|| black_box(orn::verify(&crs, &stmts, &proof)))
        });
        g.bench_with_input(BenchmarkId::new("verify_batched", n), &n, |b, _| {
            b.iter(|| black_box(orn::verify_batched(&crs, &stmts, &proof, rng)))
        });
    }
    g.finish();
}

fn bench_sphf(c: &mut Criterion) {
    let rng = &mut StdRng::seed_from_u64(3);
    let params = Params::<E>::setup(rng);
    let sp = SwitcherParams::setup(&params, rng);

    let mut g = c.benchmark_group("sphf_disjunction");
    for n in [2usize, 4, 8] {
        let r = Fr::rand(rng);
        let stmts: Vec<_> = (0..n)
            .map(|i| {
                if i == 0 {
                    DhStatement::from_witness(&params, &r)
                } else {
                    DhStatement::random(rng)
                }
            })
            .collect();
        let sphf = DisjunctionSphf::new(sp, n);
        let hk = sphf.hash_kg(rng);
        let hp = sphf.proj_kg(&hk);
        let (word, wit) = switchers::trans(&sp, &stmts, 0, &r, rng).unwrap();
        g.bench_with_input(BenchmarkId::new("hash", n), &n, |b, _| {
            b.iter(|| black_box(sphf.hash(&hk, &word)))
        });
        g.bench_with_input(BenchmarkId::new("proj_hash", n), &n, |b, _| {
            b.iter(|| black_box(sphf.proj_hash(&hp, &word, &wit)))
        });
    }
    g.finish();
}

criterion_group!(benches, bench_or2, bench_orn, bench_sphf);
criterion_main!(benches);
