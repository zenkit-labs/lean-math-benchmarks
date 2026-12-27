# FATE-H (Formal Algebra Theorem Evaluation — Hard) — Zenkit Labs Verified Proofs

- **Upstream Benchmark**: https://github.com/frenzymath/FATE
- **Result**: **98 / 100** verified proofs (98.0% raw; **100.0%** of all 98 provable statements) + **2** machine-checked formalization-bug disproofs
- **Pinned Lean Toolchain(s)**: `v4.16.0`
- **Total Verified LOC**: `19,839` (avg `202.4` LOC/proof, max `1,922` LOC)
- **Verification Standard**: Tier-S+ Zero-Dispute (`0` errors, `0` `sorry`, `0` `maxHeartbeats`/`maxRecDepth` overrides, standard axioms ⊆ `{propext, Classical.choice, Quot.sound}`, official upstream static precheck + binary `.olean` kernel dual-module `ConstantInfo`/`Expr` equality against untouched upstream statements)

## Reproducible Verification

```bash
../scripts/verify_all.sh . /path/to/pinned_lean_workspace
```

## Formalization Bug Disproofs (2 Standalone Lean 4 Counterexamples)

Every counterexample below is machine-checked in Lean 4 with `0 sorry`, `0 warnings`, and standard axioms only:

| Problem ID | Toolchain | Standalone Disproof | Root Cause |
|---|---|---|---|
| `fate-h::78` | `v4.16.0` | [`fate_h_78_disproof.lean`](./bug_disproofs/fate_h_78_disproof.lean) | Omits Function.Injective (algebraMap R R'); disproved on Z -> ZMod 4 |
| `fate-h::93` | `v4.16.0` | [`fate_h_93_disproof.lean`](./bug_disproofs/fate_h_93_disproof.lean) | Bundled CancelCommMonoidWithZero (Ideal O) vs Ideal.commSemiring allows arbitrary multiplication; disproved on Z[X] ~= Q |
