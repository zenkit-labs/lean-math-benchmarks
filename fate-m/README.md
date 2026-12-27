# FATE-M (Formal Algebra Theorem Evaluation — Medium) — Zenkit Labs Verified Proofs

- **Upstream Benchmark**: https://github.com/frenzymath/FATE
- **Result**: **148 / 150** verified proofs (98.7% raw; **100.0%** of all 148 provable statements) + **2** machine-checked formalization-bug disproofs
- **Pinned Lean Toolchain(s)**: `v4.16.0`
- **Total Verified LOC**: `3,737` (avg `25.2` LOC/proof, max `105` LOC)
- **Verification Standard**: Tier-S+ Zero-Dispute (`0` errors, `0` `sorry`, `0` `maxHeartbeats`/`maxRecDepth` overrides, standard axioms ⊆ `{propext, Classical.choice, Quot.sound}`, official upstream static precheck + binary `.olean` kernel dual-module `ConstantInfo`/`Expr` equality against untouched upstream statements)

## Reproducible Verification

```bash
../scripts/verify_all.sh . /path/to/pinned_lean_workspace
```

## Formalization Bug Disproofs (2 Standalone Lean 4 Counterexamples)

Every counterexample below is machine-checked in Lean 4 with `0 sorry`, `0 warnings`, and standard axioms only:

| Problem ID | Toolchain | Standalone Disproof | Root Cause |
|---|---|---|---|
| `fate-m::131` | `v4.16.0` | [`fate_m_131_disproof.lean`](./bug_disproofs/fate_m_131_disproof.lean) | Formalization wrote Subgroup.center G = Subgroup.normalizer H instead of Subgroup.centralizer (H : Set G) = Subgroup.normalizer H; disproved on S_3 with H = <(0 1)> |
| `fate-m::42` | `v4.16.0` | [`fate_m_42_disproof.lean`](./bug_disproofs/fate_m_42_disproof.lean) | Omits finite-order hypotheses (0 < orderOf c, 0 < orderOf d); infinite-order c in Multiplicative ℤ gives orderOf c = 0, gcd 0 2 = 2 > 1, but orderOf (c,d) < 0 is impossible in ℕ |
