# FATE-X (Formal Algebra Theorem Evaluation — Extra Hard) — Zenkit Labs Verified Proofs

- **Upstream Benchmark**: https://github.com/frenzymath/FATE
- **Result**: **92 / 100** verified proofs (92.0% raw; **100.0%** of all 92 provable statements) + **8** machine-checked formalization-bug disproofs
- **Pinned Lean Toolchain(s)**: `v4.16.0`, `v4.19.0`
- **Total Verified LOC**: `110,008` (avg `1195.7` LOC/proof, max `11,438` LOC)
- **Verification Standard**: Tier-S+ Zero-Dispute (`0` errors, `0` `sorry`, `0` `maxHeartbeats`/`maxRecDepth` overrides, standard axioms ⊆ `{propext, Classical.choice, Quot.sound}`, official upstream static precheck + binary `.olean` kernel dual-module `ConstantInfo`/`Expr` equality against untouched upstream statements)

## Reproducible Verification

```bash
../scripts/verify_all.sh . /path/to/pinned_lean_workspace
```

## Formalization Bug Disproofs (8 Standalone Lean 4 Counterexamples)

Every counterexample below is machine-checked in Lean 4 with `0 sorry`, `0 warnings`, and standard axioms only:

| Problem ID | Toolchain | Standalone Disproof | Root Cause |
|---|---|---|---|
| `fate-x::13` | `v4.16.0` | [`fate_x_13_disproof.lean`](./bug_disproofs/fate_x_13_disproof.lean) | Quantifies over noncommutative [Ring R] with ¬ IsField R; Mathlib IsField requires mul_comm, so Quaternion ℝ satisfies all hypotheses (only non-unit is 0) yet 2^2 ≠ 2 |
| `fate-x::23` | `v4.16.0` | [`fate_x_23_disproof.lean`](./bug_disproofs/fate_x_23_disproof.lean) | Omits non-constant hypothesis (0 < f.natDegree); constant polynomial C (2 : ℤ) is irreducible with empty rootSet mod every prime p, giving limit 0 != 1 |
| `fate-x::60` | `v4.16.0` | [`fate_x_60_disproof.lean`](./bug_disproofs/fate_x_60_disproof.lean) | Used associatedPrimes R I instead of R/I, ringKrullDim (R/p) instead of height, and omitted I != ⊥; refuted at R = ℚ, I = ⊥ |
| `fate-x::74` | `v4.19.0` | [`fate_x_74_disproof.lean`](./bug_disproofs/fate_x_74_disproof.lean) | Quotient R / (I : y) of regular local ring R modulo colon ideal of a regular sequence need not be Gorenstein; Counterexample: R = Q[x,y,z,w]_{(x,y,z,w)}, rs = [x^2, y^2], y = xz + yw (verified in v4.19.0) |
| `fate-x::75` | `v4.19.0` | [`fate_x_75_disproof.lean`](./bug_disproofs/fate_x_75_disproof.lean) | HomogeneousLocalization.AtPrime only detects Cohen-Macaulayness of Proj(A), not the cone point A_+; refuted on 𝔽₂[y] ⊕ 𝔽₂·x (x²=xy=0, deg 1), where (A_p)₀ ≅ 𝔽₂ is a field at every prime p yet A_𝔪 has dim≥1 and depth 0 |
| `fate-x::77` | `v4.16.0` | [`fate_x_77_disproof.lean`](./bug_disproofs/fate_x_77_disproof.lean) | Omits [IsNoetherianRing R]; non-Noetherian rank-2 valuation domain {f ∈ ℚ[[X]] | f(0) ∈ ℤ_(2)} has only 3 primes total (⊥ < P1 < Q, height 2) yet finitely many intermediate primes |
| `fate-x::82` | `v4.16.0` | [`fate_x_82_disproof.lean`](./bug_disproofs/fate_x_82_disproof.lean) | Omits [IsNoetherianRing A]; square-zero extension Z_2 ⋉ (ℕ → F_2) satisfies all hypotheses (local, complete, dim 1, char 0, char 2 residue, ht(2)=1) yet is non-Noetherian and cannot be Module.Finite over a DVR |
| `fate-x::86` | `v4.16.0` | [`fate_x_86_disproof.lean`](./bug_disproofs/fate_x_86_disproof.lean) | Swapped MvPolynomial arguments: wrote MvPolynomial A (Fin 2) (polynomials over Fin 2 = ZMod 2 in variables A) instead of MvPolynomial (Fin 2) A; disproved at A = ℚ (dim ≥ 3 + 0 > 2 * 1) |
