# IMO-LeanProofBench (v2) — Zenkit Labs Verified Proofs

- **Upstream Benchmark**: https://github.com/google-deepmind/superhuman/tree/main/imobench
- **Result**: **60 / 60** verified proofs (100.0% raw; **100.0%** of all 60 provable statements) + **0** machine-checked formalization-bug disproofs
- **Pinned Lean Toolchain(s)**: `v4.27.0`
- **Total Verified LOC**: `26,383` (avg `439.7` LOC/proof, max `1,880` LOC)
- **Verification Standard**: Tier-S+ Zero-Dispute (`0` errors, `0` `sorry`, `0` `maxHeartbeats`/`maxRecDepth` overrides, standard axioms ⊆ `{propext, Classical.choice, Quot.sound}`, official upstream static precheck + binary `.olean` kernel dual-module `ConstantInfo`/`Expr` equality against untouched upstream statements)

## Reproducible Verification

```bash
../scripts/verify_all.sh . /path/to/pinned_lean_workspace
```
