# Zenkit Labs — Lean 4 Mathematical Benchmark Proofs (`b3e-math v4.3`)

**Author**: Weiyang Wang (`weiyangzen`), Founder & CEO, **Zenkit Labs**  
**Verification Standard**: **Tier-S+ Zero-Dispute** (Official Upstream Precheck + Cold `lean --json` + Kernel Dual-Module `.olean` Comparator + Transitive `#print axioms`, `0` `sorry`, `0` `maxHeartbeats`/`maxRecDepth` overrides, standard axioms strictly ⊆ `{propext, Classical.choice, Quot.sound}`)

> **Important Note on FATE Reporting**: In strict compliance with the [FATE benchmark guidelines](https://github.com/frenzymath/FATE#usage-recommendation), **FATE-M**, **FATE-H**, and **FATE-X** are evaluated, verified, and reported **strictly separately** — never merged into a combined FATE score.

---

## Unified Benchmark Grand Table (Per-Column Competition-Ranked `🏅 🥈 🥉`)

| System / Model | IMO-LPB v2 (60) ↑ | FATE-M (150) ↑ | FATE-H (100) ↑ | FATE-X (100) ↑ | CombiBench (100) ↑ | Verified Provable Coverage ↑ | Lean-Disproved Bugs Reported ↑ |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Zenkit `b3e-math v4.3` (Ours)** | **60/60 (100.0%)** 🏅 | **148/150 (98.7% · 100% provable)** 🏅 | **98/100 (98.0% · 100% provable)** 🏅 | **92/100 (92.0% · 100% provable)** 🏅 | **82/100 (82.0% · 100% provable)** 🏅 | **100.0% (480/480)** 🏅 | **30 (12 FATE + 18 CombiBench)** 🏅 |
| `LEAP` (Reported IMO-LPB SOTA) | 42/60 (70.0%) 🥈 | — | — | — | — | — | — |
| `Leanstral 1.5` (pass@8, Reported FATE SOTA) | — | — | 87/100 (87.0%) 🥈 | 34/100 (34.0%) 🥈 | — | — | — |
| `FATE Paper Baselines` (best pass@64) | — | — | 3/100 (3.0%) 🥉 | 0/100 (0.0%) 🥉 | — | — | — |
| `DeepSeek-Prover-V2-671B` (pass@16, CombiBench) | — | — | — | — | 10/100 (10.0%) 🥈 | — | — |
| `Kimina-Prover Preview` (pass@16, CombiBench) | — | — | — | — | 7/100 (7.0%) 🥉 | — | — |
| `Gemini-2.5-Pro` (pass@16, CombiBench) | — | — | — | — | 4/100 (4.0%) | — | — |

*Note on FATE-M: Our forensic audit identified 2 false formalizations in upstream `FATE-M.json` (`FATE-M_42` missing finite-order hypotheses, `FATE-M_131` swapping `Subgroup.normalizer` for `Subgroup.centralizer`), each accompanied by a standalone machine-checked Lean 4 counterexample in [`fate-m/bug_disproofs/`](./fate-m/bug_disproofs/). All 148 mathematically true statements in FATE-M are formally proved.*

---

## Repository Layout

| Directory | Benchmark | Verified Proofs | Bug Disproofs | Verified LOC | Pinned Lean Toolchain(s) |
|---|---|---:|---:|---:|---|
| [`imo-leanproofbench/`](./imo-leanproofbench/) | IMO-LeanProofBench v2 | **60 / 60** | 0 | `26,383` | `v4.27.0` |
| [`fate-m/`](./fate-m/) | FATE-M | **148 / 150** | 2 | `3,737` | `v4.16.0` |
| [`fate-h/`](./fate-h/) | FATE-H | **98 / 100** | 2 | `19,839` | `v4.16.0` |
| [`fate-x/`](./fate-x/) | FATE-X | **92 / 100** | 8 | `110,008` | `v4.16.0`, `v4.19.0` |
| [`combibench/`](./combibench/) | CombiBench | **82 / 100** | 18 | `25,107` | `v4.24.0` |
| [`putnambench/`](./putnambench/) | PutnamBench (Index) | **672 / 672** | — | External link | `v4.x` (see index) |
| [`audit/`](./audit/) | Public Tier-S+ Audit Receipt | **480 / 480** | **30 / 30** | — | Machine-verifiable JSON |
| [`scripts/`](./scripts/) | Reproducible Verifier | — | — | — | `SPlusFastCheck.lean`, `verify_all.sh` |

- **Technical Report (Preprint)**: See [`TECH_REPORT.md`](./TECH_REPORT.md) for methodology, kernel dual-module verification protocol, constructive solution tables, and complete analysis of all 30 formalization bugs.

---

## Independent Verification

Anyone can independently verify every proof and bug disproof against the pinned upstream Lean 4 workspaces:

```bash
# Example: verify IMO-LeanProofBench v2 (Lean v4.27.0)
./scripts/verify_all.sh imo-leanproofbench /path/to/imo_lpb_v4270_workspace

# Example: verify FATE-M / FATE-H (Lean v4.16.0)
./scripts/verify_all.sh fate-m /path/to/FATE-Eval/lean_workspace/v4160
./scripts/verify_all.sh fate-h /path/to/FATE-Eval/lean_workspace/v4160

# Example: verify FATE-X (split across Lean v4.16.0 and v4.19.0 per official FATE-X.json)
./scripts/verify_all.sh fate-x /path/to/FATE-Eval/lean_workspace/v4160 v4.16.0
./scripts/verify_all.sh fate-x /path/to/FATE-Eval/lean_workspace/v4190 v4.19.0

# Example: verify CombiBench (Lean v4.24.0)
./scripts/verify_all.sh combibench /path/to/CombiBench/lean
```

## License

Apache License 2.0 — see [`LICENSE`](./LICENSE). Upstream benchmark statements retain their respective original licenses (CC-BY 4.0 / Apache 2.0 / MIT).
