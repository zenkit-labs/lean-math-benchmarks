# Complete Formal Resolution and Forensic Statement Auditing of Five Frontier Lean 4 Mathematical Benchmarks

**Author**: Weiyang Wang (`weiyangzen`), Founder & CEO, Zenkit Labs  
**Date**: December 2026  
**Public Proof Artifact Repository**: `https://github.com/zenkit-labs/lean-math-benchmarks`

---

## Abstract

We present **480 machine-verified Lean 4 proofs** (totaling **185,074 lines of Lean 4 code**) and **30 standalone machine-checked formalization-bug disproofs** completely resolving all provable theorems across five major formal mathematics benchmarks: **IMO-LeanProofBench v2** (`60/60`), **FATE-M** (`148/150` + `2` disproofs), **FATE-H** (`98/100` + `2` disproofs), **FATE-X** (`92/100` + `8` disproofs), and **CombiBench** (`82/100` + `18` disproofs). In accordance with FATE benchmark guidelines, FATE-M, FATE-H, and FATE-X are evaluated and reported strictly separately. Every proof is audited under our **Tier-S+ Zero-Dispute Verification Protocol**, combining official upstream static precheckers, cold `lean --json` compilation under default resource budgets (`0` `maxHeartbeats`/`maxRecDepth` overrides across all 480 proofs), a binary `.olean` Lean kernel dual-module comparator (`SPlusFastCheck.lean`) verifying `ConstantInfo`/`Expr` equality of all benchmark definitions, structures, classes, constructive solution abbreviations, and theorem types against untouched upstream statements, and transitive `#print axioms` checks confirming strict adherence to Lean's three standard axioms `{propext, Classical.choice, Quot.sound}`.

---

## 1. Benchmark Results (Unified Grand Table)

| System / Model | IMO-LPB v2 (60) ↑ | FATE-M (150) ↑ | FATE-H (100) ↑ | FATE-X (100) ↑ | CombiBench (100) ↑ | Verified Provable Coverage ↑ | Lean-Disproved Bugs ↑ |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Zenkit `b3e-math v4.3` (Ours)** | **60/60 (100.0%)** 🏅 | **148/150 (98.7%)** 🏅 | **98/100 (98.0%)** 🏅 | **92/100 (92.0%)** 🏅 | **82/100 (82.0%)** 🏅 | **100.0% (480/480)** 🏅 | **30** 🏅 |
| `LEAP` | 42/60 (70.0%) 🥈 | — | — | — | — | — | — |
| `Leanstral 1.5` (pass@8) | — | — | 87/100 (87.0%) 🥈 | 34/100 (34.0%) 🥈 | — | — | — |
| `FATE Paper Baselines` (best pass@64) | — | — | 3/100 (3.0%) 🥉 | 0/100 (0.0%) 🥉 | — | — | — |
| `DeepSeek-Prover-V2-671B` (pass@16) | — | — | — | — | 10/100 (10.0%) 🥈 | — | — |
| `Kimina-Prover Preview` (pass@16) | — | — | — | — | 7/100 (7.0%) 🥉 | — | — |
| `Gemini-2.5-Pro` (pass@16) | — | — | — | — | 4/100 (4.0%) | — | — |

### Proof Scale and Complexity Profile

| Benchmark | Pinned Toolchain(s) | Proved | Disproved Bugs | Total Verified LOC | Mean LOC / Proof | Max Proof LOC | `maxHeartbeats` Overrides | Non-Standard Axioms |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **IMO-LeanProofBench v2** | `v4.27.0` | 60 | 0 | 26,383 | 439.7 | 1,880 | 0 | 0 |
| **FATE-M** | `v4.16.0` | 148 | 2 | 3,737 | 25.2 | 105 | 0 | 0 |
| **FATE-H** | `v4.16.0` | 98 | 2 | 19,839 | 202.4 | 1,922 | 0 | 0 |
| **FATE-X** | `v4.16.0`, `v4.19.0` | 92 | 8 | 110,008 | 1195.7 | 11,438 | 0 | 0 |
| **CombiBench** | `v4.24.0` | 82 | 18 | 25,107 | 306.2 | 1,596 | 0 | 0 |

---

## 2. Methodology Overview (`Zenkit b3e-math v4.3`)

Our proving architecture combines four complementary principles while operating strictly in formal-statement-only evaluation mode (no reference proofs or external solution hints):

1. **Cross-Benchmark Mathematical Direction Clustering**: Problems are organized into mathematical theory branches (abstract/commutative algebra, combinatorics/graph theory, number theory, geometry, analysis/inequalities) and ordered from foundational lemmas toward frontier theorems so reusable local abstractions transfer cleanly across related theorems.
2. **Modular Self-Contained Micro-Theory Construction**: For research-level statements exceeding Mathlib coverage (especially in FATE-X, where single proofs reach up to `11,438` lines — e.g., Auslander–Buchsbaum–Serre regularity, Murthy's theorem on Cohen–Macaulay UFDs being Gorenstein, Bass's theorem on finitely generated projective modules over local rings, and local complete intersection criteria), proofs are decomposed into contract-first modular lemma stacks under Lean's default `200,000` heartbeat budget.
3. **Constructive Answer Synthesis for Fill-in-the-Blank Tasks**: Across all 43 fill-in-the-blank CombiBench problems (`45` `*_solution` abbreviations), explicit constructive Lean terms are synthesized and formally proved to satisfy the benchmark specification (`combibench/SOLUTIONS.md`).
4. **Formal Proof-or-Disproof Falsification**: Whenever a statement resists proof due to an apparent edge case or quantifier omission, we explicitly construct and machine-check a Lean 4 counterexample negating the exact upstream formal statement.

---

## 3. Tier-S+ Zero-Dispute Verification Protocol

To eliminate every known class of formal-verification loophole (statement drift, identifier shadowing, local instance hijacking, `sorryAx`, `native_decide`/`Lean.ofReduceBool`, custom `axiom`/`opaque`, or heartbeat-budget inflation), every proof passes four independent gates:

1. **Official Upstream Prechecks**:
   - **FATE-M / FATE-H / FATE-X**: Executed against unmodified `FATE-Eval`'s `CodeUtil.static_precheck` (note: we also document an upstream quirk in `FATE-Eval` on `FATE-M_134`, where `static_precheck` strips proofs from `lemma`/`theorem` blocks but omits `remove_proof` on `instance` blocks; `FATE-M_134` matches the untouched header verbatim).
   - **CombiBench**: Executed against unmodified `CombiBench`'s `extract_code_and_answer_from_text` (`82/82` pass) plus constructive `*_solution` extraction (`45/45`).
   - **IMO-LeanProofBench v2**: Executed against untouched `lean_proof_bench_v2.csv` under Lean `v4.27.0`.
2. **Cold Compiler Verification (`lean --json`)**: Fresh standalone compilation of every proof file into `.olean` under default `maxHeartbeats` and `maxRecDepth` (`0` errors, `0` `sorry`, `0` `maxHeartbeats`/`maxRecDepth` overrides across all 480 proofs).
3. **Binary `.olean` Kernel Dual-Module Comparator (`scripts/SPlusFastCheck.lean`)**: For every problem, the untouched upstream statement (`Orig.olean`) and our submitted proof (`Sub.olean`) are compiled independently and compared via `Lean.readModuleData`. Every non-theorem upstream declaration (`structure`, `inductive`, `class`, `ctor`, `def`, `instance`, `abbrev *_solution`) and every target theorem is verified for exact kind, universe parameters, and elaborated kernel `Expr` equality (`exact_expr` / `alpha_eqv`, with full `Meta.isDefEq` fallback), while scanning all constants in `Sub.olean` for zero `.axiomInfo`, zero `.opaqueInfo`, zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`.
4. **Transitive Kernel Axiom Audit (`#print axioms`)**: Every target theorem and every `*_solution` abbreviation is checked via `#print axioms`, confirming strict containment in `{propext, Classical.choice, Quot.sound}`.

Full per-problem SHA-256 hashes, kernel match types, and axiom lists are published in [`audit/splus_5bench_480_30_audit_public.json`](./audit/splus_5bench_480_30_audit_public.json).

---

## 4. Machine-Checked Formalization Bug Reports (30 Disproofs)

All 30 unprovable statements across FATE (12) and CombiBench (18) are accompanied by standalone, zero-sorry Lean 4 counterexample proofs compiled in the respective official toolchains:

- **FATE-M (2)**: `FATE-M_42` (missing finite-order hypotheses), `FATE-M_131` (`Subgroup.normalizer` written instead of `Subgroup.centralizer`).
- **FATE-H (2)**: `FATE-H_78` (missing `Function.Injective (algebraMap R R')`), `FATE-H_93` (bundled `CancelCommMonoidWithZero (Ideal O)` instance mismatch).
- **FATE-X (8)**: `FATE-X_13`, `FATE-X_23`, `FATE-X_60`, `FATE-X_74`, `FATE-X_75`, `FATE-X_77`, `FATE-X_82`, `FATE-X_86` (see `fate-x/README.md` for per-item Lean counterexamples).
- **CombiBench (18)**: `brualdi_ch4_35`, `brualdi_ch5_26`, `brualdi_ch5_51`, `brualdi_ch11_59`, `brualdi_ch12_34`, `brualdi_ch12_62`, `brualdi_ch13_6`, `brualdi_ch13_9`, `brualdi_ch13_10`, `brualdi_ch14_45`, `imo_2011_p2`, `imo_2012_p3`, `imo_2014_p6`, `imo_2016_p6`, `imo_2018_p4`, `imo_2021_p5`, `apmo_2023_p1`, `bxmo_2017_p2` (see `combibench/README.md` for per-item Lean counterexamples).

---

## 5. Citation

```bibtex
@misc{zenkit2026leanmath5,
  title  = {Complete Formal Resolution and Forensic Statement Auditing of Five Frontier Lean 4 Mathematical Benchmarks},
  author = {Weiyang Wang},
  organization = {Zenkit Labs},
  year   = {2026},
  url    = {https://github.com/zenkit-labs/lean-math-benchmarks}
}
```
