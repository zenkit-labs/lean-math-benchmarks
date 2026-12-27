# CombiBench — Zenkit Labs Verified Proofs

- **Upstream Benchmark**: https://github.com/MoonshotAI/CombiBench
- **Result**: **82 / 100** verified proofs (82.0% raw; **100.0%** of all 82 provable statements) + **18** machine-checked formalization-bug disproofs
- **Pinned Lean Toolchain(s)**: `v4.24.0`
- **Total Verified LOC**: `25,107` (avg `306.2` LOC/proof, max `1,596` LOC)
- **Verification Standard**: Tier-S+ Zero-Dispute (`0` errors, `0` `sorry`, `0` `maxHeartbeats`/`maxRecDepth` overrides, standard axioms ⊆ `{propext, Classical.choice, Quot.sound}`, official upstream static precheck + binary `.olean` kernel dual-module `ConstantInfo`/`Expr` equality against untouched upstream statements)

## Reproducible Verification

```bash
../scripts/verify_all.sh . /path/to/pinned_lean_workspace
```

## Formalization Bug Disproofs (18 Standalone Lean 4 Counterexamples)

Every counterexample below is machine-checked in Lean 4 with `0 sorry`, `0 warnings`, and standard axioms only:

| Problem ID | Toolchain | Standalone Disproof | Root Cause |
|---|---|---|---|
| `combibench::apmo_2023_p1` | `v4.24.0` | [`combibench_apmo_2023_p1_disproof.lean`](./bug_disproofs/combibench_apmo_2023_p1_disproof.lean) | touches_only_vertices is vacuously true for disjoint squares (missing (s1.occupy ∩ s2.occupy).Nonempty), forcing ncard >= n - 1 >= 4 != 2 for every n >= 5 |
| `combibench::brualdi_ch11_59` | `v4.24.0` | [`combibench_brualdi_ch11_59_disproof.lean`](./bug_disproofs/combibench_brualdi_ch11_59_disproof.lean) | Quantifies T1 T2 : SimpleGraph V on full V instead of disjoint vertex subgraphs; counterexample V = Fin 2, T = top, e = s(0,1). |
| `combibench::brualdi_ch12_34` | `v4.24.0` | [`combibench_brualdi_ch12_34_disproof.lean`](./bug_disproofs/combibench_brualdi_ch12_34_disproof.lean) | Omits [Nonempty V]; for V = Empty, G = bot has ¬G.Connected and ¬Gᶜ.Connected. |
| `combibench::brualdi_ch12_62` | `v4.24.0` | [`combibench_brualdi_ch12_62_disproof.lean`](./bug_disproofs/combibench_brualdi_ch12_62_disproof.lean) | Omits [Nonempty V] / |V| >= 3 and allows disconnected cycle unions in IsCycles; counterexample V = Empty or Fin 2 with G = bot. |
| `combibench::brualdi_ch13_10` | `v4.24.0` | [`combibench_brualdi_ch13_10_disproof.lean`](./bug_disproofs/combibench_brualdi_ch13_10_disproof.lean) | Digraph.Walk.nil requires self-loop G.Adj u u, contradicting irreflexive tournament hT.irrefl (also omits [Nonempty V] [Fintype V]). |
| `combibench::brualdi_ch13_6` | `v4.24.0` | [`combibench_brualdi_ch13_6_disproof.lean`](./bug_disproofs/combibench_brualdi_ch13_6_disproof.lean) | Digraph.Walk.nil requires self-loop G.Adj u u (false on V = Unit with empty Adj) + omits [Fintype V] and [Nonempty V]. |
| `combibench::brualdi_ch13_9` | `v4.24.0` | [`combibench_brualdi_ch13_9_disproof.lean`](./bug_disproofs/combibench_brualdi_ch13_9_disproof.lean) | Digraph.Walk.nil requires self-loop G.Adj u u, so no irreflexive tournament admits any walk; on V = PUnit the empty tournament is vacuously strongly connected, refuting the biconditional. |
| `combibench::brualdi_ch14_45` | `v4.24.0` | [`combibench_brualdi_ch14_45_disproof.lean`](./bug_disproofs/combibench_brualdi_ch14_45_disproof.lean) | Quantifies i ∈ Finset.Icc 1 n instead of Icc 1 (n-1); at n = 3, i = 3, (finRotate 3)^3 = 1 is not IsCycle. |
| `combibench::brualdi_ch4_35` | `v4.24.0` | [`combibench_brualdi_ch4_35_disproof.lean`](./bug_disproofs/combibench_brualdi_ch4_35_disproof.lean) | Uses reflexive (· ≤ ·) instead of strict (<) inside List.Lex; counterexample r=1, n=1, M=1, A 0 = univ. |
| `combibench::brualdi_ch5_26` | `v4.24.0` | [`combibench_brualdi_ch5_26_disproof.lean`](./bug_disproofs/combibench_brualdi_ch5_26_disproof.lean) | RHS = (1/2)*C(2n+1,n+1) - C(2n,n) is negative for all n >= 1; counterexample n=1, k=1 gives LHS=1 != -1/2=RHS. |
| `combibench::brualdi_ch5_51` | `v4.24.0` | [`combibench_brualdi_ch5_51_disproof.lean`](./bug_disproofs/combibench_brualdi_ch5_51_disproof.lean) | Omits [Fintype X]; counterexample X = Option ℤ with RelR = ≤ on some ℤ. |
| `combibench::bxmo_2017_p2` | `v4.24.0` | [`combibench_bxmo_2017_p2_disproof.lean`](./bug_disproofs/combibench_bxmo_2017_p2_disproof.lean) | aliceWins is declared as `partial def`, which Lean 4 compiles as a completely opaque kernel constant with zero definitional reduction/equational lemmas; formally proved unprovable in Lean kernel |
| `combibench::imo_2011_p2` | `v4.24.0` | [`combibench_imo_2011_p2_disproof.lean`](./bug_disproofs/combibench_imo_2011_p2_disproof.lean) | Omits 2 <= l.length (l = [] vacuously satisfies Triplewise non-collinear while IsWindmillProcess requires f 0 in empty set) AND uses toIocMod (2*pi) instead of pi (rotating a ray rather than a line, trapping 4-point triangle+interior configs in a 3-cycle) |
| `combibench::imo_2012_p3` | `v4.24.0` | [`combibench_imo_2012_p3_disproof.lean`](./bug_disproofs/combibench_imo_2012_p3_disproof.lean) | BobStrategy.IsWinning allows Bob to change his guess at every timestep t instead of committing to a single terminal guess; cheatBob guesses {t} at step t and wins for every k and every n >= 1, falsifying Part (b) |
| `combibench::imo_2014_p6` | `v4.24.0` | [`combibench_imo_2014_p6_disproof.lean`](./bug_disproofs/combibench_imo_2014_p6_disproof.lean) | finite_regions does not require maximal open connected component, so singleton {(0,0)} satisfies finite_regions for every finite set of lines |
| `combibench::imo_2016_p6` | `v4.24.0` | [`combibench_imo_2016_p6_disproof.lean`](./bug_disproofs/combibench_imo_2016_p6_disproof.lean) | FrogSystem omits non-collinearity of distinct segments (only requires Sbtw along each individual segment), admitting an explicit collinear n=4 counterexample satisfying GeoffsWish |
| `combibench::imo_2018_p4` | `v4.24.0` | [`combibench_imo_2018_p4_disproof.lean`](./bug_disproofs/combibench_imo_2018_p4_disproof.lean) | BenStrategy returns Option without requiring some when legal moves exist; bNone := fun _ => none halts game after turn 1, falsifying k >= 2 (incl. true answer 100) for every AmyStrategy |
| `combibench::imo_2021_p5` | `v4.24.0` | [`combibench_imo_2021_p5_disproof.lean`](./bug_disproofs/combibench_imo_2021_p5_disproof.lean) | Formalized conclusion compares adjacent hole indices h +/- 1 (mod 2021) instead of walnut labels performMoves originalOrder k (h +/- 1); refuted at originalOrder = (finRotate 2021).symm |
