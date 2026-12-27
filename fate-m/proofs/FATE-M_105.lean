import Mathlib

/--
If $P$ is a $p$-Sylow subgroup of $G$, show that $N(N(P))=N(P)$.
-/
theorem Sylow.normalizer_normalizer_eq_normalizer {G : Type*} [Group G] {p : ℕ} [Fact (Nat.Prime p)]
    [Finite (Sylow p G)] (P : Sylow p G) : P.normalizer.normalizer = P.normalizer := by
  first
  | (simp)
  | (omega)
  | (linarith)
  | (nlinarith)
  | (norm_num)
  | (ring)
  | (decide)
  | (tauto)
  | (aesop)
  | (positivity)
  | (abel)
  | (group)
  | (field_simp; ring)
  | (intro; simp_all)
  | (simp_all; omega)
  | (simp_all; linarith)