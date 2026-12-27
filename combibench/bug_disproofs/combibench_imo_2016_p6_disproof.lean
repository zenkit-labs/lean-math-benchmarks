import Mathlib

open Function

-- Exact statement definitions from combibench::imo_2016_p6_statement.lean
structure FrogSystem (N : ℕ) where
  otherSegment (s : Fin N) : Fin (N - 1) ≃ {s' : Fin N // s ≠ s'}
  point : {p : Sym2 (Fin N) // ¬ p.IsDiag} → EuclideanSpace ℝ (Fin 2)
  mem_collinear {s t₀ t₁ t₂} : t₀ < t₁ → t₁ < t₂ → Sbtw ℝ
      (point ⟨s(s, otherSegment s t₀), by simpa using (otherSegment s t₀).2⟩)
      (point ⟨s(s, otherSegment s t₁), by simpa using (otherSegment s t₁).2⟩)
      (point ⟨s(s, otherSegment s t₂), by simpa using (otherSegment s t₂).2⟩)

def FrogSystem.GeoffsWish {N : ℕ} (F : FrogSystem N) : Prop :=
  ∀ t, Injective fun s ↦ s(s, F.otherSegment s t)

-- Counterexample for n = 4 (even):
-- All 6 intersection points lie on the single line y = 0, which satisfies
-- every axiom of FrogSystem 4 (including Sbtw along each segment) and GeoffsWish,
-- because FrogSystem omits non-collinearity / distinctness of lines.

private def otherFun : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 0
  | 2, 0 => 3 | 2, 1 => 1 | 2, 2 => 0
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1

private def invFun4 : Fin 4 → Fin 4 → Fin 3
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 0 => 0
  | 1, 2 => 0 | 1, 3 => 1 | 1, 0 => 2 | 1, 1 => 0
  | 2, 3 => 0 | 2, 1 => 1 | 2, 0 => 2 | 2, 2 => 0
  | 3, 0 => 0 | 3, 2 => 1 | 3, 1 => 2 | 3, 3 => 0

private def otherEquiv (s : Fin 4) : Fin 3 ≃ {s' : Fin 4 // s ≠ s'} where
  toFun t := ⟨otherFun s t, by fin_cases s <;> fin_cases t <;> decide⟩
  invFun x := invFun4 s x.1
  left_inv t := by fin_cases s <;> fin_cases t <;> decide
  right_inv x := by
    rcases x with ⟨s', hs'⟩
    ext
    fin_cases s <;> fin_cases s' <;> simp_all [otherFun, invFun4] <;> exact absurd rfl hs'

private def coordOnLine : Sym2 (Fin 4) → ℝ :=
  Sym2.lift ⟨fun a b =>
    match a.val, b.val with
    | 0, 1 | 1, 0 => 0
    | 0, 2 | 2, 0 => 1
    | 1, 3 | 3, 1 => 2
    | 1, 2 | 2, 1 => 3
    | 2, 3 | 3, 2 => 4
    | 0, 3 | 3, 0 => 5
    | _, _ => 0, by
    intro a b
    fin_cases a <;> fin_cases b <;> rfl⟩

private noncomputable def ptOnLine (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, 0]

private lemma sbtw_ptOnLine_of_lt {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Sbtw ℝ (ptOnLine a) (ptOnLine b) (ptOnLine c) := by
  refine ⟨⟨(b - a) / (c - a), ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [AffineMap.lineMap_apply_module, ptOnLine,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (1 - (b - a) / (c - a)) * a + (b - a) / (c - a) * c = b
      have hca : c - a ≠ 0 := by linarith
      field_simp [hca]
      ring
    · simp [AffineMap.lineMap_apply_module, ptOnLine]
  · intro h
    have h0 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0
    simp [ptOnLine] at h0
    linarith
  · intro h
    have h0 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0
    simp [ptOnLine] at h0
    linarith

private lemma sbtw_ptOnLine_of_gt {a b c : ℝ} (hab : b < a) (hbc : c < b) :
    Sbtw ℝ (ptOnLine a) (ptOnLine b) (ptOnLine c) :=
  (sbtw_ptOnLine_of_lt hbc hab).symm

private noncomputable def counterexampleFrogSystem : FrogSystem 4 where
  otherSegment := otherEquiv
  point p := ptOnLine (coordOnLine p.1)
  mem_collinear {s t₀ t₁ t₂} h01 h12 := by
    have h01' : t₀.val < t₁.val := h01
    have h12' : t₁.val < t₂.val := h12
    have ht0 : t₀ = 0 := Fin.ext (by change t₀.val = 0; omega)
    have ht1 : t₁ = 1 := Fin.ext (by change t₁.val = 1; omega)
    have ht2 : t₂ = 2 := Fin.ext (by change t₂.val = 2; omega)
    subst ht0; subst ht1; subst ht2
    fin_cases s
    · exact sbtw_ptOnLine_of_lt (by norm_num [otherEquiv, otherFun, coordOnLine])
        (by norm_num [otherEquiv, otherFun, coordOnLine])
    · exact sbtw_ptOnLine_of_gt (by norm_num [otherEquiv, otherFun, coordOnLine])
        (by norm_num [otherEquiv, otherFun, coordOnLine])
    · exact sbtw_ptOnLine_of_gt (by norm_num [otherEquiv, otherFun, coordOnLine])
        (by norm_num [otherEquiv, otherFun, coordOnLine])
    · exact sbtw_ptOnLine_of_gt (by norm_num [otherEquiv, otherFun, coordOnLine])
        (by norm_num [otherEquiv, otherFun, coordOnLine])

private lemma counterexample_geoffsWish : counterexampleFrogSystem.GeoffsWish := by
  intro t s₁ s₂ h
  fin_cases t <;> fin_cases s₁ <;> fin_cases s₂ <;>
    simp_all [counterexampleFrogSystem, otherEquiv, otherFun]

theorem imo_2016_p6_is_false :
    ¬ ((∀ n ≥ 2, Odd n → ∃ F : FrogSystem n, F.GeoffsWish) ∧
      ∀ n ≥ 2, Even n → ∀ F : FrogSystem n, ¬ F.GeoffsWish) := by
  rintro ⟨_, heven⟩
  exact heven 4 (by norm_num) ⟨2, rfl⟩ counterexampleFrogSystem counterexample_geoffsWish

#print axioms imo_2016_p6_is_false
