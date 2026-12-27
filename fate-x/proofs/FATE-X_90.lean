import Mathlib

namespace FateX90

open MvPolynomial

/-! ### Part 1: Helper lemmas for `MvPolynomial` homogeneity and `Fin 3` -/

lemma degree_eq_sum {σ : Type*} (α : σ →₀ ℕ) : α.degree = α.sum (fun _ e => e) := rfl

lemma degree_add_eq {σ : Type*} (α β : σ →₀ ℕ) : (α + β).degree = α.degree + β.degree := by
  simp only [degree_eq_sum]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma fin3_degree (α : Fin 3 →₀ ℕ) : α.degree = α 0 + α 1 + α 2 := by
  rw [degree_eq_sum, Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => rfl),
    Fin.sum_univ_three]

lemma degree_eq_weight_one {σ : Type*} (α : σ →₀ ℕ) :
    α.degree = (Finsupp.weight (1 : σ → ℕ)) α := by
  simp [degree_eq_sum, Finsupp.weight_apply, Finsupp.sum]

lemma isHomogeneous_coeff_support {σ R : Type*} [CommSemiring R] {d : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous d) {α : σ →₀ ℕ} (hα : α ∈ p.support) :
    α.degree = d := by
  rw [degree_eq_weight_one]
  exact hp (mem_support_iff.mp hα)

lemma homogeneousComponent_eq_self_of_isHomogeneous {σ R : Type*} [CommSemiring R] {d : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) :
    homogeneousComponent d p = p := by
  ext α
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    exact h (isHomogeneous_coeff_support hp (mem_support_iff.mpr hne))

lemma homogeneousComponent_eq_zero_of_isHomogeneous {σ R : Type*} [CommSemiring R] {d n : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) (hn : n ≠ d) :
    homogeneousComponent n p = 0 := by
  ext α
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · by_contra hne
    have hdeg := isHomogeneous_coeff_support hp (mem_support_iff.mpr hne)
    exact hn (h.symm.trans hdeg)
  · rfl

lemma homogeneousComponent_mul_eq {σ R : Type*} [CommSemiring R] (n : ℕ)
    (p q : MvPolynomial σ R) :
    homogeneousComponent n (p * q) =
      ∑ x ∈ Finset.antidiagonal n, homogeneousComponent x.1 p * homogeneousComponent x.2 q := by
  classical
  ext α
  rw [coeff_homogeneousComponent]
  conv_rhs => rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  rw [coeff_mul]
  simp_rw [coeff_mul, coeff_homogeneousComponent]
  split_ifs with hα
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_antidiagonal] at hy
    have hdeg : y.1.degree + y.2.degree = n := by
      rw [← hα, ← hy, degree_add_eq]
    rw [Finset.sum_eq_single (y.1.degree, y.2.degree)]
    · rw [if_pos rfl, if_pos rfl]
    · intro x _ hne
      rcases x with ⟨a, b⟩
      by_cases ha : y.1.degree = a
      · have hb : y.2.degree ≠ b := fun hb => hne (Prod.ext ha.symm hb.symm)
        rw [if_pos ha, if_neg hb, mul_zero]
      · rw [if_neg ha, zero_mul]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_antidiagonal]
      exact hdeg
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.mem_antidiagonal] at hy
    by_cases h1 : y.1.degree = x.1
    · by_cases h2 : y.2.degree = x.2
      · exfalso; apply hα
        rw [← hy, degree_add_eq, h1, h2, hx]
      · rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-! ### Part 2: Nodal Cubic Theorem over an arbitrary field `F` with 9 non-torsion parameters `u` -/

section NodalCubic

variable {F : Type} [Field F]

/-- The 9 points `P_j = (u_j^2, u_j, u_j^3 + 1)` on the nodal cubic `X^3 + Y^3 - X Y Z = 0`. -/
def pt (u : Fin 9 → F) (j : Fin 9) : Fin 3 → F :=
  ![u j ^ 2, u j, u j ^ 3 + 1]

/-- The `3 × 3` matrix with columns `P_a, P_b, P_c`. -/
def ptMat (u : Fin 9 → F) (a b c : Fin 9) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun r q => pt u (![a, b, c] q) r

lemma ptMat_det (u : Fin 9 → F) (a b c : Fin 9) :
    (ptMat u a b c).det =
      -(1 + u a * u b * u c) * (u b - u a) * (u c - u a) * (u c - u b) := by
  rw [Matrix.det_fin_three]
  simp only [ptMat, Matrix.of_apply, pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The nodal cubic `F = Z_0^3 + Z_1^3 - Z_0 * Z_1 * Z_2`. -/
noncomputable def cubicF (F : Type) [Field F] : MvPolynomial (Fin 3) F :=
  X 0 ^ 3 + X 1 ^ 3 - X 0 * X 1 * X 2

lemma cubicF_isHomogeneous (F : Type) [Field F] : (cubicF F).IsHomogeneous 3 := by
  unfold cubicF
  have h0 : ((X 0 : MvPolynomial (Fin 3) F) ^ 3).IsHomogeneous 3 := by
    simpa using (isHomogeneous_X F (0 : Fin 3)).pow 3
  have h1 : ((X 1 : MvPolynomial (Fin 3) F) ^ 3).IsHomogeneous 3 := by
    simpa using (isHomogeneous_X F (1 : Fin 3)).pow 3
  have h2 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) F).IsHomogeneous 3 := by
    simpa using ((isHomogeneous_X F (0 : Fin 3)).mul
      (isHomogeneous_X F (1 : Fin 3))).mul (isHomogeneous_X F (2 : Fin 3))
  exact (h0.add h1).sub h2

/-- Shift polynomial `g(P_j + U)` in `F[U_0, U_1, U_2]`. -/
noncomputable def shiftPoly (u : Fin 9 → F) (j : Fin 9) :
    MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 3) F :=
  aeval (fun i : Fin 3 => C (pt u j i) + X i)

/-- Vanishing to order at least `t` at `P_j`. -/
def VanishesOrder (u : Fin 9 → F) (j : Fin 9) (t : ℕ) (g : MvPolynomial (Fin 3) F) : Prop :=
  ∀ α : Fin 3 →₀ ℕ, α.degree < t → (shiftPoly u j g).coeff α = 0

lemma vanishesOrder_zero (u : Fin 9 → F) (j : Fin 9) (g : MvPolynomial (Fin 3) F) :
    VanishesOrder u j 0 g := by
  intro α hα; omega

lemma vanishesOrder_mono {u : Fin 9 → F} {j : Fin 9} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {g : MvPolynomial (Fin 3) F} (hg : VanishesOrder u j t₂ g) :
    VanishesOrder u j t₁ g :=
  fun α hα => hg α (lt_of_lt_of_le hα ht)

lemma vanishesOrder_add {u : Fin 9 → F} {j : Fin 9} {t : ℕ} {g₁ g₂ : MvPolynomial (Fin 3) F}
    (h₁ : VanishesOrder u j t g₁) (h₂ : VanishesOrder u j t g₂) :
    VanishesOrder u j t (g₁ + g₂) := by
  intro α hα
  rw [map_add, coeff_add, h₁ α hα, h₂ α hα, add_zero]

lemma vanishesOrder_smul {u : Fin 9 → F} {j : Fin 9} {t : ℕ} (c : F) {g : MvPolynomial (Fin 3) F}
    (hg : VanishesOrder u j t g) :
    VanishesOrder u j t (c • g) := by
  intro α hα
  rw [map_smul, coeff_smul, hg α hα, smul_zero]

lemma vanishesOrder_mul {u : Fin 9 → F} {j : Fin 9} {t₁ t₂ : ℕ} {g₁ g₂ : MvPolynomial (Fin 3) F}
    (h₁ : VanishesOrder u j t₁ g₁) (h₂ : VanishesOrder u j t₂ g₂) :
    VanishesOrder u j (t₁ + t₂) (g₁ * g₂) := by
  intro α hα
  rw [map_mul, coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  have hsum : x.1.degree + x.2.degree = α.degree := by
    rw [← hx, degree_add_eq]
  by_cases hlt : x.1.degree < t₁
  · rw [h₁ x.1 hlt, zero_mul]
  · have hlt2 : x.2.degree < t₂ := by omega
    rw [h₂ x.2 hlt2, mul_zero]

lemma vanishesOrder_iff_homogeneousComponent (u : Fin 9 → F) (j : Fin 9) (t : ℕ)
    (g : MvPolynomial (Fin 3) F) :
    VanishesOrder u j t g ↔ ∀ e < t, homogeneousComponent e (shiftPoly u j g) = 0 := by
  constructor
  · intro hg e he
    ext α
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with h
    · exact hg α (h.symm ▸ he)
    · rfl
  · intro hg α hα
    have h := congr_arg (fun p => p.coeff α) (hg α.degree hα)
    dsimp only at h
    rw [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at h
    exact h

lemma shiftPoly_cubicF_deg0 (u : Fin 9 → F) (j : Fin 9) :
    homogeneousComponent 0 (shiftPoly u j (cubicF F)) = 0 := by
  ext α
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with hα
  · have hα0 : α = 0 := by
      rw [fin3_degree] at hα
      ext i; fin_cases i <;> simp <;> omega
    subst hα0
    have hev : (shiftPoly u j (cubicF F)).coeff 0 = eval 0 (shiftPoly u j (cubicF F)) := by
      rw [← constantCoeff_eq, eval_zero]
    rw [hev]
    simp [shiftPoly, cubicF, pt, aeval_def, eval₂_eq', eval_X, eval_C]
    ring
  · rfl

lemma shiftPoly_cubicF_deg1_ne_zero (u : Fin 9 → F) (j : Fin 9) (huj : u j ≠ 0) :
    homogeneousComponent 1 (shiftPoly u j (cubicF F)) ≠ 0 := by
  intro h
  have hc := congr_arg (fun p => p.coeff (Finsupp.single 2 1)) h
  dsimp only at hc
  rw [coeff_homogeneousComponent, if_pos (by simp [fin3_degree]), coeff_zero] at hc
  let ev2 : MvPolynomial (Fin 3) F →ₐ[F] Polynomial F :=
    aeval (![0, 0, Polynomial.X] : Fin 3 → Polynomial F)
  have hcoeff_eq : ∀ p : MvPolynomial (Fin 3) F,
      p.coeff (Finsupp.single 2 1) = (ev2 p).coeff 1 := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      simp only [ev2, aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
      rw [coeff_monomial]
      have hprod : m.prod (fun i e => (![0, 0, Polynomial.X] : Fin 3 → Polynomial F) i ^ e) =
          if m 0 = 0 ∧ m 1 = 0 then Polynomial.X ^ m 2 else 0 := by
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        by_cases h0 : m 0 = 0 <;> by_cases h1 : m 1 = 0 <;> simp [h0, h1]
      rw [hprod]
      by_cases h01 : m 0 = 0 ∧ m 1 = 0
      · rw [if_pos h01, Polynomial.coeff_X_pow]
        by_cases hm2 : 1 = m 2
        · rw [if_pos hm2, mul_one]
          have hmeq : m = Finsupp.single 2 1 := by
            ext i; fin_cases i <;> simp [h01.1, h01.2, ← hm2]
          rw [if_pos hmeq]
        · rw [if_neg hm2, mul_zero]
          have hne : m ≠ Finsupp.single 2 1 := by
            intro h; apply hm2; subst h; simp
          rw [if_neg hne]
      · rw [if_neg h01, Polynomial.coeff_zero, mul_zero]
        have hne : m ≠ Finsupp.single 2 1 := by
          intro h; apply h01; subst h; simp
        rw [if_neg hne]
    | add p q hp hq =>
      simp [map_add, coeff_add, hp, hq]
  have hval : (shiftPoly u j (cubicF F)).coeff (Finsupp.single 2 1) = -(u j ^ 3) := by
    rw [hcoeff_eq]
    have hcomp : ev2 (shiftPoly u j (cubicF F)) =
        Polynomial.C (u j ^ 2) ^ 3 + Polynomial.C (u j) ^ 3 -
        Polynomial.C (u j ^ 2) * Polynomial.C (u j) *
          (Polynomial.C (u j ^ 3 + 1) + Polynomial.X) := by
      have h1 : ev2.comp (shiftPoly u j) =
          aeval (![Polynomial.C (u j ^ 2), Polynomial.C (u j),
            Polynomial.C (u j ^ 3 + 1) + Polynomial.X] : Fin 3 → Polynomial F) := by
        ext i; fin_cases i <;> simp [ev2, shiftPoly, pt]
      have h2 := AlgHom.congr_fun h1 (cubicF F)
      change ev2 (shiftPoly u j (cubicF F)) = _ at h2
      rw [h2]
      simp [cubicF]
    rw [hcomp]
    have h1 : Polynomial.C (u j ^ 2) ^ 3 + Polynomial.C (u j) ^ 3 -
        Polynomial.C (u j ^ 2) * Polynomial.C (u j) * Polynomial.C (u j ^ 3 + 1) = 0 := by
      simp only [← Polynomial.C_pow, ← Polynomial.C_add, ← Polynomial.C_mul, ← Polynomial.C_sub]
      have h0 : (u j ^ 2) ^ 3 + u j ^ 3 - u j ^ 2 * u j * (u j ^ 3 + 1) = 0 := by ring
      rw [h0, map_zero]
    have h2 : Polynomial.C (u j ^ 2) * Polynomial.C (u j) = Polynomial.C (u j ^ 3) := by
      rw [← Polynomial.C_mul]; congr 1; ring
    have hsimp : Polynomial.C (u j ^ 2) ^ 3 + Polynomial.C (u j) ^ 3 -
        Polynomial.C (u j ^ 2) * Polynomial.C (u j) *
          (Polynomial.C (u j ^ 3 + 1) + Polynomial.X) =
        Polynomial.C (-(u j ^ 3)) * Polynomial.X := by
      calc Polynomial.C (u j ^ 2) ^ 3 + Polynomial.C (u j) ^ 3 -
              Polynomial.C (u j ^ 2) * Polynomial.C (u j) *
                (Polynomial.C (u j ^ 3 + 1) + Polynomial.X)
          = (Polynomial.C (u j ^ 2) ^ 3 + Polynomial.C (u j) ^ 3 -
              Polynomial.C (u j ^ 2) * Polynomial.C (u j) * Polynomial.C (u j ^ 3 + 1)) -
              Polynomial.C (u j ^ 2) * Polynomial.C (u j) * Polynomial.X := by ring
        _ = -(Polynomial.C (u j ^ 3) * Polynomial.X) := by rw [h1, h2, zero_sub]
        _ = Polynomial.C (-(u j ^ 3)) * Polynomial.X := by rw [Polynomial.C_neg, neg_mul]
    rw [hsimp, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  rw [hval] at hc
  exact neg_ne_zero.mpr (pow_ne_zero 3 huj) hc

lemma cubicF_ne_zero (F : Type) [Field F] : cubicF F ≠ 0 := by
  intro h0
  have := congr_arg (fun p => p.coeff (Finsupp.single 0 3)) h0
  dsimp only at this
  have hc : (cubicF F).coeff (Finsupp.single 0 3) = 1 := by
    have hev : ∀ p : MvPolynomial (Fin 3) F,
        p.coeff (Finsupp.single 0 3) =
        (aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial F) p).coeff 3 := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | monomial m c =>
        simp only [aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
        rw [coeff_monomial]
        have hprod : m.prod (fun i e => (![Polynomial.X, 0, 0] : Fin 3 → Polynomial F) i ^ e) =
            if m 1 = 0 ∧ m 2 = 0 then Polynomial.X ^ m 0 else 0 := by
          rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          by_cases h1 : m 1 = 0 <;> by_cases h2 : m 2 = 0 <;> simp [h1, h2]
        rw [hprod]
        by_cases h12 : m 1 = 0 ∧ m 2 = 0
        · rw [if_pos h12, Polynomial.coeff_X_pow]
          by_cases hm0 : 3 = m 0
          · rw [if_pos hm0, mul_one]
            have hmeq : m = Finsupp.single 0 3 := by
              ext i; fin_cases i <;> simp [h12.1, h12.2, ← hm0]
            rw [if_pos hmeq]
          · rw [if_neg hm0, mul_zero]
            have hne : m ≠ Finsupp.single 0 3 := by
              intro h; apply hm0; subst h; simp
            rw [if_neg hne]
        · rw [if_neg h12, Polynomial.coeff_zero, mul_zero]
          have hne : m ≠ Finsupp.single 0 3 := by
            intro h; apply h12; subst h; simp
          rw [if_neg hne]
      | add p q hp hq => simp [map_add, coeff_add, hp, hq]
    rw [hev]
    simp [cubicF, Polynomial.coeff_X_pow]
  rw [hc, coeff_zero] at this
  exact one_ne_zero this

lemma vanishesOrder_of_mul_cubicF (u : Fin 9 → F) (j : Fin 9) (huj : u j ≠ 0) (t : ℕ)
    (h : MvPolynomial (Fin 3) F) (hfh : VanishesOrder u j (t + 1) (cubicF F * h)) :
    VanishesOrder u j t h := by
  rw [vanishesOrder_iff_homogeneousComponent] at hfh ⊢
  intro e he
  induction e using Nat.strongRecOn with
  | ind n ih =>
    have hcomp := hfh (n + 1) (by omega)
    rw [map_mul, homogeneousComponent_mul_eq] at hcomp
    have hsum : ∑ x ∈ Finset.antidiagonal (n + 1),
        homogeneousComponent x.1 (shiftPoly u j (cubicF F)) *
        homogeneousComponent x.2 (shiftPoly u j h) =
        homogeneousComponent 1 (shiftPoly u j (cubicF F)) *
        homogeneousComponent n (shiftPoly u j h) := by
      rw [Finset.sum_eq_single (1, n)]
      · intro x hx hne
        rcases x with ⟨a, b⟩
        rw [Finset.mem_antidiagonal] at hx
        simp only [Prod.mk.injEq] at hne
        by_cases ha : a = 0
        · subst ha; rw [shiftPoly_cubicF_deg0, zero_mul]
        · have hb : b < n := by
            have hab : a + b = n + 1 := hx
            by_cases ha1 : a = 1
            · exfalso; apply hne; exact Prod.ext ha1 (by omega)
            · omega
          rw [ih b hb (by omega), mul_zero]
      · intro hmem
        exfalso; apply hmem
        rw [Finset.mem_antidiagonal]
        omega
    rw [hsum] at hcomp
    exact (mul_eq_zero.mp hcomp).resolve_left (shiftPoly_cubicF_deg1_ne_zero u j huj)

/-- Parameterization homomorphism `Z_0 ↦ u^2, Z_1 ↦ u, Z_2 ↦ u^3 + 1`. -/
noncomputable def paramEval (F : Type) [Field F] : MvPolynomial (Fin 3) F →ₐ[F] Polynomial F :=
  aeval (![Polynomial.X ^ 2, Polynomial.X, Polynomial.X ^ 3 + 1] : Fin 3 → Polynomial F)

lemma paramEval_cubicF (F : Type) [Field F] : paramEval F (cubicF F) = 0 := by
  simp [paramEval, cubicF]
  ring

lemma cubicF_dvd_of_cubicF_dvd_X0_mul {A : MvPolynomial (Fin 3) F}
    (h : cubicF F ∣ X 0 * A) : cubicF F ∣ A := by
  rcases h with ⟨B, hB⟩
  let ev0 : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 3) F :=
    aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) F)
  have hev0 : ev0 (X 0 * A) = 0 := by simp [ev0]
  have hB0 : ev0 B = 0 := by
    have h1 := congr_arg ev0 hB
    rw [hev0, map_mul] at h1
    have hF0 : ev0 (cubicF F) = X 1 ^ 3 := by simp [ev0, cubicF]
    rw [hF0] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 3 (X_ne_zero 1))
  have hX0B : X 0 ∣ B := by
    have hsupp : ∀ m ∈ B.support, 1 ≤ m 0 := by
      intro m hm
      by_contra hlt
      have hm0 : m 0 = 0 := by omega
      have hcoeff : (ev0 B).coeff m = B.coeff m := by
        have hgen : ∀ p : MvPolynomial (Fin 3) F,
            (ev0 p).coeff m = if m 0 = 0 then p.coeff m else 0 := by
          intro p
          induction p using MvPolynomial.induction_on' with
          | monomial d c =>
            rw [aeval_monomial, algebraMap_eq]
            have hprod : d.prod (fun i e => (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) F) i ^ e) =
                if d 0 = 0 then monomial d 1 else 0 := by
              rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                Matrix.cons_val_two, Matrix.tail_cons]
              by_cases hd0 : d 0 = 0
              · rw [if_pos hd0, hd0, pow_zero, one_mul]
                rw [monomial_eq, C_1, one_mul,
                  Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                  Fin.prod_univ_three, hd0, pow_zero, one_mul]
              · rw [if_neg hd0, zero_pow hd0, zero_mul, zero_mul]
            rw [hprod]
            by_cases hd0 : d 0 = 0
            · rw [if_pos hd0, C_mul_monomial, mul_one, coeff_monomial]
              by_cases hm0' : m 0 = 0
              · rw [if_pos hm0']
              · rw [if_neg hm0', if_neg (fun heq : d = m => hm0' (heq ▸ hd0))]
            · rw [if_neg hd0, mul_zero, coeff_zero, coeff_monomial]
              by_cases hm0' : m 0 = 0
              · rw [if_pos hm0', if_neg (fun heq : d = m => hd0 (heq.symm ▸ hm0'))]
              · rw [if_neg hm0']
          | add p q hp hq =>
            rw [map_add, coeff_add, coeff_add, hp, hq]
            by_cases hm0' : m 0 = 0
            · rw [if_pos hm0', if_pos hm0', if_pos hm0']
            · rw [if_neg hm0', if_neg hm0', if_neg hm0', add_zero]
        rw [hgen B, if_pos hm0]
      rw [hB0, coeff_zero] at hcoeff
      exact (mem_support_iff.mp hm) hcoeff.symm
    refine ⟨∑ m ∈ B.support, monomial (m - Finsupp.single 0 1) (B.coeff m), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [B.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [X, monomial_mul, one_mul]
    have hmeq : Finsupp.single (0 : Fin 3) 1 + (m - Finsupp.single (0 : Fin 3) 1) = m := by
      ext i
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hi : 0 = i
      · subst hi; simp [Nat.add_sub_of_le (hsupp m hm)]
      · simp [hi]
    rw [hmeq]
  rcases hX0B with ⟨B', rfl⟩
  refine ⟨B', ?_⟩
  have hmul : X 0 * A = X 0 * (cubicF F * B') := by rw [hB]; ring
  exact mul_left_cancel₀ (X_ne_zero 0) hmul

lemma cubicF_dvd_of_cubicF_dvd_X1_mul {A : MvPolynomial (Fin 3) F}
    (h : cubicF F ∣ X 1 * A) : cubicF F ∣ A := by
  let swap : MvPolynomial (Fin 3) F ≃ₐ[F] MvPolynomial (Fin 3) F :=
    renameEquiv F (Equiv.swap (0 : Fin 3) 1)
  have hswap2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hswapF : swap (cubicF F) = cubicF F := by
    simp only [swap, cubicF, map_sub, map_add, map_mul, map_pow, renameEquiv_apply, rename_X,
      Equiv.swap_apply_left, Equiv.swap_apply_right, hswap2]
    ring
  have hswapX1 : swap (X 1) = X 0 := by
    simp [swap, renameEquiv_apply, rename_X]
  have h' : cubicF F ∣ X 0 * swap A := by
    rcases h with ⟨B, hB⟩
    refine ⟨swap B, ?_⟩
    have := congr_arg swap hB
    simpa [map_mul, hswapF, hswapX1] using this
  have h'' := cubicF_dvd_of_cubicF_dvd_X0_mul h'
  rcases h'' with ⟨B', hB'⟩
  refine ⟨swap.symm B', ?_⟩
  have := congr_arg swap.symm hB'
  have hsymmF : swap.symm (cubicF F) = cubicF F := by
    apply swap.injective
    simp [hswapF]
  simpa [map_mul, hsymmF] using this

lemma cubicF_dvd_of_paramEval_eq_zero {d : ℕ} {g : MvPolynomial (Fin 3) F}
    (hg : g.IsHomogeneous d) (hp : paramEval F g = 0) : cubicF F ∣ g := by
  let Q : MvPolynomial (Fin 3) F :=
    ∑ m ∈ g.support, C (g.coeff m) * X 0 ^ (m 0 + (d - m 2)) * X 1 ^ (m 1 + (d - m 2)) *
      (X 0 ^ 3 + X 1 ^ 3) ^ (m 2)
  have hdvd_diff : cubicF F ∣ (X 0 * X 1) ^ d * g - Q := by
    have hrewrite : (X 0 * X 1) ^ d * g - Q =
        ∑ m ∈ g.support, ((X 0 * X 1) ^ d * monomial m (g.coeff m) -
          C (g.coeff m) * X 0 ^ (m 0 + (d - m 2)) * X 1 ^ (m 1 + (d - m 2)) *
            (X 0 ^ 3 + X 1 ^ 3) ^ (m 2)) := by
      conv_lhs => rw [g.as_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
    rw [hrewrite]
    refine Finset.dvd_sum fun m hm => ?_
    have hmd : m 0 + m 1 + m 2 = d := by
      rw [← fin3_degree]
      exact isHomogeneous_coeff_support hg hm
    have hmon : monomial m (g.coeff m) = C (g.coeff m) * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 := by
      rw [monomial_eq,
        Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_three]
      ring
    have hfactor : (X 0 * X 1) ^ d * monomial m (g.coeff m) -
        C (g.coeff m) * X 0 ^ (m 0 + (d - m 2)) * X 1 ^ (m 1 + (d - m 2)) *
          (X 0 ^ 3 + X 1 ^ 3) ^ m 2 =
        C (g.coeff m) * X 0 ^ (m 0 + (d - m 2)) * X 1 ^ (m 1 + (d - m 2)) *
          ((X 0 * X 1 * X 2) ^ m 2 - (X 0 ^ 3 + X 1 ^ 3) ^ m 2) := by
      rw [hmon]
      set r := d - m 2
      have hd2 : d = r + m 2 := by omega
      rw [hd2]
      ring
    rw [hfactor]
    refine dvd_mul_of_dvd_right ?_ _
    have hsub : (X 0 * X 1 * X 2) - (X 0 ^ 3 + X 1 ^ 3) = -(cubicF F) := by
      unfold cubicF; ring
    exact dvd_trans (by rw [← neg_dvd, ← hsub]) (sub_dvd_pow_sub_pow _ _ (m 2))
  have hQ_param : paramEval F Q = 0 := by
    have h1 := congr_arg (paramEval F) (Classical.choose_spec hdvd_diff)
    rw [map_sub, map_mul, map_mul, paramEval_cubicF, zero_mul, hp, mul_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  have hQ_zero : Q = 0 := by
    have hQ_hom : Q.IsHomogeneous (3 * d) := by
      refine IsHomogeneous.sum _ _ _ fun m hm => ?_
      have hmd : m 0 + m 1 + m 2 = d := by
        rw [← fin3_degree]
        exact isHomogeneous_coeff_support hg hm
      have hC : (C (g.coeff m) : MvPolynomial (Fin 3) F).IsHomogeneous 0 := isHomogeneous_C _ _
      have hX0 : (X 0 ^ (m 0 + (d - m 2)) : MvPolynomial (Fin 3) F).IsHomogeneous (m 0 + (d - m 2)) := by
        simpa using (isHomogeneous_X F (0 : Fin 3)).pow _
      have hX1 : (X 1 ^ (m 1 + (d - m 2)) : MvPolynomial (Fin 3) F).IsHomogeneous (m 1 + (d - m 2)) := by
        simpa using (isHomogeneous_X F (1 : Fin 3)).pow _
      have h3 : ((X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 3) F) ^ m 2).IsHomogeneous (3 * m 2) := by
        have h0' : ((X 0 : MvPolynomial (Fin 3) F) ^ 3).IsHomogeneous 3 := by
          simpa using (isHomogeneous_X F (0 : Fin 3)).pow 3
        have h1' : ((X 1 : MvPolynomial (Fin 3) F) ^ 3).IsHomogeneous 3 := by
          simpa using (isHomogeneous_X F (1 : Fin 3)).pow 3
        simpa [Nat.mul_comm] using (h0'.add h1').pow (m 2)
      have htot := ((hC.mul hX0).mul hX1).mul h3
      convert htot using 1
      omega
    have hQ_noX2 : ∀ α ∈ Q.support, α 2 = 0 := by
      let S : Subalgebra F (MvPolynomial (Fin 3) F) := Algebra.adjoin F {X 0, X 1}
      have hQS : Q ∈ S := by
        refine Subalgebra.sum_mem S fun m _ => ?_
        refine Subalgebra.mul_mem S (Subalgebra.mul_mem S (Subalgebra.mul_mem S ?_ ?_) ?_) ?_
        · exact Subalgebra.algebraMap_mem S _
        · exact Subalgebra.pow_mem S (Algebra.subset_adjoin (by simp)) _
        · exact Subalgebra.pow_mem S (Algebra.subset_adjoin (by simp)) _
        · exact Subalgebra.pow_mem S (Subalgebra.add_mem S
            (Subalgebra.pow_mem S (Algebra.subset_adjoin (by simp)) 3)
            (Subalgebra.pow_mem S (Algebra.subset_adjoin (by simp)) 3)) _
      have hmem : ∀ p ∈ S, ∀ α ∈ p.support, α 2 = 0 := by
        intro p hp
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
        · intro x hx α hα
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · rw [support_X, Finset.mem_singleton] at hα; subst hα; simp
          · rw [support_X, Finset.mem_singleton] at hα; subst hα; simp
        · intro c α hα
          have hsub : (algebraMap F (MvPolynomial (Fin 3) F) c).support ⊆ {0} := by
            rw [algebraMap_eq, ← monomial_zero']
            exact support_monomial_subset
          have h0 := Finset.mem_singleton.mp (hsub hα)
          subst h0; simp
        · intro x y _ _ hx hy α hα
          rcases Finset.mem_union.mp (support_add hα) with h | h
          · exact hx α h
          · exact hy α h
        · intro x y _ _ hx hy α hα
          rcases Finset.mem_add.mp (support_mul x y hα) with ⟨β, hβ, γ, hγ, rfl⟩
          simp [hx β hβ, hy γ hγ]
      exact hmem Q hQS
    ext α
    rw [coeff_zero]
    by_cases hne : Q.coeff α = 0
    · exact hne
    · exfalso
      have hα : α ∈ Q.support := mem_support_iff.mpr hne
      have hα2 : α 2 = 0 := hQ_noX2 α hα
      have hαsum : α 0 + α 1 = 3 * d := by
        have := isHomogeneous_coeff_support hQ_hom hα
        rw [fin3_degree, hα2, add_zero] at this
        exact this
      have hc := congr_arg (fun p => p.coeff (3 * d + α 0)) hQ_param
      dsimp only at hc
      rw [Polynomial.coeff_zero, Q.as_sum, map_sum, Polynomial.finset_sum_coeff] at hc
      rw [Finset.sum_eq_single α] at hc
      · rw [paramEval, aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul] at hc
        rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_three] at hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, hα2, pow_zero, mul_one, ← pow_mul, ← pow_add] at hc
        rw [show 2 * α 0 + α 1 = 3 * d + α 0 by omega, Polynomial.coeff_X_pow_self, mul_one] at hc
        exact hne hc
      · intro β hβ hβα
        have hβ2 : β 2 = 0 := hQ_noX2 β hβ
        have hβsum : β 0 + β 1 = 3 * d := by
          have := isHomogeneous_coeff_support hQ_hom hβ
          rw [fin3_degree, hβ2, add_zero] at this
          exact this
        rw [paramEval, aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
        rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, hβ2, pow_zero, mul_one, ← pow_mul, ← pow_add]
        rw [Polynomial.coeff_X_pow]
        have hne0 : 3 * d + α 0 ≠ 2 * β 0 + β 1 := by
          intro heq
          apply hβα
          ext i; fin_cases i
          · simp; omega
          · simp; omega
          · simp [hα2, hβ2]
        rw [if_neg hne0, mul_zero]
      · intro hnot; exact (hnot hα).elim
  rw [hQ_zero, sub_zero] at hdvd_diff
  have hdvd_pow : ∀ n : ℕ, ∀ A : MvPolynomial (Fin 3) F,
      cubicF F ∣ (X 0 * X 1) ^ n * A → cubicF F ∣ A := by
    intro n
    induction n with
    | zero => intro A hA; simpa using hA
    | succ n ih =>
      intro A hA
      apply ih
      have h1 : cubicF F ∣ X 0 * (X 1 * ((X 0 * X 1) ^ n * A)) := by
        convert hA using 1; ring
      have h2 := cubicF_dvd_of_cubicF_dvd_X0_mul h1
      exact cubicF_dvd_of_cubicF_dvd_X1_mul h2
  exact hdvd_pow d g hdvd_diff

lemma paramEval_deg_and_coeff {d : ℕ} {g : MvPolynomial (Fin 3) F}
    (hg : g.IsHomogeneous d) :
    (paramEval F g).natDegree ≤ 3 * d ∧
    (paramEval F g).coeff (3 * d) = (paramEval F g).coeff 0 := by
  have hmono : ∀ m ∈ g.support,
      (paramEval F (monomial m (g.coeff m))).natDegree ≤ 3 * d ∧
      (paramEval F (monomial m (g.coeff m))).coeff (3 * d) =
        (paramEval F (monomial m (g.coeff m))).coeff 0 := by
    intro m hm
    have hmd : m 0 + m 1 + m 2 = d := by
      rw [← fin3_degree]
      exact isHomogeneous_coeff_support hg hm
    have hev : paramEval F (monomial m (g.coeff m)) =
        Polynomial.C (g.coeff m) * Polynomial.X ^ (2 * m 0 + m 1) * (Polynomial.X ^ 3 + 1) ^ m 2 := by
      rw [paramEval, aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, ← pow_mul]
      ring
    rw [hev]
    have hmonic : (Polynomial.X ^ 3 + 1 : Polynomial F).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hdeg3 : ((Polynomial.X ^ 3 + 1 : Polynomial F) ^ m 2).natDegree = 3 * m 2 := by
      rw [hmonic.natDegree_pow, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp),
        Polynomial.natDegree_X_pow]
      ring
    have hdeg_le : (Polynomial.C (g.coeff m) * Polynomial.X ^ (2 * m 0 + m 1) *
        (Polynomial.X ^ 3 + 1) ^ m 2).natDegree ≤ 3 * d := by
      calc (Polynomial.C (g.coeff m) * Polynomial.X ^ (2 * m 0 + m 1) *
              (Polynomial.X ^ 3 + 1) ^ m 2).natDegree
          ≤ (Polynomial.C (g.coeff m) * Polynomial.X ^ (2 * m 0 + m 1)).natDegree +
              ((Polynomial.X ^ 3 + 1 : Polynomial F) ^ m 2).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (Polynomial.C (g.coeff m)).natDegree + (Polynomial.X ^ (2 * m 0 + m 1) : Polynomial F).natDegree +
              3 * m 2 := by rw [hdeg3]; exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ 0 + (2 * m 0 + m 1) + 3 * m 2 := by simp [Polynomial.natDegree_X_pow]
        _ ≤ 3 * d := by omega
    refine ⟨hdeg_le, ?_⟩
    by_cases h01 : m 0 = 0 ∧ m 1 = 0
    · have hm2 : m 2 = d := by omega
      rw [h01.1, h01.2, hm2]
      simp only [mul_zero, add_zero, pow_zero, mul_one, Polynomial.coeff_C_mul]
      congr 1
      have hlead : ((Polynomial.X ^ 3 + 1 : Polynomial F) ^ d).coeff (3 * d) = 1 := by
        have hnd : ((Polynomial.X ^ 3 + 1 : Polynomial F) ^ d).natDegree = 3 * d := by
          rw [hmonic.natDegree_pow, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp),
            Polynomial.natDegree_X_pow]
          ring
        rw [← hnd]
        exact (hmonic.pow d).leadingCoeff
      have hc0 : ((Polynomial.X ^ 3 + 1 : Polynomial F) ^ d).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        simp
      rw [hlead, hc0]
    · have hpos : 0 < 2 * m 0 + m 1 := by omega
      have hstrict : (Polynomial.C (g.coeff m) * Polynomial.X ^ (2 * m 0 + m 1) *
          (Polynomial.X ^ 3 + 1) ^ m 2).natDegree < 3 * d := by
        calc (Polynomial.C (g.coeff m) * Polynomial.X ^ (2 * m 0 + m 1) *
                (Polynomial.X ^ 3 + 1) ^ m 2).natDegree
            ≤ (Polynomial.C (g.coeff m) * Polynomial.X ^ (2 * m 0 + m 1)).natDegree +
                ((Polynomial.X ^ 3 + 1 : Polynomial F) ^ m 2).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (Polynomial.C (g.coeff m)).natDegree + (Polynomial.X ^ (2 * m 0 + m 1) : Polynomial F).natDegree +
                3 * m 2 := by rw [hdeg3]; exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ 0 + (2 * m 0 + m 1) + 3 * m 2 := by simp [Polynomial.natDegree_X_pow]
          _ < 3 * d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hstrict]
      symm
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [zero_pow (Nat.ne_of_gt hpos)]
  rw [g.as_sum, map_sum]
  constructor
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (hmono m hm).1
  · rw [Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
    exact Finset.sum_congr rfl fun m hm => (hmono m hm).2

lemma paramEval_dvd_of_vanishesOrder (u : Fin 9 → F) (j : Fin 9) (t : ℕ)
    (g : MvPolynomial (Fin 3) F) (hg : VanishesOrder u j t g) :
    (Polynomial.X - Polynomial.C (u j)) ^ t ∣ paramEval F g := by
  let δ : Fin 3 → Polynomial F :=
    ![Polynomial.X ^ 2 - Polynomial.C (u j ^ 2),
      Polynomial.X - Polynomial.C (u j),
      Polynomial.X ^ 3 - Polynomial.C (u j ^ 3)]
  have hcomp : paramEval F g = aeval δ (shiftPoly u j g) := by
    have hcomp_hom : paramEval F = (aeval δ).comp (shiftPoly u j) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp [paramEval, shiftPoly, δ, pt]
      · simp [paramEval, shiftPoly, δ, pt]
      · dsimp only [paramEval, shiftPoly, δ, pt, AlgHom.comp_apply]
        simp only [Fin.reduceFinMk, aeval_X, map_add, aeval_C, Polynomial.algebraMap_eq,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [Polynomial.C_1]
        ring
    exact AlgHom.congr_fun hcomp_hom g
  rw [hcomp, (shiftPoly u j g).as_sum, map_sum]
  refine Finset.dvd_sum fun α hα => ?_
  have hsum : t ≤ α.degree := le_of_not_lt fun hlt => (mem_support_iff.mp hα) (hg α hlt)
  rw [aeval_monomial]
  refine dvd_mul_of_dvd_right ?_ _
  have hdvd_i : ∀ i : Fin 3, (Polynomial.X - Polynomial.C (u j)) ∣ δ i := by
    intro i; fin_cases i
    · refine ⟨Polynomial.X + Polynomial.C (u j), ?_⟩
      simp [δ, map_pow]; ring
    · exact dvd_refl _
    · refine ⟨Polynomial.X ^ 2 + Polynomial.C (u j) * Polynomial.X +
        Polynomial.C (u j ^ 2), ?_⟩
      simp [δ, map_pow]; ring
  have hdvd_pow : ∀ i : Fin 3, (Polynomial.X - Polynomial.C (u j)) ^ α i ∣ δ i ^ α i :=
    fun i => pow_dvd_pow_of_dvd (hdvd_i i) (α i)
  have hdvd_prod : (Polynomial.X - Polynomial.C (u j)) ^ α.degree ∣
      α.prod (fun i e => δ i ^ e) := by
    rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      fin3_degree, Fin.prod_univ_three, pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (hdvd_pow 0) (hdvd_pow 1)) (hdvd_pow 2)
  exact dvd_trans (pow_dvd_pow _ hsum) hdvd_prod

lemma prod_linear_dvd_paramEval (u : Fin 9 → F) (hu_inj : Function.Injective u)
    (t : ℕ) (g : MvPolynomial (Fin 3) F) (hg : ∀ j : Fin 9, VanishesOrder u j t g) :
    (∏ j : Fin 9, (Polynomial.X - Polynomial.C (u j)) ^ t) ∣ paramEval F g := by
  refine Finset.prod_dvd_of_coprime ?_ (fun j _ => paramEval_dvd_of_vanishesOrder u j t g (hg j))
  intro i _ j _ hij
  have hcop : IsCoprime (Polynomial.X - Polynomial.C (u i)) (Polynomial.X - Polynomial.C (u j)) := by
    have hne : u j - u i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hu_inj h.symm))
    refine ⟨Polynomial.C (u j - u i)⁻¹, -Polynomial.C (u j - u i)⁻¹, ?_⟩
    have : Polynomial.C (u j - u i)⁻¹ * (Polynomial.X - Polynomial.C (u i)) +
        -Polynomial.C (u j - u i)⁻¹ * (Polynomial.X - Polynomial.C (u j)) =
        Polynomial.C ((u j - u i)⁻¹ * (u j - u i)) := by
      simp only [map_mul, map_sub]; ring
    rw [this, inv_mul_cancel₀ hne, map_one]
  exact hcop.pow

lemma isHomogeneous_of_cubicF_mul {d : ℕ} {h : MvPolynomial (Fin 3) F}
    (hh0 : h ≠ 0) (hgh : (cubicF F * h).IsHomogeneous d) :
    3 ≤ d ∧ h.IsHomogeneous (d - 3) := by
  have hcomp_mul : ∀ n : ℕ, homogeneousComponent n (cubicF F * h) =
      if 3 ≤ n then cubicF F * homogeneousComponent (n - 3) h else 0 := by
    intro n
    rw [homogeneousComponent_mul_eq]
    split_ifs with hn
    · rw [Finset.sum_eq_single (3, n - 3)]
      · rw [homogeneousComponent_eq_self_of_isHomogeneous (cubicF_isHomogeneous F)]
      · intro x hx hne
        rcases x with ⟨a, b⟩
        rw [Finset.mem_antidiagonal] at hx
        simp only [Prod.mk.injEq] at hne
        have hx3 : a ≠ 3 := by
          intro ha3; apply hne; exact Prod.ext ha3 (by omega)
        rw [homogeneousComponent_eq_zero_of_isHomogeneous (cubicF_isHomogeneous F) hx3, zero_mul]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal]
        omega
    · refine Finset.sum_eq_zero fun x hx => ?_
      rcases x with ⟨a, b⟩
      rw [Finset.mem_antidiagonal] at hx
      have hx3 : a ≠ 3 := by omega
      rw [homogeneousComponent_eq_zero_of_isHomogeneous (cubicF_isHomogeneous F) hx3, zero_mul]
  have hd3 : 3 ≤ d := by
    refine le_of_not_lt fun hlt => ?_
    have h0 := hcomp_mul d
    rw [if_neg (not_le_of_gt hlt), homogeneousComponent_eq_self_of_isHomogeneous hgh] at h0
    exact mul_ne_zero (cubicF_ne_zero F) hh0 h0
  refine ⟨hd3, ?_⟩
  intro α hα
  have hne_comp : homogeneousComponent α.degree h ≠ 0 := by
    intro h0
    have := congr_arg (fun p => p.coeff α) h0
    dsimp only at this
    rw [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at this
    exact hα this
  have hdeg_eq : α.degree + 3 = d := by
    refine Classical.byContradiction fun hne => ?_
    have h0 := homogeneousComponent_eq_zero_of_isHomogeneous hgh hne
    rw [hcomp_mul (α.degree + 3), if_pos (by omega), Nat.add_sub_cancel] at h0
    exact hne_comp ((mul_eq_zero.mp h0).resolve_left (cubicF_ne_zero F))
  rw [← degree_eq_weight_one]
  omega

/-- **The Nodal Cubic Theorem (characteristic-free)**:
If `g ≠ 0` is homogeneous of degree `d` and vanishes to order `≥ t` at all 9 points `P_j`,
then `3 * t ≤ d`, and equality `d = 3 * t` forces `g = C c * F^t`. -/
theorem nodal_cubic_bound (u : Fin 9 → F) (hu_ne : ∀ j, u j ≠ 0)
    (hu_inj : Function.Injective u) (hu_pow : ∀ n, 0 < n → (-(∏ j : Fin 9, u j)) ^ n ≠ 1) :
    ∀ d : ℕ, ∀ t : ℕ, ∀ g : MvPolynomial (Fin 3) F,
      g ≠ 0 → g.IsHomogeneous d → (∀ j : Fin 9, VanishesOrder u j t g) →
      3 * t ≤ d ∧ (d = 3 * t → ∃ c : F, g = C c * cubicF F ^ t) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t g hg0 hgh hgv
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨Nat.zero_le d, fun hd0 => ?_⟩
      subst hd0
      refine ⟨g.coeff 0, ?_⟩
      rw [pow_zero, mul_one]
      ext α
      rw [coeff_C]
      split_ifs with hα
      · subst hα; rfl
      · by_contra hne
        have hdeg : α.degree = 0 := isHomogeneous_coeff_support hgh (mem_support_iff.mpr hne)
        rw [fin3_degree] at hdeg
        apply hα
        ext i; fin_cases i <;> simp <;> omega
    · by_cases hdvd : cubicF F ∣ g
      · rcases hdvd with ⟨h, rfl⟩
        have hh0 : h ≠ 0 := fun h0 => hg0 (by simp [h0])
        rcases isHomogeneous_of_cubicF_mul hh0 hgh with ⟨hd3, hhh⟩
        have hhv : ∀ j : Fin 9, VanishesOrder u j (t - 1) h := fun j =>
          vanishesOrder_of_mul_cubicF u j (hu_ne j) (t - 1) h
            (by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]; exact hgv j)
        have hih := ih (d - 3) (by omega) (t - 1) h hh0 hhh hhv
        refine ⟨by omega, fun hd3t => ?_⟩
        rcases hih.2 (by omega) with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [hc, ← mul_assoc, mul_comm (cubicF F) (C c), mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
      · have hp0 : paramEval F g ≠ 0 := fun hp => hdvd (cubicF_dvd_of_paramEval_eq_zero hgh hp)
        have hdvd_p := prod_linear_dvd_paramEval u hu_inj t g hgv
        set Q : Polynomial F := ∏ j : Fin 9, (Polynomial.X - Polynomial.C (u j)) ^ t
        have hQ_monic : Q.Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow t
        have hQ_deg : Q.natDegree = 9 * t := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C _).pow t)]
          simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
        have hdeg_le : 9 * t ≤ (paramEval F g).natDegree := by
          rw [← hQ_deg]
          exact Polynomial.natDegree_le_of_dvd hdvd_p hp0
        have hpe := paramEval_deg_and_coeff hgh
        refine ⟨by omega, fun hd3t => ?_⟩
        exfalso
        rcases hdvd_p with ⟨q, hq⟩
        have hq0 : q ≠ 0 := fun h0 => hp0 (by simp [hq, h0])
        have hq_deg : q.natDegree = 0 := by
          have hmul : (Q * q).natDegree = Q.natDegree + q.natDegree :=
            Polynomial.natDegree_mul hQ_monic.ne_zero hq0
          rw [← hq, hQ_deg] at hmul
          omega
        rw [Polynomial.natDegree_eq_zero] at hq_deg
        rcases hq_deg with ⟨c, rfl⟩
        have hc0 : c ≠ 0 := fun h0 => hq0 (by simp [h0])
        have hc_top : (paramEval F g).coeff (3 * d) = c := by
          rw [hq, hd3t, show 3 * (3 * t) = 9 * t by omega, mul_comm, Polynomial.coeff_C_mul,
            ← hQ_deg]
          have : Q.coeff Q.natDegree = 1 := hQ_monic.leadingCoeff
          rw [this, mul_one]
        have hc_bot : (paramEval F g).coeff 0 = c * (-(∏ j : Fin 9, u j)) ^ t := by
          rw [hq, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C]
          have hQ0 : Polynomial.eval 0 Q = (-(∏ j : Fin 9, u j)) ^ t := by
            simp only [Q, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, zero_sub]
            rw [Finset.prod_pow, Finset.prod_neg]
            have hcard : (-1 : F) ^ (Finset.univ : Finset (Fin 9)).card = -1 := by
              rw [Finset.card_fin]; norm_num
            rw [hcard, neg_one_mul]
          rw [hQ0, mul_comm]
        have heq := hpe.2
        rw [hc_top, hc_bot] at heq
        have h1 : (-(∏ j : Fin 9, u j)) ^ t = 1 :=
          mul_left_cancel₀ hc0 (by rw [mul_one]; exact heq.symm)
        exact hu_pow t (Nat.pos_of_ne_zero ht0) h1

end NodalCubic

/-! ### Part 3: Dimension lower bound `3 * t + 3 ≤ finrank U` inside `VSub (3*t+1) t` -/

section DimensionBound

variable {F : Type} [Field F]

abbrev Idx3 (d : ℕ) := { p : Fin (d + 1) × Fin (d + 1) // p.1.val + p.2.val ≤ d }
abbrev Idx2 (t : ℕ) := { p : Fin t × Fin t // p.1.val + p.2.val < t }

lemma card_idx3 (d : ℕ) : Fintype.card (Idx3 d) = (d + 2) * (d + 1) / 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    let f : Idx3 d ⊕ Fin (d + 2) ≃ Idx3 (d + 1) :=
      { toFun := fun
          | Sum.inl ⟨⟨a, b⟩, h⟩ =>
            ⟨⟨Fin.castSucc a, Fin.castSucc b⟩, by
              have h' : a.val + b.val ≤ d := h
              simp only [Fin.coe_castSucc]; omega⟩
          | Sum.inr i => ⟨⟨i, ⟨d + 1 - i.val, by omega⟩⟩, by dsimp only; omega⟩
        invFun := fun ⟨⟨a, b⟩, h⟩ =>
          if hle : a.val + b.val ≤ d then
            Sum.inl ⟨⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩⟩, hle⟩
          else
            Sum.inr a
        left_inv := fun
          | Sum.inl ⟨⟨a, b⟩, h⟩ => by
            have h' : a.val + b.val ≤ d := h
            simp [h']
          | Sum.inr i => by
            have hne : ¬ (i.val + (d + 1 - i.val) ≤ d) := by omega
            simp [hne]
        right_inv := fun ⟨⟨a, b⟩, h⟩ => by
          have h' : a.val + b.val ≤ d + 1 := h
          by_cases hle : a.val + b.val ≤ d
          · simp [hle]
          · simp only [hle, ↓reduceDIte]
            ext
            · rfl
            · dsimp; omega }
    rw [← Fintype.card_congr f, Fintype.card_sum, ih, Fintype.card_fin]
    have hmul : 2 ∣ (d + 2) * (d + 1) := by
      rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
    rcases hmul with ⟨q, hq⟩
    have hq2 : (d + 1 + 2) * (d + 1 + 1) = 2 * (q + (d + 2)) := by
      calc (d + 1 + 2) * (d + 1 + 1) = (d + 2) * (d + 1) + 2 * (d + 2) := by ring
        _ = 2 * q + 2 * (d + 2) := by rw [hq]
        _ = 2 * (q + (d + 2)) := by ring
    rw [hq, hq2]
    omega

lemma card_idx2 (t : ℕ) : Fintype.card (Idx2 t) = t * (t + 1) / 2 := by
  cases t with
  | zero => simp [Idx2]
  | succ n =>
    have heq : Idx2 (n + 1) ≃ Idx3 n :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨⟨a, b⟩, by have h' : a.val + b.val < n + 1 := h; omega⟩
        invFun := fun ⟨⟨a, b⟩, h⟩ => ⟨⟨a, b⟩, by have h' : a.val + b.val ≤ n := h; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, card_idx3]
    congr 1; ring

noncomputable def mono3 (F : Type) [Field F] (d : ℕ) (p : Idx3 d) : MvPolynomial (Fin 3) F :=
  monomial (Finsupp.single 0 p.1.1.val + Finsupp.single 1 p.1.2.val +
    Finsupp.single 2 (d - p.1.1.val - p.1.2.val)) 1

lemma mono3_isHomogeneous (F : Type) [Field F] (d : ℕ) (p : Idx3 d) :
    (mono3 F d p).IsHomogeneous d := by
  unfold mono3
  apply isHomogeneous_monomial
  rw [fin3_degree]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    add_zero, zero_add]
  have hp := p.2
  omega

lemma mono3_linearIndependent (F : Type) [Field F] (d : ℕ) :
    LinearIndependent F (mono3 F d) := by
  rw [linearIndependent_iff']
  intro s c hc p hp
  let α : Fin 3 →₀ ℕ :=
    Finsupp.single 0 p.1.1.val + Finsupp.single 1 p.1.2.val +
    Finsupp.single 2 (d - p.1.1.val - p.1.2.val)
  have hcoeff := congr_arg (fun f => f.coeff α) hc
  dsimp only at hcoeff
  rw [coeff_zero, coeff_sum] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simp [mono3, α, coeff_monomial] at hcoeff
    exact hcoeff
  · intro q _ hqp
    simp only [coeff_smul, smul_eq_mul, mono3, coeff_monomial]
    have hne : (Finsupp.single 0 q.1.1.val + Finsupp.single 1 q.1.2.val +
        Finsupp.single 2 (d - q.1.1.val - q.1.2.val)) ≠ α := by
      intro heq
      apply hqp
      have h0 := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) heq
      have h1 := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) heq
      simp only [α, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, add_zero, zero_add] at h0 h1
      ext
      · exact h0
      · exact h1
    rw [if_neg hne, mul_zero]
  · intro hnot; exact (hnot hp).elim

noncomputable def WSub (F : Type) [Field F] (d : ℕ) : Submodule F (MvPolynomial (Fin 3) F) :=
  Submodule.span F (Set.range (mono3 F d))

lemma mem_WSub_isHomogeneous {d : ℕ} {g : MvPolynomial (Fin 3) F} (hg : g ∈ WSub F d) :
    g.IsHomogeneous d := by
  have hle : WSub F d ≤ homogeneousSubmodule (Fin 3) F d := by
    rw [WSub, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact mono3_isHomogeneous F d p
  exact hle hg

lemma finrank_WSub (F : Type) [Field F] (d : ℕ) :
    Module.finrank F (WSub F d) = (d + 2) * (d + 1) / 2 := by
  let b : Basis (Idx3 d) F (WSub F d) := Basis.span (mono3_linearIndependent F d)
  rw [Module.finrank_eq_card_basis b, card_idx3]

noncomputable def chart2 (u : Fin 9 → F) (j : Fin 9) :
    MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 2) F :=
  aeval (![C (u j ^ 2) + X 0, C (u j), C (u j ^ 3 + 1) + X 1] :
    Fin 3 → MvPolynomial (Fin 2) F)

private lemma chart2_totalDegree_le (u : Fin 9 → F) {d : ℕ} (j : Fin 9)
    {g : MvPolynomial (Fin 3) F} (hgh : g.IsHomogeneous d) :
    (chart2 u j g).totalDegree ≤ d := by
  rw [g.as_sum, map_sum]
  refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun m hm => ?_)
  have hmd : m 0 + m 1 + m 2 = d := by
    rw [← fin3_degree]
    exact isHomogeneous_coeff_support hgh hm
  rw [chart2, aeval_monomial, algebraMap_eq,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  have htd0 : ((C (u j ^ 2) + X 0 : MvPolynomial (Fin 2) F) ^ m 0).totalDegree ≤ m 0 := by
    have h1 : (C (u j ^ 2) + X 0 : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
      refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
      · rw [totalDegree_C]; omega
      · rw [totalDegree_X]
    calc ((C (u j ^ 2) + X 0 : MvPolynomial (Fin 2) F) ^ m 0).totalDegree
        ≤ m 0 * (C (u j ^ 2) + X 0 : MvPolynomial (Fin 2) F).totalDegree := totalDegree_pow _ _
      _ ≤ m 0 * 1 := Nat.mul_le_mul_left _ h1
      _ = m 0 := mul_one _
  have htd1 : ((C (u j) : MvPolynomial (Fin 2) F) ^ m 1).totalDegree ≤ 0 := by
    rw [← map_pow, totalDegree_C]
  have htd2 : ((C (u j ^ 3 + 1) + X 1 : MvPolynomial (Fin 2) F) ^ m 2).totalDegree ≤ m 2 := by
    have h1 : (C (u j ^ 3 + 1) + X 1 : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
      refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
      · rw [totalDegree_C]; omega
      · rw [totalDegree_X]
    calc ((C (u j ^ 3 + 1) + X 1 : MvPolynomial (Fin 2) F) ^ m 2).totalDegree
        ≤ m 2 * (C (u j ^ 3 + 1) + X 1 : MvPolynomial (Fin 2) F).totalDegree := totalDegree_pow _ _
      _ ≤ m 2 * 1 := Nat.mul_le_mul_left _ h1
      _ = m 2 := mul_one _
  calc ((C (g.coeff m) : MvPolynomial (Fin 2) F) *
          ((C (u j ^ 2) + X 0) ^ m 0 * C (u j) ^ m 1 *
            (C (u j ^ 3 + 1) + X 1) ^ m 2)).totalDegree
      ≤ (C (g.coeff m) : MvPolynomial (Fin 2) F).totalDegree +
          ((C (u j ^ 2) + X 0 : MvPolynomial (Fin 2) F) ^ m 0 * C (u j) ^ m 1 *
            (C (u j ^ 3 + 1) + X 1) ^ m 2).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + (((C (u j ^ 2) + X 0 : MvPolynomial (Fin 2) F) ^ m 0 * C (u j) ^ m 1).totalDegree +
          ((C (u j ^ 3 + 1) + X 1 : MvPolynomial (Fin 2) F) ^ m 2).totalDegree) := by
        rw [totalDegree_C]; exact Nat.add_le_add_left (totalDegree_mul _ _) _
    _ ≤ (((C (u j ^ 2) + X 0 : MvPolynomial (Fin 2) F) ^ m 0).totalDegree +
          ((C (u j) : MvPolynomial (Fin 2) F) ^ m 1).totalDegree) + m 2 := by
        rw [zero_add]; exact Nat.add_le_add (totalDegree_mul _ _) htd2
    _ ≤ (m 0 + 0) + m 2 := Nat.add_le_add_right (Nat.add_le_add htd0 htd1) _
    _ ≤ d := by omega

private lemma scaleShift_injective (F : Type) [Field F] :
    Function.Injective (aeval (![X 0, X 0 * X 1, X 0 * X 2] :
      Fin 3 → MvPolynomial (Fin 3) F) : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 3) F) := by
  intro p q hpq
  have hψ_coeff : ∀ r : MvPolynomial (Fin 3) F, ∀ α : Fin 3 →₀ ℕ,
      (aeval (![X 0, X 0 * X 1, X 0 * X 2] : Fin 3 → MvPolynomial (Fin 3) F) r).coeff
        (Finsupp.single (0 : Fin 3) (α 0 + α 1 + α 2) + Finsupp.single (1 : Fin 3) (α 1) +
          Finsupp.single (2 : Fin 3) (α 2)) = r.coeff α := by
    intro r α
    induction r using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [aeval_monomial, algebraMap_eq,
        Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      have hmon : C c * (X 0 ^ m 0 * (X 0 * X 1) ^ m 1 * (X 0 * X 2) ^ m 2) =
          monomial (Finsupp.single (0 : Fin 3) (m 0 + m 1 + m 2) + Finsupp.single (1 : Fin 3) (m 1) +
            Finsupp.single (2 : Fin 3) (m 2)) c := by
        let β : Fin 3 →₀ ℕ :=
          Finsupp.single (0 : Fin 3) (m 0 + m 1 + m 2) + Finsupp.single (1 : Fin 3) (m 1) +
          Finsupp.single (2 : Fin 3) (m 2)
        rw [show (Finsupp.single (0 : Fin 3) (m 0 + m 1 + m 2) + Finsupp.single (1 : Fin 3) (m 1) +
            Finsupp.single (2 : Fin 3) (m 2)) = β from rfl]
        rw [monomial_eq,
          Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_three]
        simp only [β, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, add_zero, zero_add]
        ring
      rw [hmon, coeff_monomial, coeff_monomial]
      have hiff : (Finsupp.single (0 : Fin 3) (m 0 + m 1 + m 2) +
            Finsupp.single (1 : Fin 3) (m 1) + Finsupp.single (2 : Fin 3) (m 2) =
          Finsupp.single (0 : Fin 3) (α 0 + α 1 + α 2) +
            Finsupp.single (1 : Fin 3) (α 1) + Finsupp.single (2 : Fin 3) (α 2)) ↔ m = α := by
        constructor
        · intro heq
          have h0 := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) heq
          have h1 := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) heq
          have h2 := congr_arg (fun f : Fin 3 →₀ ℕ => f 2) heq
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, add_zero, zero_add] at h0 h1 h2
          ext i; fin_cases i <;> simp <;> omega
        · rintro rfl; rfl
      by_cases hmα : m = α
      · rw [if_pos (hiff.mpr hmα), if_pos hmα]
      · rw [if_neg (mt hiff.mp hmα), if_neg hmα]
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, coeff_add, coeff_add, hp₁, hp₂]
  ext α
  rw [← hψ_coeff p α, ← hψ_coeff q α, hpq]

private lemma shiftPoly_homog_id (u : Fin 9 → F) {d : ℕ} (j : Fin 9)
    {g : MvPolynomial (Fin 3) F} (hgh : g.IsHomogeneous d) :
    aeval (![C (u j ^ 2) * X 0 + X 1, C (u j) * X 0,
        C (u j ^ 3 + 1) * X 0 + X 2] : Fin 3 → MvPolynomial (Fin 3) F) g =
      ∑ β ∈ (chart2 u j g).support,
        C ((chart2 u j g).coeff β) * X 0 ^ (d - (β 0 + β 1)) * X 1 ^ (β 0) * X 2 ^ (β 1) := by
  have hchart_deg : ∀ β ∈ (chart2 u j g).support, β 0 + β 1 ≤ d := by
    intro β hβ
    have htd := chart2_totalDegree_le u j hgh
    have hle : β.sum (fun _ e => e) ≤ (chart2 u j g).totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hβ
    have hsum : β.sum (fun _ e => e) = β 0 + β 1 := by
      rw [Finsupp.sum_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => rfl),
        Fin.sum_univ_two]
    omega
  let ψ : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 3) F :=
    aeval (![X 0, X 0 * X 1, X 0 * X 2] : Fin 3 → MvPolynomial (Fin 3) F)
  apply scaleShift_injective F
  have hlhs : ψ (aeval (![C (u j ^ 2) * X 0 + X 1, C (u j) * X 0,
      C (u j ^ 3 + 1) * X 0 + X 2] : Fin 3 → MvPolynomial (Fin 3) F) g) =
      X 0 ^ d * aeval (![X 1, X 2] : Fin 2 → MvPolynomial (Fin 3) F) (chart2 u j g) := by
    have hcomp1 : ψ.comp (aeval (![C (u j ^ 2) * X 0 + X 1, C (u j) * X 0,
        C (u j ^ 3 + 1) * X 0 + X 2] : Fin 3 → MvPolynomial (Fin 3) F)) =
        aeval (fun i : Fin 3 => X 0 * (![C (u j ^ 2) + X 1, C (u j),
          C (u j ^ 3 + 1) + X 2] : Fin 3 → MvPolynomial (Fin 3) F) i) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;> simp [ψ] <;> ring
    have hcomp2 : (aeval (![X 1, X 2] : Fin 2 → MvPolynomial (Fin 3) F)).comp (chart2 u j) =
        aeval (![C (u j ^ 2) + X 1, C (u j),
          C (u j ^ 3 + 1) + X 2] : Fin 3 → MvPolynomial (Fin 3) F) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;> simp [chart2]
    rw [← AlgHom.comp_apply, hcomp1, ← AlgHom.comp_apply, hcomp2]
    rw [g.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd : m 0 + m 1 + m 2 = d := by
      rw [← fin3_degree]
      exact isHomogeneous_coeff_support hgh hm
    simp only [aeval_monomial, algebraMap_eq]
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [mul_pow]
    rw [← hmd]
    ring
  have hrhs : ψ (∑ β ∈ (chart2 u j g).support,
      C ((chart2 u j g).coeff β) * X 0 ^ (d - (β 0 + β 1)) * X 1 ^ (β 0) * X 2 ^ (β 1)) =
      X 0 ^ d * aeval (![X 1, X 2] : Fin 2 → MvPolynomial (Fin 3) F) (chart2 u j g) := by
    conv_rhs => rw [(chart2 u j g).as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hβd := hchart_deg β hβ
    simp only [map_mul, map_pow, aeval_C, aeval_X, ψ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      aeval_monomial, algebraMap_eq]
    rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow]
    have hd : d = d - (β 0 + β 1) + β 0 + β 1 := by omega
    conv_rhs => rw [hd]
    ring
  rw [hlhs, hrhs]

lemma vanishesOrder_of_chart2 (u : Fin 9 → F) {d t : ℕ} (j : Fin 9) (huj : u j ≠ 0)
    {g : MvPolynomial (Fin 3) F} (hgh : g.IsHomogeneous d)
    (hchart : ∀ a b : ℕ, a + b < t →
      (chart2 u j g).coeff (Finsupp.single 0 a + Finsupp.single 1 b) = 0) :
    VanishesOrder u j t g := by
  let Λ : MvPolynomial (Fin 3) F := 1 + C (u j)⁻¹ * X 1
  let W0 : MvPolynomial (Fin 3) F := X 0 - C (u j) * X 1
  let W1 : MvPolynomial (Fin 3) F := X 2 - C ((u j)⁻¹ * (u j ^ 3 + 1)) * X 1
  have hid := shiftPoly_homog_id u j hgh
  have hshift_eq : shiftPoly u j g =
      ∑ β ∈ (chart2 u j g).support,
        C ((chart2 u j g).coeff β) * Λ ^ (d - (β 0 + β 1)) * W0 ^ (β 0) * W1 ^ (β 1) := by
    let σ : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 3) F :=
      aeval (![Λ, W0, W1] : Fin 3 → MvPolynomial (Fin 3) F)
    have hcomp : σ.comp (aeval (![C (u j ^ 2) * X 0 + X 1, C (u j) * X 0,
        C (u j ^ 3 + 1) * X 0 + X 2] : Fin 3 → MvPolynomial (Fin 3) F)) =
        shiftPoly u j := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · dsimp only [AlgHom.comp_apply, shiftPoly, pt, σ, Λ, W0]
        simp only [Fin.zero_eta, aeval_X, map_add, map_mul, aeval_C, algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hu : u j ^ 2 * (u j)⁻¹ = u j := by rw [sq, mul_assoc, mul_inv_cancel₀ huj, mul_one]
        rw [mul_add, mul_one, ← mul_assoc, ← C_mul, hu]; ring
      · dsimp only [AlgHom.comp_apply, shiftPoly, pt, σ, Λ]
        simp only [Fin.mk_one, aeval_X, map_mul, aeval_C, algebraMap_eq,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
        rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ huj, C_1, one_mul]
      · dsimp only [AlgHom.comp_apply, shiftPoly, pt, σ, Λ, W1]
        simp only [Fin.reduceFinMk, aeval_X, map_add, map_mul, aeval_C, algebraMap_eq,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
        ring
    have h1 := congr_arg σ hid
    rw [← AlgHom.comp_apply, hcomp] at h1
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [map_mul, map_pow, aeval_C, algebraMap_eq, σ, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  intro α hα
  rw [hshift_eq, coeff_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hβt : t ≤ β 0 + β 1 := by
    refine le_of_not_lt fun hlt => ?_
    have hβ_eq : β = Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1) := by
      ext i; fin_cases i <;> simp
    have h0 := hchart (β 0) (β 1) hlt
    rw [← hβ_eq] at h0
    exact (mem_support_iff.mp hβ) h0
  have hW0 : W0.IsHomogeneous 1 := by
    refine (isHomogeneous_X F (0 : Fin 3)).sub ?_
    rw [← zero_add 1]
    exact (isHomogeneous_C (Fin 3) (u j)).mul (isHomogeneous_X F (1 : Fin 3))
  have hW1 : W1.IsHomogeneous 1 := by
    refine (isHomogeneous_X F (2 : Fin 3)).sub ?_
    simpa only [zero_add] using
      (isHomogeneous_C (Fin 3) ((u j)⁻¹ * (u j ^ 3 + 1))).mul (isHomogeneous_X F (1 : Fin 3))
  have hWprod : (W0 ^ β 0 * W1 ^ β 1).IsHomogeneous (β 0 + β 1) := by
    have h0 : (W0 ^ β 0).IsHomogeneous (β 0) := by
      simpa only [one_mul] using hW0.pow (β 0)
    have h1 : (W1 ^ β 1).IsHomogeneous (β 1) := by
      simpa only [one_mul] using hW1.pow (β 1)
    exact h0.mul h1
  rw [mul_assoc (C ((chart2 u j g).coeff β) * Λ ^ (d - (β 0 + β 1))), coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have hdeg_le : x.2.degree ≤ α.degree := by
    have := degree_add_eq x.1 x.2
    rw [hx] at this; omega
  have hc2 : (W0 ^ β 0 * W1 ^ β 1).coeff x.2 = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have := isHomogeneous_coeff_support hWprod (mem_support_iff.mpr hne)
    omega
  rw [hc2, mul_zero]

noncomputable def VSub (u : Fin 9 → F) (d t : ℕ) : Submodule F (MvPolynomial (Fin 3) F) where
  carrier := { g | g.IsHomogeneous d ∧ ∀ j : Fin 9, VanishesOrder u j t g }
  zero_mem' := ⟨isHomogeneous_zero _ _ _, fun j α _ => by simp⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun j => vanishesOrder_add (ha.2 j) (hb.2 j)⟩
  smul_mem' := fun c {a} ha => ⟨by simpa [smul_eq_C_mul] using (isHomogeneous_C _ c).mul ha.1,
    fun j => vanishesOrder_smul c (ha.2 j)⟩

lemma exists_subspace_VSub_finrank (u : Fin 9 → F) (hu_ne : ∀ j, u j ≠ 0) (t : ℕ) :
    ∃ U : Submodule F (MvPolynomial (Fin 3) F),
      U ≤ VSub u (3 * t + 1) t ∧ FiniteDimensional F U ∧
      3 * t + 3 ≤ Module.finrank F U := by
  let ev : WSub F (3 * t + 1) →ₗ[F] (Fin 9 × Idx2 t → F) :=
    { toFun := fun g p =>
        (chart2 u p.1 g.1).coeff (Finsupp.single 0 p.2.1.1.val + Finsupp.single 1 p.2.1.2.val)
      map_add' := fun x y => by ext p; simp [map_add, coeff_add]
      map_smul' := fun c x => by ext p; simp [map_smul, coeff_smul] }
  let U : Submodule F (MvPolynomial (Fin 3) F) :=
    (LinearMap.ker ev).map (WSub F (3 * t + 1)).subtype
  have hU_le : U ≤ VSub u (3 * t + 1) t := by
    rintro _ ⟨⟨g, hgW⟩, hgker, rfl⟩
    refine ⟨mem_WSub_isHomogeneous hgW, fun j => ?_⟩
    apply vanishesOrder_of_chart2 u j (hu_ne j) (mem_WSub_isHomogeneous hgW)
    intro a b hab
    exact congr_fun hgker (j, ⟨⟨⟨a, by omega⟩, ⟨b, by omega⟩⟩, hab⟩)
  haveI : FiniteDimensional F (WSub F (3 * t + 1)) := by
    let b : Basis (Idx3 (3 * t + 1)) F (WSub F (3 * t + 1)) :=
      Basis.span (mono3_linearIndependent F (3 * t + 1))
    exact Module.Finite.of_basis b
  have hfinU : FiniteDimensional F U := Module.Finite.map _ _
  have hfinrank_eq : Module.finrank F U = Module.finrank F (LinearMap.ker ev) :=
    Submodule.finrank_map_subtype_eq (WSub F (3 * t + 1)) (LinearMap.ker ev)
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have hrange_le : Module.finrank F (LinearMap.range ev) ≤ 9 * (t * (t + 1) / 2) := by
    calc Module.finrank F (LinearMap.range ev)
        ≤ Module.finrank F (Fin 9 × Idx2 t → F) := Submodule.finrank_le _
      _ = Fintype.card (Fin 9 × Idx2 t) := Module.finrank_pi F
      _ = 9 * (t * (t + 1) / 2) := by rw [Fintype.card_prod, Fintype.card_fin, card_idx2]
  have hW_card : Module.finrank F (WSub F (3 * t + 1)) = (3 * t + 3) * (3 * t + 2) / 2 := by
    rw [finrank_WSub]
  have harith : 3 * t + 3 + 9 * (t * (t + 1) / 2) ≤ (3 * t + 3) * (3 * t + 2) / 2 := by
    have hdiv1 : 2 ∣ t * (t + 1) := by
      rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have hdiv2 : 2 ∣ (3 * t + 3) * (3 * t + 2) := by
      rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(6 * m + 3) * (3 * m + 1), by ring⟩
      · exact ⟨(3 * m + 3) * (6 * m + 5), by ring⟩
    rcases hdiv1 with ⟨q1, hq1⟩
    rcases hdiv2 with ⟨q2, hq2⟩
    have hq : 2 * (3 * t + 3) + 9 * (2 * q1) = 2 * q2 := by
      rw [← hq1, ← hq2]; ring
    omega
  refine ⟨U, hU_le, hfinU, ?_⟩
  omega

end DimensionBound

/-! ### Part 4: Non-finite-generation of the graded subalgebra `RSub u ⊆ (F[Z_0, Z_1, Z_2])[V]` -/

section AbstractAlgebra

variable {F : Type} [Field F]

noncomputable def RSub (u : Fin 9 → F) : Subalgebra F (Polynomial (MvPolynomial (Fin 3) F)) where
  carrier := { H | ∀ (m d : ℕ) (j : Fin 9),
    VanishesOrder u j (d - m) (homogeneousComponent d (H.coeff m)) }
  mul_mem' := fun {A B} hA hB m d j => by
    rw [Polynomial.coeff_mul, map_sum]
    have hsum_van : ∀ s : Finset (ℕ × ℕ), ∀ f : ℕ × ℕ → MvPolynomial (Fin 3) F,
        (∀ x ∈ s, VanishesOrder u j (d - m) (f x)) →
        VanishesOrder u j (d - m) (∑ x ∈ s, f x) := by
      intro s f hf α hα
      rw [map_sum, coeff_sum]
      exact Finset.sum_eq_zero fun x hx => hf x hx α hα
    apply hsum_van
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [homogeneousComponent_mul_eq]
    apply hsum_van
    intro y hy
    rw [Finset.mem_antidiagonal] at hy
    have hmul := vanishesOrder_mul (hA x.1 y.1 j) (hB x.2 y.2 j)
    exact vanishesOrder_mono (by omega) hmul
  one_mem' := fun m d j => by
    by_cases hm : m = 0
    · subst hm
      rw [Polynomial.coeff_one_zero]
      by_cases hd : d = 0
      · subst hd; exact vanishesOrder_zero u j _
      · rw [homogeneousComponent_eq_zero_of_isHomogeneous (isHomogeneous_one (Fin 3) F) hd]
        intro α _; simp
    · rw [Polynomial.coeff_one, if_neg hm, map_zero]
      intro α _; simp
  add_mem' := fun {A B} hA hB m d j => by
    rw [Polynomial.coeff_add, map_add]
    exact vanishesOrder_add (hA m d j) (hB m d j)
  zero_mem' := fun m d j => by
    rw [Polynomial.coeff_zero, map_zero]
    intro α _; simp
  algebraMap_mem' := fun c m d j => by
    have hcm : (algebraMap F (Polynomial (MvPolynomial (Fin 3) F)) c).coeff m =
        if m = 0 then C c else 0 := by
      change (Polynomial.C (C c)).coeff m = _
      rw [Polynomial.coeff_C]
    rw [hcm]
    split_ifs with hm
    · subst hm
      by_cases hd : d = 0
      · subst hd; exact vanishesOrder_zero u j _
      · rw [homogeneousComponent_eq_zero_of_isHomogeneous (isHomogeneous_C _ c) hd]
        intro α _; simp
    · rw [map_zero]; intro α _; simp

lemma monomial_mem_RSub {u : Fin 9 → F} {m d : ℕ} {g : MvPolynomial (Fin 3) F}
    (hgh : g.IsHomogeneous d) (hgv : ∀ j : Fin 9, VanishesOrder u j (d - m) g) :
    Polynomial.monomial m g ∈ RSub u := by
  intro m' d' j
  rw [Polynomial.coeff_monomial]
  split_ifs with hm
  · subst hm
    by_cases hd : d' = d
    · subst hd
      rw [homogeneousComponent_eq_self_of_isHomogeneous hgh]
      exact hgv j
    · rw [homogeneousComponent_eq_zero_of_isHomogeneous hgh hd]
      intro α _; simp
  · rw [map_zero]; intro α _; simp

/-- **Core Non-Finite-Generation Theorem**: `RSub u` is NOT a finitely generated `F`-algebra! -/
theorem not_finiteType_RSub (u : Fin 9 → F) (hu_ne : ∀ j, u j ≠ 0)
    (hu_inj : Function.Injective u) (hu_pow : ∀ n, 0 < n → (-(∏ j : Fin 9, u j)) ^ n ≠ 1) :
    ¬ Algebra.FiniteType F (RSub u) := by
  classical
  intro hft
  rcases hft.out with ⟨S, hS⟩
  let piecesOf (s : RSub u) : Finset (ℕ × ℕ × MvPolynomial (Fin 3) F) :=
    s.1.support.biUnion fun m =>
      (Finset.range ((s.1.coeff m).totalDegree + 1)).image fun d =>
        (m, d, homogeneousComponent d (s.1.coeff m))
  let G : Finset (ℕ × ℕ × MvPolynomial (Fin 3) F) :=
    (S.biUnion piecesOf).filter fun x => x.2.2 ≠ 0
  have hG_prop : ∀ x ∈ G,
      x.2.2 ≠ 0 ∧ x.2.2.IsHomogeneous x.2.1 ∧
      ∀ j : Fin 9, VanishesOrder u j (x.2.1 - x.1) x.2.2 := by
    intro x hx
    dsimp only [G] at hx
    rw [Finset.mem_filter, Finset.mem_biUnion] at hx
    rcases hx with ⟨⟨s, _, hs⟩, hne⟩
    dsimp only [piecesOf] at hs
    rw [Finset.mem_biUnion] at hs
    rcases hs with ⟨m, _, hd⟩
    rw [Finset.mem_image] at hd
    rcases hd with ⟨d, _, rfl⟩
    exact ⟨hne, homogeneousComponent_isHomogeneous d _, s.2 m d⟩
  have hG_weight : ∀ x ∈ G,
      (0 : ℤ) ≤ 3 * (x.1 : ℤ) - 2 * (x.2.1 : ℤ) ∧
      (3 * (x.1 : ℤ) - 2 * (x.2.1 : ℤ) = 0 →
        ∃ (c : F) (r : ℕ), x.1 = 2 * r ∧ x.2.1 = 3 * r ∧ x.2.2 = C c * cubicF F ^ r) := by
    intro x hx
    rcases hG_prop x hx with ⟨hne, hhom, hvan⟩
    have hbound := nodal_cubic_bound u hu_ne hu_inj hu_pow x.2.1 (x.2.1 - x.1) x.2.2 hne hhom hvan
    refine ⟨by omega, fun h0 => ?_⟩
    have hr : x.2.1 = 3 * (x.2.1 - x.1) := by omega
    rcases hbound.2 hr with ⟨c, hc⟩
    refine ⟨c, x.2.1 - x.1, by omega, hr, hc⟩
  let GSub : Subalgebra F (Polynomial (MvPolynomial (Fin 3) F)) :=
    Algebra.adjoin F (G.image (fun x => Polynomial.monomial x.1 x.2.2) : Set _)
  have hRSub_le : RSub u ≤ GSub := by
    intro H hH
    have hmem : (⟨H, hH⟩ : RSub u) ∈ Algebra.adjoin F (S : Set (RSub u)) := by
      rw [hS]; trivial
    have himg : (RSub u).val ⟨H, hH⟩ ∈
        (Algebra.adjoin F (S : Set (RSub u))).map (RSub u).val :=
      ⟨⟨H, hH⟩, hmem, rfl⟩
    rw [AlgHom.map_adjoin] at himg
    have hle : Algebra.adjoin F ((RSub u).val '' (S : Set (RSub u))) ≤ GSub := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨s, hsS, rfl⟩
      have hdecomp : s.1 = ∑ m ∈ s.1.support,
          ∑ d ∈ Finset.range ((s.1.coeff m).totalDegree + 1),
            Polynomial.monomial m (homogeneousComponent d (s.1.coeff m)) := by
        conv_lhs => rw [s.1.as_sum_support]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← map_sum]
        congr 1
        exact (sum_homogeneousComponent (s.1.coeff m)).symm
      rw [Subalgebra.val_apply, hdecomp]
      refine Subalgebra.sum_mem GSub fun m hm => Subalgebra.sum_mem GSub fun d hd => ?_
      by_cases h0 : homogeneousComponent d (s.1.coeff m) = 0
      · rw [h0, Polynomial.monomial_zero_right]; exact GSub.zero_mem
      · apply Algebra.subset_adjoin
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        refine ⟨(m, d, homogeneousComponent d (s.1.coeff m)), ?_, rfl⟩
        dsimp only [G]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_biUnion.mpr ⟨m, hm,
          Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩⟩, h0⟩
    exact hle himg
  set t := G.card
  let spanSet : Finset (MvPolynomial (Fin 3) F) :=
    G.image fun x => x.2.2 * cubicF F ^ ((3 * t + 1 - x.2.1) / 3)
  let SpanSub : Submodule F (MvPolynomial (Fin 3) F) :=
    Submodule.span F (spanSet : Set _)
  have hV_le_Span : VSub u (3 * t + 1) t ≤ SpanSub := by
    intro h hh
    have hmon_mem : Polynomial.monomial (2 * t + 1) h ∈ RSub u :=
      monomial_mem_RSub hh.1 (by rw [show 3 * t + 1 - (2 * t + 1) = t by omega]; exact hh.2)
    have hG_mem : Polynomial.monomial (2 * t + 1) h ∈ GSub := hRSub_le hmon_mem
    have hcoeff_in_span : ∀ P ∈ GSub,
        homogeneousComponent (3 * t + 1) (P.coeff (2 * t + 1)) ∈ SpanSub := by
      intro P hP
      let genSet : Set (Polynomial (MvPolynomial (Fin 3) F)) :=
        (G.image (fun x => Polynomial.monomial x.1 x.2.2) : Set _)
      have hP' : P ∈ Submodule.span F (Submonoid.closure genSet : Set _) := by
        have heq : (Algebra.adjoin F genSet).toSubmodule =
            Submodule.span F (Submonoid.closure genSet : Set _) :=
          Algebra.adjoin_eq_span F genSet
        rw [← heq]
        exact hP
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hP'
      · intro P hP_mon
        have hmon_struct : ∀ Q ∈ Submonoid.closure genSet,
            ∃ (m d : ℕ) (q : MvPolynomial (Fin 3) F),
              Q = Polynomial.monomial m q ∧ q.IsHomogeneous d ∧
              (0 : ℤ) ≤ 3 * (m : ℤ) - 2 * (d : ℤ) ∧
              (3 * (m : ℤ) - 2 * (d : ℤ) = 0 →
                ∃ (c : F) (r : ℕ), m = 2 * r ∧ d = 3 * r ∧ q = C c * cubicF F ^ r) ∧
              (3 * (m : ℤ) - 2 * (d : ℤ) = 1 →
                ∃ (c : F) (x : ℕ × ℕ × MvPolynomial (Fin 3) F), x ∈ G ∧
                  ∃ r : ℕ, d = x.2.1 + 3 * r ∧ q = C c * (x.2.2 * cubicF F ^ r)) := by
          intro Q hQ
          refine Submonoid.closure_induction ?_ ?_ ?_ hQ
          · intro y hy
            dsimp only [genSet] at hy
            simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
            rcases hy with ⟨x, hxG, rfl⟩
            rcases hG_prop x hxG with ⟨_, hhom, _⟩
            rcases hG_weight x hxG with ⟨hw0, hwz⟩
            refine ⟨x.1, x.2.1, x.2.2, rfl, hhom, hw0, hwz, fun _ => ?_⟩
            exact ⟨1, x, hxG, 0, by omega, by simp⟩
          · refine ⟨0, 0, 1, by simp, isHomogeneous_one _ _, by omega,
              fun _ => ⟨1, 0, rfl, rfl, by simp⟩, fun h => by omega⟩
          · rintro Q₁ Q₂ _ _ ⟨m₁, d₁, q₁, rfl, hh₁, hw₁, hz₁, ho₁⟩
              ⟨m₂, d₂, q₂, rfl, hh₂, hw₂, hz₂, ho₂⟩
            refine ⟨m₁ + m₂, d₁ + d₂, q₁ * q₂, by rw [Polynomial.monomial_mul_monomial],
              hh₁.mul hh₂, by omega, ?_, ?_⟩
            · intro h0
              rcases hz₁ (by omega) with ⟨c₁, r₁, rfl, rfl, rfl⟩
              rcases hz₂ (by omega) with ⟨c₂, r₂, rfl, rfl, rfl⟩
              refine ⟨c₁ * c₂, r₁ + r₂, by omega, by omega, ?_⟩
              rw [map_mul, pow_add]; ring
            · intro h1
              have hcases : (3 * (m₁ : ℤ) - 2 * (d₁ : ℤ) = 1 ∧ 3 * (m₂ : ℤ) - 2 * (d₂ : ℤ) = 0) ∨
                  (3 * (m₁ : ℤ) - 2 * (d₁ : ℤ) = 0 ∧ 3 * (m₂ : ℤ) - 2 * (d₂ : ℤ) = 1) := by omega
              rcases hcases with ⟨h11, h20⟩ | ⟨h10, h21⟩
              · rcases ho₁ h11 with ⟨c₁, x, hxG, r₁, hd₁, rfl⟩
                rcases hz₂ h20 with ⟨c₂, r₂, _, rfl, rfl⟩
                refine ⟨c₁ * c₂, x, hxG, r₁ + r₂, by omega, ?_⟩
                rw [map_mul, pow_add]; ring
              · rcases hz₁ h10 with ⟨c₁, r₁, _, rfl, rfl⟩
                rcases ho₂ h21 with ⟨c₂, x, hxG, r₂, hd₂, rfl⟩
                refine ⟨c₁ * c₂, x, hxG, r₁ + r₂, by omega, ?_⟩
                rw [map_mul, pow_add]; ring
        rcases hmon_struct P hP_mon with ⟨m, d, q, rfl, hqh, _, _, hq1⟩
        rw [Polynomial.coeff_monomial]
        split_ifs with hm
        · subst hm
          by_cases hd : 3 * t + 1 = d
          · subst hd
            rw [homogeneousComponent_eq_self_of_isHomogeneous hqh]
            rcases hq1 (by omega) with ⟨c, x, hxG, r, hdr, rfl⟩
            have hr_eq : r = (3 * t + 1 - x.2.1) / 3 := by omega
            rw [hr_eq, ← smul_eq_C_mul]
            refine Submodule.smul_mem SpanSub c (Submodule.subset_span ?_)
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxG, rfl⟩)
          · rw [homogeneousComponent_eq_zero_of_isHomogeneous hqh hd]
            exact SpanSub.zero_mem
        · rw [map_zero]; exact SpanSub.zero_mem
      · rw [Polynomial.coeff_zero, map_zero]; exact SpanSub.zero_mem
      · intro x y _ _ hx hy
        rw [Polynomial.coeff_add, map_add]; exact SpanSub.add_mem hx hy
      · intro c x _ hx
        rw [Polynomial.coeff_smul, map_smul]; exact SpanSub.smul_mem c hx
    have hcomp := hcoeff_in_span (Polynomial.monomial (2 * t + 1) h) hG_mem
    rw [Polynomial.coeff_monomial, if_pos rfl, homogeneousComponent_eq_self_of_isHomogeneous hh.1] at hcomp
    exact hcomp
  rcases exists_subspace_VSub_finrank u hu_ne t with ⟨U, hUV, hfinU, hU_ge⟩
  have hU_le_Span : U ≤ SpanSub := le_trans hUV hV_le_Span
  haveI : FiniteDimensional F SpanSub :=
    FiniteDimensional.span_of_finite F (Finset.finite_toSet spanSet)
  have hSpan_le : Module.finrank F SpanSub ≤ t := by
    calc Module.finrank F SpanSub
        ≤ spanSet.card := finrank_span_finset_le_card spanSet
      _ ≤ G.card := Finset.card_image_le
      _ = t := rfl
  have hU_le : Module.finrank F U ≤ Module.finrank F SpanSub :=
    Submodule.finrank_mono hU_le_Span
  omega

end AbstractAlgebra

/-! ### Part 5: Linear forms, birational equivalence, and `RatFunc k` descent -/

section LinearForms

variable {F : Type} [Field F]

/-- The 3 linear forms `z_r = ∑_{j : Fin 9} pt u j r * y_j` in `F[y_0, ..., y_8]`. -/
noncomputable def zPoly (u : Fin 9 → F) (r : Fin 3) : MvPolynomial (Fin 9) F :=
  ∑ j : Fin 9, C (pt u j r) * X j

lemma ptMat_det_ne_zero {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0)
    {a b c : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (ptMat u a b c).det ≠ 0 := by
  rw [ptMat_det]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact neg_ne_zero.mpr (hu_prod3 a b c)
  · exact sub_ne_zero.mpr (fun h => hab (hu_inj h.symm))
  · exact sub_ne_zero.mpr (fun h => hac (hu_inj h.symm))
  · exact sub_ne_zero.mpr (fun h => hbc (hu_inj h.symm))

/-- Any subset `S ⊆ Fin 9` containing 3 distinct indices gives an injective evaluation map
`F[Z_0, Z_1, Z_2] → F[y_0, ..., y_8]`, `Z_r ↦ ∑ j ∈ S, pt u j r * y_j`. -/
lemma zPoly_subset_injective {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0)
    (S : Finset (Fin 9)) {a b c : Fin 9}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (aeval (fun r : Fin 3 => ∑ j ∈ S, C (pt u j r) * X j) :
      MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 9) F) := by
  have hMdet : IsUnit (ptMat u a b c).det :=
    isUnit_iff_ne_zero.mpr (ptMat_det_ne_zero hu_inj hu_prod3 hab hac hbc)
  obtain ⟨N, hMN⟩ : ∃ N : Matrix (Fin 3) (Fin 3) F, ptMat u a b c * N = 1 :=
    ⟨(ptMat u a b c)⁻¹, Matrix.mul_nonsing_inv (ptMat u a b c) hMdet⟩
  let ev : MvPolynomial (Fin 9) F →ₐ[F] MvPolynomial (Fin 3) F :=
    aeval (fun j : Fin 9 =>
      if j = a then X 0 else if j = b then X 1 else if j = c then X 2 else 0)
  let invMap : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 3) F :=
    aeval (fun q : Fin 3 => ∑ s : Fin 3, C (N q s) * X s)
  have hsub : ({a, b, c} : Finset (Fin 9)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsum_ev : ∀ r : Fin 3,
      ev (∑ j ∈ S, C (pt u j r) * X j) = ∑ q : Fin 3, C (ptMat u a b c r q) * X q := by
    intro r
    rw [map_sum]
    have hev_term : ∀ j : Fin 9, ev (C (pt u j r) * X j) =
        C (pt u j r) * (if j = a then X 0 else if j = b then X 1 else if j = c then X 2 else 0) := by
      intro j; rw [map_mul, aeval_C, algebraMap_eq, aeval_X]
    simp_rw [hev_term]
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton, Fin.sum_univ_three]
      rw [if_pos rfl, if_neg hab.symm, if_pos rfl, if_neg hac.symm, if_neg hbc.symm, if_pos rfl]
      change C (pt u a r) * X 0 + (C (pt u b r) * X 1 + C (pt u c r) * X 2) =
        C (pt u a r) * X 0 + C (pt u b r) * X 1 + C (pt u c r) * X 2
      rw [add_assoc]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [if_neg hx.1, if_neg hx.2.1, if_neg hx.2.2, mul_zero]
  have hcomp : (invMap.comp (ev.comp (aeval (fun r : Fin 3 => ∑ j ∈ S, C (pt u j r) * X j)))) =
      AlgHom.id F (MvPolynomial (Fin 3) F) := by
    refine MvPolynomial.algHom_ext fun r => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, AlgHom.id_apply, hsum_ev r, map_sum]
    have hinv_term : ∀ q : Fin 3,
        invMap (C (ptMat u a b c r q) * X q) =
          ∑ s : Fin 3, C (ptMat u a b c r q) * (C (N q s) * X s) := by
      intro q
      rw [map_mul, aeval_C, algebraMap_eq, aeval_X, Finset.mul_sum]
    simp_rw [hinv_term]
    rw [Finset.sum_comm]
    have hterm : ∀ s : Fin 3, ∑ q : Fin 3, C (ptMat u a b c r q) * (C (N q s) * X s) =
        C ((ptMat u a b c * N) r s) * X s := by
      intro s
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, ← C_mul]
    simp_rw [hterm, hMN, Matrix.one_apply]
    rw [Finset.sum_eq_single r]
    · rw [if_pos rfl, C_1, one_mul]
    · intro s _ hsr; rw [if_neg (Ne.symm hsr), C_0, zero_mul]
    · intro h; exact (h (Finset.mem_univ r)).elim
  intro p q hpq
  have h1 := AlgHom.congr_fun hcomp p
  have h2 := AlgHom.congr_fun hcomp q
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at h1 h2
  rw [← h1, ← h2]
  exact congr_arg (fun x => invMap (ev x)) hpq

private lemma scaleShift4_injective (F : Type) [Field F] :
    Function.Injective (aeval (![X 0, X 0 * X 1, X 0 * X 2, X 0 * X 3] :
      Fin 4 → MvPolynomial (Fin 4) F) : MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin 4) F) := by
  intro p q hpq
  let fwd (α : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
    Finsupp.single (0 : Fin 4) (α 0 + α 1 + α 2 + α 3) +
    Finsupp.single (1 : Fin 4) (α 1) + Finsupp.single (2 : Fin 4) (α 2) +
    Finsupp.single (3 : Fin 4) (α 3)
  have hfwd_inj : Function.Injective fwd := by
    intro α β h
    have h0 := congr_arg (fun f : Fin 4 →₀ ℕ => f 0) h
    have h1 := congr_arg (fun f : Fin 4 →₀ ℕ => f 1) h
    have h2 := congr_arg (fun f : Fin 4 →₀ ℕ => f 2) h
    have h3 := congr_arg (fun f : Fin 4 →₀ ℕ => f 3) h
    simp only [fwd, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, add_zero, zero_add] at h0 h1 h2 h3
    ext i; fin_cases i <;> simp <;> omega
  have hcoeff : ∀ r : MvPolynomial (Fin 4) F, ∀ α : Fin 4 →₀ ℕ,
      (aeval (![X 0, X 0 * X 1, X 0 * X 2, X 0 * X 3] : Fin 4 → MvPolynomial (Fin 4) F) r).coeff
        (fwd α) = r.coeff α := by
    intro r α
    induction r using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [aeval_monomial, algebraMap_eq,
        Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      have hmon : C c * (X 0 ^ m 0 * (X 0 * X 1) ^ m 1 * (X 0 * X 2) ^ m 2 * (X 0 * X 3) ^ m 3) =
          monomial (fwd m) c := by
        rw [monomial_eq,
          Finsupp.prod_of_support_subset (fwd m) (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_four]
        simp only [fwd, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, add_zero, zero_add]
        ring
      rw [hmon, coeff_monomial, coeff_monomial]
      by_cases hmα : m = α
      · rw [if_pos (congr_arg fwd hmα), if_pos hmα]
      · rw [if_neg (fun h => hmα (hfwd_inj h)), if_neg hmα]
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, coeff_add, coeff_add, hp₁, hp₂]
  ext α
  rw [← hcoeff p α, ← hcoeff q α, hpq]

private lemma shiftPoly_totalDegree_le (u : Fin 9 → F) {d : ℕ} (j : Fin 9)
    {g : MvPolynomial (Fin 3) F} (hgh : g.IsHomogeneous d) :
    (shiftPoly u j g).totalDegree ≤ d := by
  rw [g.as_sum, map_sum]
  refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun m hm => ?_)
  have hmd : m 0 + m 1 + m 2 = d := by
    rw [← fin3_degree]
    exact isHomogeneous_coeff_support hgh hm
  rw [shiftPoly, aeval_monomial, algebraMap_eq,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_three]
  have htd : ∀ i : Fin 3, ((C (pt u j i) + X i : MvPolynomial (Fin 3) F) ^ m i).totalDegree ≤ m i := by
    intro i
    have h1 : (C (pt u j i) + X i : MvPolynomial (Fin 3) F).totalDegree ≤ 1 := by
      refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
      · rw [totalDegree_C]; omega
      · rw [totalDegree_X]
    calc ((C (pt u j i) + X i : MvPolynomial (Fin 3) F) ^ m i).totalDegree
        ≤ m i * (C (pt u j i) + X i : MvPolynomial (Fin 3) F).totalDegree := totalDegree_pow _ _
      _ ≤ m i * 1 := Nat.mul_le_mul_left _ h1
      _ = m i := mul_one _
  calc ((C (g.coeff m) : MvPolynomial (Fin 3) F) *
          ((C (pt u j 0) + X 0) ^ m 0 * (C (pt u j 1) + X 1) ^ m 1 *
            (C (pt u j 2) + X 2) ^ m 2)).totalDegree
      ≤ (C (g.coeff m) : MvPolynomial (Fin 3) F).totalDegree +
          ((C (pt u j 0) + X 0 : MvPolynomial (Fin 3) F) ^ m 0 * (C (pt u j 1) + X 1) ^ m 1 *
            (C (pt u j 2) + X 2) ^ m 2).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + (((C (pt u j 0) + X 0 : MvPolynomial (Fin 3) F) ^ m 0 *
            (C (pt u j 1) + X 1) ^ m 1).totalDegree +
          ((C (pt u j 2) + X 2 : MvPolynomial (Fin 3) F) ^ m 2).totalDegree) := by
        rw [totalDegree_C]; exact Nat.add_le_add_left (totalDegree_mul _ _) _
    _ ≤ (((C (pt u j 0) + X 0 : MvPolynomial (Fin 3) F) ^ m 0).totalDegree +
          ((C (pt u j 1) + X 1 : MvPolynomial (Fin 3) F) ^ m 1).totalDegree) + m 2 := by
        rw [zero_add]; exact Nat.add_le_add (totalDegree_mul _ _) (htd 2)
    _ ≤ (m 0 + m 1) + m 2 := Nat.add_le_add_right (Nat.add_le_add (htd 0) (htd 1)) _
    _ = d := hmd

private lemma homog_expand_4var (u : Fin 9 → F) {d : ℕ} (j : Fin 9)
    {g : MvPolynomial (Fin 3) F} (hgh : g.IsHomogeneous d) :
    aeval (fun r : Fin 3 => C (pt u j r) * X 0 + X r.succ : Fin 3 → MvPolynomial (Fin 4) F) g =
      ∑ e ∈ Finset.range (d + 1),
        X 0 ^ (d - e) * rename Fin.succ (homogeneousComponent e (shiftPoly u j g)) := by
  let ψ4 : MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin 4) F :=
    aeval (![X 0, X 0 * X 1, X 0 * X 2, X 0 * X 3] : Fin 4 → MvPolynomial (Fin 4) F)
  apply scaleShift4_injective F
  have hψ4_succ : ∀ r : Fin 3, ψ4 (X r.succ) = X 0 * X r.succ := by
    intro r; fin_cases r <;> simp [ψ4]
  have hψ4_hom : ∀ (e : ℕ) (p : MvPolynomial (Fin 3) F), p.IsHomogeneous e →
      ψ4 (rename Fin.succ p) = X 0 ^ e * rename Fin.succ p := by
    intro e p hp
    rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hαe : α 0 + α 1 + α 2 = e := by
      rw [← fin3_degree]; exact isHomogeneous_coeff_support hp hα
    rw [rename_monomial, aeval_monomial, algebraMap_eq, monomial_eq]
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three]
    rw [show (Fin.succ (0 : Fin 3) : Fin 4) = 1 from rfl,
      show (Fin.succ (1 : Fin 3) : Fin 4) = 2 from rfl,
      show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
    simp only [ψ4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_pow]
    rw [← hαe]; ring
  have hlhs : ψ4 (aeval (fun r : Fin 3 => C (pt u j r) * X 0 + X r.succ :
      Fin 3 → MvPolynomial (Fin 4) F) g) = X 0 ^ d * rename Fin.succ (shiftPoly u j g) := by
    have hcomp1 : ψ4.comp (aeval (fun r : Fin 3 => C (pt u j r) * X 0 + X r.succ :
        Fin 3 → MvPolynomial (Fin 4) F)) =
        aeval (fun r : Fin 3 => X 0 * (C (pt u j r) + X r.succ : MvPolynomial (Fin 4) F)) := by
      refine MvPolynomial.algHom_ext fun r => ?_
      simp only [AlgHom.comp_apply, aeval_X, map_add, map_mul, hψ4_succ]
      have hψ40 : ψ4 (X 0) = X 0 := by simp [ψ4]
      have hψ4C : ψ4 (C (pt u j r)) = C (pt u j r) := by simp [ψ4]
      rw [hψ40, hψ4C]; ring
    have hcomp2 : (rename (Fin.succ : Fin 3 → Fin 4)).comp (shiftPoly u j) =
        aeval (fun r : Fin 3 => C (pt u j r) + X r.succ : Fin 3 → MvPolynomial (Fin 4) F) := by
      refine MvPolynomial.algHom_ext fun r => ?_
      rw [AlgHom.comp_apply, shiftPoly, aeval_X, map_add, rename_C, rename_X, aeval_X]
    rw [← AlgHom.comp_apply, hcomp1]
    have hren : rename Fin.succ (shiftPoly u j g) =
        aeval (fun r : Fin 3 => C (pt u j r) + X r.succ : Fin 3 → MvPolynomial (Fin 4) F) g := by
      exact AlgHom.congr_fun hcomp2 g
    rw [hren, g.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd : m 0 + m 1 + m 2 = d := by
      rw [← fin3_degree]; exact isHomogeneous_coeff_support hgh hm
    simp only [aeval_monomial, algebraMap_eq]
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [mul_pow]
    rw [← hmd]; ring
  have hrhs : ψ4 (∑ e ∈ Finset.range (d + 1),
      X 0 ^ (d - e) * rename Fin.succ (homogeneousComponent e (shiftPoly u j g))) =
      X 0 ^ d * rename Fin.succ (shiftPoly u j g) := by
    rw [map_sum]
    have hterm : ∀ e ∈ Finset.range (d + 1),
        ψ4 (X 0 ^ (d - e) * rename Fin.succ (homogeneousComponent e (shiftPoly u j g))) =
        X 0 ^ d * rename Fin.succ (homogeneousComponent e (shiftPoly u j g)) := by
      intro e he
      rw [Finset.mem_range] at he
      rw [map_mul, map_pow, show ψ4 (X 0) = X 0 by simp [ψ4],
        hψ4_hom e _ (homogeneousComponent_isHomogeneous e _), ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by omega)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum]
    congr 2
    have htd := shiftPoly_totalDegree_le u j hgh
    conv_rhs => rw [← sum_homogeneousComponent (shiftPoly u j g)]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right htd 1)) fun e _ he => ?_
    rw [Finset.mem_range, not_lt] at he
    ext α
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with hα
    · refine Classical.byContradiction fun hne => ?_
      have hle : α.degree ≤ (shiftPoly u j g).totalDegree := by
        rw [degree_eq_sum]
        exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ c => c) (mem_support_iff.mpr hne)
      omega
    · rfl
  rw [hlhs, hrhs]

private lemma aeval_z_erase_no_j (u : Fin 9 → F) (j : Fin 9) (p : MvPolynomial (Fin 3) F) :
    ∀ β ∈ (aeval (fun r : Fin 3 => ∑ l ∈ Finset.univ.erase j, C (pt u l r) * X l) p).support,
      β j = 0 := by
  let z' : Fin 3 → MvPolynomial (Fin 9) F :=
    fun r => ∑ l ∈ Finset.univ.erase j, C (pt u l r) * X l
  change ∀ β ∈ (aeval z' p).support, β j = 0
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro β hβ
    rw [aeval_C, algebraMap_eq, ← monomial_zero'] at hβ
    have h0 := Finset.mem_singleton.mp (support_monomial_subset hβ); subst h0; simp
  | add p₁ p₂ h₁ h₂ =>
    intro β hβ
    rw [map_add] at hβ
    rcases Finset.mem_union.mp (support_add hβ) with h | h
    · exact h₁ β h
    · exact h₂ β h
  | mul_X p₁ r hp₁ =>
    intro β hβ
    rw [map_mul, aeval_X] at hβ
    rcases Finset.mem_add.mp (support_mul _ _ hβ) with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
    rw [Finsupp.add_apply, hp₁ β₁ hβ₁, zero_add]
    rcases Finset.mem_biUnion.mp (support_sum hβ₂) with ⟨l, hl, hβ₂l⟩
    rcases Finset.mem_add.mp (support_mul _ _ hβ₂l) with ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩
    rw [← monomial_zero'] at hγ₁
    have h0 := Finset.mem_singleton.mp (support_monomial_subset hγ₁)
    rw [support_X, Finset.mem_singleton] at hγ₂
    subst h0; subst hγ₂
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    simp [Finsupp.single_apply, hlj]

private lemma coeff_X_pow_mul' {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ F) (j : σ) (n : ℕ)
    (α : σ →₀ ℕ) :
    (X j ^ n * p).coeff α = if n ≤ α j then p.coeff (α - Finsupp.single j n) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial, coeff_monomial]
    have hiff : Finsupp.single j n + d = α ↔ n ≤ α j ∧ d = α - Finsupp.single j n := by
      constructor
      · rintro rfl
        refine ⟨by simp [Finsupp.single_apply], ?_⟩
        ext l; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hlj : j = l <;> simp [hlj]
      · rintro ⟨hle, rfl⟩
        ext l; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hlj : j = l
        · subst hlj; simp; omega
        · simp [hlj]
    by_cases h : n ≤ α j
    · rw [if_pos h]
      by_cases hd : d = α - Finsupp.single j n
      · rw [if_pos (hiff.mpr ⟨h, hd⟩), if_pos hd]
      · rw [if_neg (fun heq => hd (hiff.mp heq).2), if_neg hd]
    · rw [if_neg h, if_neg (fun heq => h (hiff.mp heq).1)]
  | add p₁ p₂ h₁ h₂ =>
    rw [mul_add, coeff_add, coeff_add, h₁, h₂]
    split_ifs <;> simp

/-- **Equivalence between `y_j`-degree `≤ m` and vanishing order `≥ d - m` at `P_j`**. -/
lemma y_deg_le_iff_vanishesOrder {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0)
    {d m : ℕ} (j : Fin 9) {g : MvPolynomial (Fin 3) F} (hgh : g.IsHomogeneous d) :
    (∀ α ∈ (aeval (zPoly u) g).support, α j ≤ m) ↔ VanishesOrder u j (d - m) g := by
  let z' : Fin 3 → MvPolynomial (Fin 9) F :=
    fun r => ∑ l ∈ Finset.univ.erase j, C (pt u l r) * X l
  have hz'_no_j : ∀ p : MvPolynomial (Fin 3) F, ∀ β ∈ (aeval z' p).support, β j = 0 :=
    aeval_z_erase_no_j u j
  have hexpand : aeval (zPoly u) g =
      ∑ e ∈ Finset.range (d + 1),
        X j ^ (d - e) * aeval z' (homogeneousComponent e (shiftPoly u j g)) := by
    let σ : MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin 9) F :=
      aeval (Fin.cons (X j) z')
    have hcomp : σ.comp (aeval (fun r : Fin 3 => C (pt u j r) * X 0 + X r.succ :
        Fin 3 → MvPolynomial (Fin 4) F)) = aeval (zPoly u) := by
      refine MvPolynomial.algHom_ext fun r => ?_
      simp only [AlgHom.comp_apply, aeval_X, map_add, map_mul, aeval_C, algebraMap_eq, σ,
        Fin.cons_zero, Fin.cons_succ, z', zPoly]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hcomp_ren : σ.comp (rename (Fin.succ : Fin 3 → Fin 4)) = aeval z' := by
      refine MvPolynomial.algHom_ext fun r => ?_
      simp [σ]
    have h1 := congr_arg σ (homog_expand_4var u j hgh)
    rw [← AlgHom.comp_apply, hcomp] at h1
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, map_pow, show σ (X 0) = X j by simp [σ]]
    congr 1
    exact AlgHom.congr_fun hcomp_ren _
  have hcoeff_j : ∀ (e : ℕ) (_ : e ≤ d) (γ : Fin 9 →₀ ℕ), γ j = 0 →
      (aeval (zPoly u) g).coeff (γ + Finsupp.single j (d - e)) =
        (aeval z' (homogeneousComponent e (shiftPoly u j g))).coeff γ := by
    intro e hed γ hγj
    rw [hexpand, ← lcoeff_apply, map_sum]
    rw [Finset.sum_eq_single e]
    · rw [lcoeff_apply, coeff_X_pow_mul']
      have hge : d - e ≤ (γ + Finsupp.single j (d - e)) j := by simp [hγj]
      rw [if_pos hge]
      congr 1
      ext l
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      by_cases hlj : j = l <;> simp [hlj, hγj]
    · intro e' he' hne
      rw [Finset.mem_range] at he'
      rw [lcoeff_apply, coeff_X_pow_mul']
      split_ifs with hge
      · refine Classical.byContradiction fun h0 => ?_
        have hmem := mem_support_iff.mpr h0
        have h0j := hz'_no_j _ _ hmem
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, hγj, zero_add,
          ↓reduceIte] at h0j
        simp only [Finsupp.add_apply, Finsupp.single_apply, hγj, zero_add, ↓reduceIte] at hge
        omega
      · rfl
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  -- Pick 3 distinct indices in Finset.univ.erase j
  have h3 : ∃ a b c : Fin 9, a ∈ Finset.univ.erase j ∧ b ∈ Finset.univ.erase j ∧
      c ∈ Finset.univ.erase j ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    fin_cases j
    · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rcases h3 with ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  have hz'_inj : Function.Injective (aeval z') :=
    zPoly_subset_injective hu_inj hu_prod3 (Finset.univ.erase j) ha hb hc hab hac hbc
  rw [vanishesOrder_iff_homogeneousComponent]
  constructor
  · intro hdeg e he
    apply hz'_inj
    rw [map_zero]
    ext γ
    rw [coeff_zero]
    by_cases hγj : γ j = 0
    · rw [← hcoeff_j e (by omega) γ hγj]
      refine Classical.byContradiction fun hne => ?_
      have hle := hdeg _ (mem_support_iff.mpr hne)
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hγj, zero_add] at hle
      omega
    · refine Classical.byContradiction fun hne => ?_
      exact hγj (hz'_no_j _ γ (mem_support_iff.mpr hne))
  · intro hvan α hα
    rw [hexpand] at hα
    rcases Finset.mem_biUnion.mp (support_sum hα) with ⟨e, he, hαe⟩
    rw [Finset.mem_range] at he
    have hege : d - m ≤ e := by
      refine le_of_not_lt fun hlt => ?_
      rw [hvan e hlt, map_zero, mul_zero, support_zero] at hαe
      exact Finset.not_mem_empty _ hαe
    rcases Finset.mem_add.mp (support_mul _ _ hαe) with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
    have hβ₁_eq : β₁ = Finsupp.single j (d - e) := by
      rw [X_pow_eq_monomial] at hβ₁
      exact Finset.mem_singleton.mp (support_monomial_subset hβ₁)
    have hβ₂j : β₂ j = 0 := hz'_no_j _ β₂ hβ₂
    rw [Finsupp.add_apply, hβ₁_eq, Finsupp.single_apply, if_pos rfl, hβ₂j, add_zero]
    omega

private noncomputable def changeVarsYFwd (u : Fin 9 → F) :
    MvPolynomial (Fin 9) F →ₐ[F] MvPolynomial (Fin 9) F :=
  aeval fun i : Fin 9 =>
    if h : i.val < 3 then zPoly u ⟨i.val, h⟩ else X i

private noncomputable def changeVarsYBwd (u : Fin 9 → F) (N : Matrix (Fin 3) (Fin 3) F) :
    MvPolynomial (Fin 9) F →ₐ[F] MvPolynomial (Fin 9) F :=
  aeval fun i : Fin 9 =>
    if h : i.val < 3 then
      ∑ r : Fin 3, C (N ⟨i.val, h⟩ r) *
        (X ⟨r.val, lt_trans r.isLt (by decide)⟩ -
          ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val), C (pt u j r) * X j)
    else X i

private lemma zPoly_split_head_tail (u : Fin 9 → F) (r : Fin 3) :
    zPoly u r =
      (∑ q : Fin 3, C (ptMat u 0 1 2 r q) * X ⟨q.val, lt_trans q.isLt (by decide)⟩) +
      ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val), C (pt u j r) * X j := by
  rw [zPoly]
  have hpart : (Finset.univ : Finset (Fin 9)) =
      ({0, 1, 2} : Finset (Fin 9)) ∪ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val) := by
    ext l; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
    fin_cases l <;> simp
  have hdisj : Disjoint ({0, 1, 2} : Finset (Fin 9))
      (Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val)) := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl2
    rcases hl1 with rfl | rfl | rfl <;> omega
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  refine congr_arg (· + _) ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_three]
  change C (pt u 0 r) * X 0 + (C (pt u 1 r) * X 1 + C (pt u 2 r) * X 2) =
    C (pt u 0 r) * X 0 + C (pt u 1 r) * X 1 + C (pt u 2 r) * X 2
  rw [add_assoc]

/-- Explicit `F`-algebra automorphism of `F[y_0, ..., y_8]` sending
`X 0 ↦ z_0, X 1 ↦ z_1, X 2 ↦ z_2` and `X j ↦ X j` for `j ≥ 3`. -/
noncomputable def changeVarsY {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0) :
    MvPolynomial (Fin 9) F ≃ₐ[F] MvPolynomial (Fin 9) F :=
  have hMdet : IsUnit (ptMat u 0 1 2).det :=
    isUnit_iff_ne_zero.mpr (ptMat_det_ne_zero hu_inj hu_prod3 (by decide) (by decide) (by decide))
  let N : Matrix (Fin 3) (Fin 3) F := (ptMat u 0 1 2)⁻¹
  have hMM : ptMat u 0 1 2 * N = 1 := Matrix.mul_nonsing_inv (ptMat u 0 1 2) hMdet
  have hM'M : N * ptMat u 0 1 2 = 1 := Matrix.nonsing_inv_mul (ptMat u 0 1 2) hMdet
  have h_bwd_fwd : (changeVarsYBwd u N).comp (changeVarsYFwd u) = AlgHom.id F _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, changeVarsYFwd, aeval_X]
    split_ifs with hi
    · rw [zPoly_split_head_tail u ⟨i.val, hi⟩, map_add, map_sum, map_sum]
      have htail : ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val),
          changeVarsYBwd u N (C (pt u j ⟨i.val, hi⟩) * X j) =
          ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val),
            C (pt u j ⟨i.val, hi⟩) * X j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj3 : ¬ j.val < 3 := by have := (Finset.mem_filter.mp hj).2; omega
        rw [map_mul, changeVarsYBwd, aeval_C, algebraMap_eq, aeval_X, dif_neg hj3]
      rw [htail]
      have hhead : ∑ q : Fin 3,
          changeVarsYBwd u N (C (ptMat u 0 1 2 ⟨i.val, hi⟩ q) * X ⟨q.val, lt_trans q.isLt (by decide)⟩) =
          X i - ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val),
            C (pt u j ⟨i.val, hi⟩) * X j := by
        have hstep : ∀ q : Fin 3,
            changeVarsYBwd u N (C (ptMat u 0 1 2 ⟨i.val, hi⟩ q) * X ⟨q.val, lt_trans q.isLt (by decide)⟩) =
            ∑ r : Fin 3, C (ptMat u 0 1 2 ⟨i.val, hi⟩ q) * (C (N q r) *
              (X ⟨r.val, lt_trans r.isLt (by decide)⟩ -
                ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val), C (pt u j r) * X j)) := by
          intro q
          rw [map_mul, changeVarsYBwd, aeval_C, algebraMap_eq, aeval_X, dif_pos q.isLt, Finset.mul_sum]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        have hterm : ∀ r : Fin 3,
            ∑ q : Fin 3, C (ptMat u 0 1 2 ⟨i.val, hi⟩ q) * (C (N q r) *
              (X ⟨r.val, lt_trans r.isLt (by decide)⟩ -
                ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val), C (pt u j r) * X j)) =
            C ((ptMat u 0 1 2 * N) ⟨i.val, hi⟩ r) *
              (X ⟨r.val, lt_trans r.isLt (by decide)⟩ -
                ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val), C (pt u j r) * X j) := by
          intro r
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← mul_assoc, ← C_mul]
        simp_rw [hterm, hMM, Matrix.one_apply]
        rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin 3)]
        · rw [if_pos rfl, C_1, one_mul]
        · intro r _ hri; rw [if_neg (Ne.symm hri), C_0, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hhead, sub_add_cancel]
    · rw [changeVarsYBwd, aeval_X, dif_neg hi]
  have h_fwd_bwd : (changeVarsYFwd u).comp (changeVarsYBwd u N) = AlgHom.id F _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, changeVarsYBwd, aeval_X]
    split_ifs with hi
    · rw [map_sum]
      have hterm : ∀ r : Fin 3,
          changeVarsYFwd u (C (N ⟨i.val, hi⟩ r) * (X ⟨r.val, lt_trans r.isLt (by decide)⟩ -
            ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val), C (pt u j r) * X j)) =
          ∑ q : Fin 3, C (N ⟨i.val, hi⟩ r) *
            (C (ptMat u 0 1 2 r q) * X ⟨q.val, lt_trans q.isLt (by decide)⟩) := by
        intro r
        rw [map_mul, map_sub, map_sum]
        have htail : ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val),
            changeVarsYFwd u (C (pt u j r) * X j) =
            ∑ j ∈ Finset.univ.filter (fun l : Fin 9 => 3 ≤ l.val), C (pt u j r) * X j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj3 : ¬ j.val < 3 := by have := (Finset.mem_filter.mp hj).2; omega
          rw [map_mul, changeVarsYFwd, aeval_C, algebraMap_eq, aeval_X, dif_neg hj3]
        have hhead : changeVarsYFwd u (X ⟨r.val, lt_trans r.isLt (by decide)⟩) = zPoly u r := by
          rw [changeVarsYFwd, aeval_X, dif_pos r.isLt]
        rw [htail, hhead, zPoly_split_head_tail u r, add_sub_cancel_right, changeVarsYFwd, aeval_C,
          algebraMap_eq, Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hterm2 : ∀ q : Fin 3,
          ∑ r : Fin 3, C (N (⟨i.val, hi⟩ : Fin 3) r) *
            (C (ptMat u 0 1 2 r q) * X (⟨q.val, lt_trans q.isLt (by decide)⟩ : Fin 9)) =
          C ((N * ptMat u 0 1 2) (⟨i.val, hi⟩ : Fin 3) q) *
            X (⟨q.val, lt_trans q.isLt (by decide)⟩ : Fin 9) := by
        intro q
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc, ← C_mul]
      simp_rw [hterm2, hM'M, Matrix.one_apply]
      rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin 3)]
      · rw [if_pos rfl, C_1, one_mul]
      · intro q _ hqi; rw [if_neg (Ne.symm hqi), C_0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [changeVarsYFwd, aeval_X, dif_neg hi]
  AlgEquiv.ofAlgHom (changeVarsYFwd u) (changeVarsYBwd u N) h_fwd_bwd h_bwd_fwd

private lemma changeVarsY_apply {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0) (p : MvPolynomial (Fin 9) F) :
    changeVarsY hu_inj hu_prod3 p = changeVarsYFwd u p := by
  dsimp only [changeVarsY, AlgEquiv.ofAlgHom, AlgEquiv.coe_mk, Equiv.coe_fn_mk]

end LinearForms

section BirationalAndSubfield

variable {F : Type} [Field F]

/-- The product `v = s_0 * s_1 * ... * s_8` in `F[y_0..y_8, s_0..s_8]`. -/
noncomputable def vPoly (F : Type) [Field F] : MvPolynomial (Fin 9 ⊕ Fin 9) F :=
  ∏ j : Fin 9, X (Sum.inr j)

/-- The linear forms `z_r` embedded in `F[y_0..y_8, s_0..s_8]` on the `Sum.inl` variables. -/
noncomputable def zPolyInl (u : Fin 9 → F) (r : Fin 3) : MvPolynomial (Fin 9 ⊕ Fin 9) F :=
  rename Sum.inl (zPoly u r)

/-- The `F`-algebra homomorphism `φ : (F[Z_0, Z_1, Z_2])[V] → F[y_0..y_8, s_0..s_8]`
sending `Z_r ↦ z_r(y)` and `V ↦ s_0 * ... * s_8`. -/
noncomputable def phiMap (u : Fin 9 → F) :
    Polynomial (MvPolynomial (Fin 3) F) →ₐ[F] MvPolynomial (Fin 9 ⊕ Fin 9) F :=
  { Polynomial.eval₂RingHom (aeval (zPolyInl u)).toRingHom (vPoly F) with
    commutes' := fun c => by
      change Polynomial.eval₂ (aeval (zPolyInl u)).toRingHom (vPoly F) (Polynomial.C (C c)) = C c
      simp }

lemma phiMap_monomial (u : Fin 9 → F) (m : ℕ) (g : MvPolynomial (Fin 3) F) :
    phiMap u (Polynomial.monomial m g) = rename Sum.inl (aeval (zPoly u) g) * vPoly F ^ m := by
  change Polynomial.eval₂ (aeval (zPolyInl u)).toRingHom (vPoly F) (Polynomial.monomial m g) = _
  rw [Polynomial.eval₂_monomial]
  congr 1
  have hcomp : (rename (Sum.inl : Fin 9 → Fin 9 ⊕ Fin 9)).comp (aeval (zPoly u)) =
      aeval (zPolyInl u) := by
    refine MvPolynomial.algHom_ext fun r => ?_
    simp [zPolyInl]
  exact (AlgHom.congr_fun hcomp g).symm

/-- Subalgebra of `F[y, s]` consisting of polynomials with `α (inl j) ≤ α (inr j)` for all `j`. -/
def PolySub (F : Type) [Field F] : Subalgebra F (MvPolynomial (Fin 9 ⊕ Fin 9) F) where
  carrier := { P | ∀ α ∈ P.support, ∀ j : Fin 9, α (Sum.inl j) ≤ α (Sum.inr j) }
  mul_mem' := fun {A B} hA hB α hα j => by
    rcases Finset.mem_add.mp (support_mul A B hα) with ⟨β, hβ, γ, hγ, rfl⟩
    simp only [Finsupp.add_apply]
    exact Nat.add_le_add (hA β hβ j) (hB γ hγ j)
  one_mem' := fun α hα j => by
    rw [← C_1, ← monomial_zero'] at hα
    have h0 := Finset.mem_singleton.mp (support_monomial_subset hα)
    subst h0; simp
  add_mem' := fun {A B} hA hB α hα j => by
    rcases Finset.mem_union.mp (support_add hα) with h | h
    · exact hA α h j
    · exact hB α h j
  zero_mem' := fun α hα => by simp at hα
  algebraMap_mem' := fun c α hα j => by
    have hsub : (algebraMap F (MvPolynomial (Fin 9 ⊕ Fin 9) F) c).support ⊆ {0} := by
      rw [algebraMap_eq, ← monomial_zero']; exact support_monomial_subset
    have h0 := Finset.mem_singleton.mp (hsub hα)
    subst h0; simp

/-- The `s`-diagonal exponent `(m, ..., m)` in `Fin 9 →₀ ℕ`. -/
noncomputable def diagExp (m : ℕ) : Fin 9 →₀ ℕ :=
  ∑ j : Fin 9, Finsupp.single j m

lemma diagExp_apply (m : ℕ) (j : Fin 9) : diagExp m j = m := by
  simp [diagExp, Finsupp.finset_sum_apply, Finsupp.single_apply]

lemma vPoly_eq_monomial (F : Type) [Field F] (m : ℕ) :
    vPoly F ^ m = monomial (Finsupp.mapDomain Sum.inr (diagExp m)) (1 : F) := by
  rw [vPoly, ← Finset.prod_pow, monomial_eq, C_1, one_mul]
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [Finsupp.prod_of_support_subset (diagExp m) (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  refine Finset.prod_congr rfl fun j _ => by rw [diagExp_apply]

/-- Splitting `F[y, s] ≃ (F[y])[s]` via `MvPolynomial.sumAlgEquiv`. -/
private noncomputable def splitYS (F : Type) [Field F] :
    MvPolynomial (Fin 9 ⊕ Fin 9) F ≃ₐ[F] MvPolynomial (Fin 9) (MvPolynomial (Fin 9) F) :=
  (renameEquiv F (Equiv.sumComm (Fin 9) (Fin 9))).trans (sumAlgEquiv F (Fin 9) (Fin 9))

lemma splitYS_rename_inl (p : MvPolynomial (Fin 9) F) :
    splitYS F (rename Sum.inl p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [splitYS]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, rename_X]
    simp [splitYS, sumAlgEquiv_apply, sumToIter_Xr, map_mul]

lemma splitYS_X_inr (j : Fin 9) : splitYS F (X (Sum.inr j)) = X j := by
  simp [splitYS, sumAlgEquiv_apply, sumToIter_Xl]

lemma splitYS_vPoly_pow (m : ℕ) :
    splitYS F (vPoly F ^ m) = monomial (diagExp m) (1 : MvPolynomial (Fin 9) F) := by
  rw [vPoly, ← Finset.prod_pow, map_prod]
  simp only [map_pow, splitYS_X_inr]
  rw [monomial_eq, C_1, one_mul,
    Finsupp.prod_of_support_subset (diagExp m) (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  refine Finset.prod_congr rfl fun j _ => by rw [diagExp_apply]

lemma splitYS_phiMap (u : Fin 9 → F) (H : Polynomial (MvPolynomial (Fin 3) F)) :
    splitYS F (phiMap u H) =
      ∑ m ∈ H.support, monomial (diagExp m) (aeval (zPoly u) (H.coeff m)) := by
  conv_lhs => rw [H.as_sum_support, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [phiMap_monomial, map_mul, splitYS_rename_inl, splitYS_vPoly_pow, C_mul_monomial, mul_one]

/-- `phiMap u` is injective whenever the first 3 columns are linearly independent. -/
lemma phiMap_injective {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0) :
    Function.Injective (phiMap u) := by
  have hz_inj : Function.Injective (aeval (zPoly u)) :=
    zPoly_subset_injective hu_inj hu_prod3 Finset.univ (Finset.mem_univ 0) (Finset.mem_univ 1)
      (Finset.mem_univ 2) (by decide) (by decide) (by decide)
  intro H₁ H₂ h12
  have hs := congr_arg (splitYS F) h12
  rw [splitYS_phiMap, splitYS_phiMap] at hs
  refine Polynomial.ext fun m => ?_
  have hc := congr_arg (fun P => P.coeff (diagExp m)) hs
  dsimp only at hc
  have hcoeff_sum : ∀ H : Polynomial (MvPolynomial (Fin 3) F),
      (∑ k ∈ H.support, monomial (diagExp k) (aeval (zPoly u) (H.coeff k))).coeff (diagExp m) =
        aeval (zPoly u) (H.coeff m) := by
    intro H
    rw [← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_monomial]
    by_cases hm : m ∈ H.support
    · rw [Finset.sum_eq_single m]
      · rw [if_pos rfl]
      · intro k _ hkm
        rw [if_neg]
        intro h
        exact hkm (by have := congr_arg (fun f : Fin 9 →₀ ℕ => f 0) h; simpa [diagExp_apply] using this)
      · intro hnot; exact (hnot hm).elim
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.not_mem_support_iff.mp hm, map_zero]
      · intro k hk
        rw [if_neg]
        intro h
        have hkm : k = m := by
          have := congr_arg (fun f : Fin 9 →₀ ℕ => f 0) h; simpa [diagExp_apply] using this
        exact hm (hkm ▸ hk)
  rw [hcoeff_sum H₁, hcoeff_sum H₂] at hc
  exact hz_inj hc

/-- **Diagonal `s`-exponent lemma**: if `phiMap u B * P = phiMap u A` with `B ≠ 0`,
then `splitYS P` only has diagonal `s`-exponents `diagExp m`. -/
lemma splitYS_diag_of_phiMap_mul {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0)
    {A B : Polynomial (MvPolynomial (Fin 3) F)} {P : MvPolynomial (Fin 9 ⊕ Fin 9) F}
    (hB0 : B ≠ 0) (heq : phiMap u B * P = phiMap u A) :
    ∀ β ∈ (splitYS F P).support, ∃ m : ℕ, β = diagExp m := by
  classical
  have hz_inj : Function.Injective (aeval (zPoly u)) :=
    zPoly_subset_injective hu_inj hu_prod3 Finset.univ (Finset.mem_univ 0) (Finset.mem_univ 1)
      (Finset.mem_univ 2) (by decide) (by decide) (by decide)
  set bad : Finset (Fin 9 →₀ ℕ) := (splitYS F P).support.filter fun β => ¬ ∃ m, β = diagExp m
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨β₁, hβ₁, hβ₁_nd⟩
  have hbad_ne : bad.Nonempty := ⟨β₁, Finset.mem_filter.mpr ⟨hβ₁, not_exists.mpr hβ₁_nd⟩⟩
  rcases Finset.exists_max_image bad Finsupp.degree hbad_ne with ⟨β₀, hβ₀_bad, hβ₀_max⟩
  have hβ₀_supp : β₀ ∈ (splitYS F P).support := (Finset.mem_filter.mp hβ₀_bad).1
  have hβ₀_nd : ¬ ∃ m, β₀ = diagExp m := (Finset.mem_filter.mp hβ₀_bad).2
  set K := B.natDegree
  have hBK_ne : aeval (zPoly u) (B.coeff K) ≠ 0 := by
    intro h0
    have hBK0 : B.coeff K = 0 := hz_inj (by rw [h0, map_zero])
    exact Polynomial.leadingCoeff_ne_zero.mpr hB0 hBK0
  have hsplit := congr_arg (splitYS F) heq
  rw [map_mul, splitYS_phiMap, splitYS_phiMap] at hsplit
  have hc := congr_arg (fun Q => Q.coeff (β₀ + diagExp K)) hsplit
  dsimp only at hc
  -- RHS coeff is 0 because β₀ + diagExp K is NOT diagonal!
  have hnd_shift : ∀ m : ℕ, β₀ + diagExp K ≠ diagExp m := by
    intro m hm
    apply hβ₀_nd
    refine ⟨m - K, ?_⟩
    ext j
    have hj := congr_arg (fun f : Fin 9 →₀ ℕ => f j) hm
    simp only [Finsupp.add_apply, diagExp_apply] at hj ⊢
    omega
  have hrhs0 : (∑ m ∈ A.support, monomial (diagExp m) (aeval (zPoly u) (A.coeff m))).coeff
      (β₀ + diagExp K) = 0 := by
    rw [← lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [lcoeff_apply, coeff_monomial, if_neg (Ne.symm (hnd_shift m))]
  -- LHS coeff is aeval (zPoly u) (B.coeff K) * (splitYS F P).coeff β₀ ≠ 0!
  have hcoeff_diag_mul : ∀ (m : ℕ) (b : MvPolynomial (Fin 9) F) (Q : MvPolynomial (Fin 9) (MvPolynomial (Fin 9) F)),
      m ≤ K →
      (monomial (diagExp m) b * Q).coeff (β₀ + diagExp K) =
        b * Q.coeff (β₀ + diagExp (K - m)) := by
    intro m b Q hmK
    rw [coeff_mul]
    rw [Finset.sum_eq_single (diagExp m, β₀ + diagExp (K - m))]
    · rw [coeff_monomial, if_pos rfl]
    · intro x hx hne
      rcases x with ⟨a, c⟩
      rw [Finset.mem_antidiagonal] at hx
      rw [coeff_monomial]
      split_ifs with ha
      · exfalso; apply hne
        subst ha
        refine Prod.ext rfl ?_
        ext j
        have hj := congr_arg (fun f : Fin 9 →₀ ℕ => f j) hx
        simp only [Finsupp.add_apply, diagExp_apply] at hj ⊢
        omega
      · rw [zero_mul]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_antidiagonal]
      ext j
      simp only [Finsupp.add_apply, diagExp_apply]
      omega
  rw [hrhs0, Finset.sum_mul, ← lcoeff_apply, map_sum] at hc
  rw [Finset.sum_eq_single K] at hc
  · rw [lcoeff_apply, hcoeff_diag_mul K _ _ le_rfl] at hc
    have h0 : diagExp (K - K) = 0 := by
      ext j; simp [diagExp_apply]
    rw [h0, add_zero] at hc
    have hP0 : (splitYS F P).coeff β₀ ≠ 0 := mem_support_iff.mp hβ₀_supp
    exact mul_ne_zero hBK_ne hP0 hc
  · intro m hm hmK
    have hmle : m ≤ K := Polynomial.le_natDegree_of_mem_supp m hm
    rw [lcoeff_apply, hcoeff_diag_mul m _ _ hmle]
    have hcoeff0 : (splitYS F P).coeff (β₀ + diagExp (K - m)) = 0 := by
      refine Classical.byContradiction fun hne => ?_
      have hsupp' : β₀ + diagExp (K - m) ∈ (splitYS F P).support := mem_support_iff.mpr hne
      have hnd' : ¬ ∃ r, β₀ + diagExp (K - m) = diagExp r := by
        rintro ⟨r, hr⟩
        apply hβ₀_nd
        refine ⟨r - (K - m), ?_⟩
        ext j
        have hj := congr_arg (fun f : Fin 9 →₀ ℕ => f j) hr
        simp only [Finsupp.add_apply, diagExp_apply] at hj ⊢
        omega
      have hmem_bad : β₀ + diagExp (K - m) ∈ bad := Finset.mem_filter.mpr ⟨hsupp', hnd'⟩
      have hle_deg := hβ₀_max _ hmem_bad
      have hdeg_diag : (diagExp (K - m)).degree = 9 * (K - m) := by
        rw [degree_eq_sum, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
        simp [diagExp_apply]
      rw [degree_add_eq, hdeg_diag] at hle_deg
      omega
    rw [hcoeff0, mul_zero]
  · intro hnotK
    exfalso; exact hnotK (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hB0))

/-- Lifting `changeVarsY` to `F[y_0..y_8, s_0..s_8]` (acting as `changeVarsY` on `inl`, `id` on `inr`). -/
noncomputable def changeVarsYS {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0) :
    MvPolynomial (Fin 9 ⊕ Fin 9) F ≃ₐ[F] MvPolynomial (Fin 9 ⊕ Fin 9) F :=
  (splitYS F).trans ((MvPolynomial.mapAlgEquiv (Fin 9) (changeVarsY hu_inj hu_prod3)).trans (splitYS F).symm)

lemma changeVarsY_symm_zPoly {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0) (r : Fin 3) :
    (changeVarsY hu_inj hu_prod3).symm (zPoly u r) = X ⟨r.val, by omega⟩ := by
  apply (changeVarsY hu_inj hu_prod3).injective
  rw [AlgEquiv.apply_symm_apply, changeVarsY_apply, changeVarsYFwd, aeval_X, dif_pos r.isLt]

/-- If `phiMap u B * P = phiMap u A` with `B ≠ 0`, then `P = phiMap u H` for some `H`. -/
lemma exists_phiMap_of_phiMap_mul {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0)
    {A B : Polynomial (MvPolynomial (Fin 3) F)} {P : MvPolynomial (Fin 9 ⊕ Fin 9) F}
    (hB0 : B ≠ 0) (heq : phiMap u B * P = phiMap u A) :
    ∃ H : Polynomial (MvPolynomial (Fin 3) F), phiMap u H = P := by
  classical
  let Ψ := changeVarsY hu_inj hu_prod3
  let Ψ₂ := changeVarsYS hu_inj hu_prod3
  have hΨ₂_eq : Ψ₂.symm (phiMap u B) * Ψ₂.symm P = Ψ₂.symm (phiMap u A) := by
    rw [← map_mul, heq]
  have hsplit_Ψ₂ : ∀ Q : MvPolynomial (Fin 9 ⊕ Fin 9) F,
      splitYS F (Ψ₂.symm Q) = MvPolynomial.map Ψ.symm.toRingHom (splitYS F Q) := by
    intro Q
    change splitYS F ((splitYS F).symm ((MvPolynomial.mapAlgEquiv (Fin 9) Ψ).symm (splitYS F Q))) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have hΨ_z : ∀ g : MvPolynomial (Fin 3) F,
      Ψ.symm (aeval (zPoly u) g) = rename (fun r : Fin 3 => (⟨r.val, by omega⟩ : Fin 9)) g := by
    intro g
    have hcomp : Ψ.symm.toAlgHom.comp (aeval (zPoly u)) =
        rename (fun r : Fin 3 => (⟨r.val, by omega⟩ : Fin 9)) := by
      refine MvPolynomial.algHom_ext fun r => ?_
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, aeval_X, rename_X]
      exact changeVarsY_symm_zPoly hu_inj hu_prod3 r
    exact AlgHom.congr_fun hcomp g
  have hno_tail_phi : ∀ H : Polynomial (MvPolynomial (Fin 3) F),
      ∀ α ∈ (Ψ₂.symm (phiMap u H)).support, ∀ j : Fin 9, 3 ≤ j.val → α (Sum.inl j) = 0 := by
    intro H
    have hcoeff_no : ∀ β : Fin 9 →₀ ℕ,
        ∀ γ ∈ ((splitYS F (Ψ₂.symm (phiMap u H))).coeff β).support, ∀ j : Fin 9, 3 ≤ j.val → γ j = 0 := by
      intro β γ hγ j hj
      rw [hsplit_Ψ₂, splitYS_phiMap, map_sum, ← lcoeff_apply, map_sum] at hγ
      rcases Finset.mem_biUnion.mp (support_sum hγ) with ⟨m, _, hγm⟩
      rw [MvPolynomial.map_monomial, lcoeff_apply, coeff_monomial] at hγm
      split_ifs at hγm with hβ
      · change γ ∈ (Ψ.symm (aeval (zPoly u) (H.coeff m))).support at hγm
        rw [hΨ_z] at hγm
        rw [(H.coeff m).as_sum, map_sum] at hγm
        rcases Finset.mem_biUnion.mp (support_sum hγm) with ⟨δ, _, hδ⟩
        rw [rename_monomial] at hδ
        have hγ_eq := Finset.mem_singleton.mp (support_monomial_subset hδ)
        rw [hγ_eq, Finsupp.mapDomain_notin_range]
        rintro ⟨r, hr⟩
        have := congr_arg Fin.val hr
        dsimp only at this; omega
      · simp at hγm
    intro α hα j hj
    let αL : Fin 9 →₀ ℕ := α.comapDomain Sum.inl (Sum.inl_injective.injOn)
    let αR : Fin 9 →₀ ℕ := α.comapDomain Sum.inr (Sum.inr_injective.injOn)
    have hsplit_coeff : ((splitYS F (Ψ₂.symm (phiMap u H))).coeff αR).coeff αL =
        (Ψ₂.symm (phiMap u H)).coeff α := by
      have hgen : ∀ Q : MvPolynomial (Fin 9 ⊕ Fin 9) F,
          ((splitYS F Q).coeff αR).coeff αL = Q.coeff α := by
        intro Q
        induction Q using MvPolynomial.induction_on' with
        | monomial d c =>
          have hd_split : d = Finsupp.mapDomain Sum.inl (d.comapDomain Sum.inl Sum.inl_injective.injOn) +
              Finsupp.mapDomain Sum.inr (d.comapDomain Sum.inr Sum.inr_injective.injOn) := by
            ext x; rcases x with i | i <;>
              simp [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
                Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_notin_range]
          have hmon : monomial d c = rename Sum.inl (monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c) *
              monomial (Finsupp.mapDomain Sum.inr (d.comapDomain Sum.inr Sum.inr_injective.injOn)) 1 := by
            rw [rename_monomial, monomial_mul, mul_one, ← hd_split]
          rw [hmon, map_mul, splitYS_rename_inl]
          have hsplit_inr : splitYS F (monomial (Finsupp.mapDomain Sum.inr
              (d.comapDomain Sum.inr Sum.inr_injective.injOn)) (1 : F)) =
              monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn) (1 : MvPolynomial (Fin 9) F) := by
            rw [monomial_eq, C_1, one_mul,
              Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              map_finsuppProd]
            simp only [map_pow, splitYS_X_inr]
            rw [monomial_eq, C_1, one_mul]
          rw [hsplit_inr, C_mul_monomial, mul_one, coeff_monomial, ← hmon, coeff_monomial]
          by_cases hdR : d.comapDomain Sum.inr Sum.inr_injective.injOn = αR
          · rw [if_pos hdR, coeff_monomial]
            have hiff : d.comapDomain Sum.inl Sum.inl_injective.injOn = αL ↔ d = α := by
              constructor
              · intro hdL
                ext x; rcases x with i | i
                · exact congr_arg (fun f : Fin 9 →₀ ℕ => f i) hdL
                · exact congr_arg (fun f : Fin 9 →₀ ℕ => f i) hdR
              · rintro rfl; rfl
            by_cases hdα : d = α
            · rw [if_pos (hiff.mpr hdα), if_pos hdα]
            · rw [if_neg (mt hiff.mp hdα), if_neg hdα]
          · rw [if_neg hdR, coeff_zero, if_neg (fun h : d = α => hdR (h ▸ rfl))]
        | add q₁ q₂ h₁ h₂ => simp [map_add, coeff_add, h₁, h₂]
      exact hgen _
    have hαL_mem : αL ∈ ((splitYS F (Ψ₂.symm (phiMap u H))).coeff αR).support := by
      rw [mem_support_iff, hsplit_coeff]
      exact mem_support_iff.mp hα
    exact hcoeff_no αR αL hαL_mem j hj
  let eTail : Fin 9 ⊕ Fin 9 ≃ Fin 6 ⊕ (Fin 3 ⊕ Fin 9) :=
    { toFun := fun
        | Sum.inl j => if h : j.val < 3 then Sum.inr (Sum.inl ⟨j.val, h⟩)
            else Sum.inl ⟨j.val - 3, by omega⟩
        | Sum.inr j => Sum.inr (Sum.inr j)
      invFun := fun
        | Sum.inl i => Sum.inl ⟨i.val + 3, by omega⟩
        | Sum.inr (Sum.inl r) => Sum.inl ⟨r.val, by omega⟩
        | Sum.inr (Sum.inr j) => Sum.inr j
      left_inv := fun
        | Sum.inl j => by
          by_cases h : j.val < 3
          · simp [h]
          · simp only [h, ↓reduceDIte]
            exact congr_arg Sum.inl (Fin.ext (by dsimp; omega))
        | Sum.inr j => rfl
      right_inv := fun
        | Sum.inl i => by
          have h : ¬ (i.val + 3 < 3) := by omega
          simp only [h, ↓reduceDIte]
          exact congr_arg Sum.inl (Fin.ext (by dsimp; omega))
        | Sum.inr (Sum.inl r) => by simp [r.isLt]
        | Sum.inr (Sum.inr j) => rfl }
  let splitTail : MvPolynomial (Fin 9 ⊕ Fin 9) F ≃ₐ[F]
      MvPolynomial (Fin 6) (MvPolynomial (Fin 3 ⊕ Fin 9) F) :=
    (renameEquiv F eTail).trans (sumAlgEquiv F (Fin 6) (Fin 3 ⊕ Fin 9))
  have hsplitTail_const : ∀ Q : MvPolynomial (Fin 9 ⊕ Fin 9) F,
      (∀ α ∈ Q.support, ∀ j : Fin 9, 3 ≤ j.val → α (Sum.inl j) = 0) →
      ∃ q₀ : MvPolynomial (Fin 3 ⊕ Fin 9) F, splitTail Q = C q₀ := by
    intro Q hQ
    refine ⟨(splitTail Q).coeff 0, ?_⟩
    have hmem : splitTail Q ∈ (C : MvPolynomial (Fin 3 ⊕ Fin 9) F →+*
        MvPolynomial (Fin 6) (MvPolynomial (Fin 3 ⊕ Fin 9) F)).range := by
      rw [Q.as_sum, map_sum]
      refine Subring.sum_mem _ fun α hα => ?_
      rw [monomial_eq, map_mul, map_finsuppProd]
      refine Subring.mul_mem _ ⟨C (Q.coeff α), by simp [splitTail]⟩ ?_
      rw [Finsupp.prod]
      refine Subring.prod_mem _ fun x hx => ?_
      rw [map_pow]
      refine Subring.pow_mem _ ?_ _
      rcases x with j | j
      · have hj3 : j.val < 3 := by
          refine lt_of_not_ge fun hge => ?_
          exact (Finsupp.mem_support_iff.mp hx) (hQ α hα j hge)
        refine ⟨X (Sum.inl ⟨j.val, hj3⟩), ?_⟩
        simp [splitTail, eTail, hj3, sumAlgEquiv_apply, sumToIter_Xr]
      · refine ⟨X (Sum.inr j), ?_⟩
        simp [splitTail, eTail, sumAlgEquiv_apply, sumToIter_Xr]
    rcases hmem with ⟨q₀, hq₀⟩
    rw [← hq₀, coeff_C, if_pos rfl]
  rcases hsplitTail_const _ (hno_tail_phi B) with ⟨b₀, hb₀⟩
  rcases hsplitTail_const _ (hno_tail_phi A) with ⟨a₀, ha₀⟩
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0
    have hB_phi0 : phiMap u B = 0 := by
      apply Ψ₂.symm.injective
      apply splitTail.injective
      rw [hb₀, h0, map_zero, map_zero, map_zero]
    exact hB0 (phiMap_injective hu_inj hu_prod3 (by rw [hB_phi0, map_zero]))
  have hP_tail_const : splitTail (Ψ₂.symm P) = C ((splitTail (Ψ₂.symm P)).coeff 0) := by
    have hmul : C b₀ * splitTail (Ψ₂.symm P) = C a₀ := by
      rw [← hb₀, ← ha₀, ← map_mul, hΨ₂_eq]
    apply MvPolynomial.ext; intro γ
    rw [coeff_C]
    split_ifs with hγ
    · subst hγ; rfl
    · have hc := congr_arg (fun R => R.coeff γ) hmul
      dsimp only at hc
      rw [coeff_C_mul, coeff_C, if_neg hγ] at hc
      exact (mul_eq_zero.mp hc).resolve_left hb₀_ne
  have hno_tail_P : ∀ α ∈ (Ψ₂.symm P).support, ∀ j : Fin 9, 3 ≤ j.val → α (Sum.inl j) = 0 := by
    intro α hα j hj
    refine Classical.byContradiction fun hne => ?_
    set p₀ := (splitTail (Ψ₂.symm P)).coeff 0
    have hP_eq : Ψ₂.symm P = splitTail.symm (C p₀) := by
      apply splitTail.injective; rw [AlgEquiv.apply_symm_apply]; exact hP_tail_const
    let Sgood : Subalgebra F (MvPolynomial (Fin 9 ⊕ Fin 9) F) :=
      Algebra.adjoin F (Set.range fun x : Fin 3 ⊕ Fin 9 =>
        X (R := F) (eTail.symm (Sum.inr x)))
    have hmem_good : splitTail.symm (C p₀) ∈ Sgood := by
      induction p₀ using MvPolynomial.induction_on with
      | C c =>
        have : splitTail.symm (C (C c)) = algebraMap F _ c := by
          apply splitTail.injective; rw [AlgEquiv.apply_symm_apply]; simp [splitTail]
        rw [this]; exact Sgood.algebraMap_mem c
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add]; exact Sgood.add_mem h₁ h₂
      | mul_X p x hp =>
        rw [map_mul, map_mul]
        refine Sgood.mul_mem hp (Algebra.subset_adjoin ⟨x, ?_⟩)
        apply splitTail.injective
        rw [AlgEquiv.apply_symm_apply]
        simp [splitTail, sumAlgEquiv_apply, sumToIter_Xr]
    have hgood_zero : ∀ Q ∈ Sgood, ∀ β ∈ Q.support, β (Sum.inl j) = 0 := by
      intro Q hQ
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨x, rfl⟩ β hβ
        rw [support_X, Finset.mem_singleton] at hβ; subst hβ
        rw [Finsupp.single_apply, if_neg]
        intro heq
        rcases x with r | l
        · have := congr_arg Fin.val (Sum.inl.inj heq)
          dsimp [eTail] at this; omega
        · exact Sum.inr_ne_inl heq
      · intro c β hβ
        have hsub : (algebraMap F (MvPolynomial (Fin 9 ⊕ Fin 9) F) c).support ⊆ {0} := by
          rw [algebraMap_eq, ← monomial_zero']; exact support_monomial_subset
        have h0 := Finset.mem_singleton.mp (hsub hβ); subst h0; simp
      · intro x y _ _ hx hy β hβ
        rcases Finset.mem_union.mp (support_add hβ) with h | h
        · exact hx β h
        · exact hy β h
      · intro x y _ _ hx hy β hβ
        rcases Finset.mem_add.mp (support_mul x y hβ) with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
        simp [hx β₁ hβ₁, hy β₂ hβ₂]
    exact hne (hgood_zero _ (hP_eq ▸ hmem_good) α hα)
  have hdiag := splitYS_diag_of_phiMap_mul hu_inj hu_prod3 hB0 heq
  let proj3 : MvPolynomial (Fin 9) F →ₐ[F] MvPolynomial (Fin 3) F :=
    aeval fun i : Fin 9 => if h : i.val < 3 then X ⟨i.val, h⟩ else 0
  let mSet : Finset ℕ := (splitYS F P).support.image (fun β => β 0)
  let H : Polynomial (MvPolynomial (Fin 3) F) :=
    ∑ m ∈ mSet, Polynomial.monomial m (proj3 (Ψ.symm ((splitYS F P).coeff (diagExp m))))
  refine ⟨H, ?_⟩
  apply (splitYS F).injective
  apply (MvPolynomial.mapAlgEquiv (Fin 9) Ψ.symm).injective
  change MvPolynomial.map Ψ.symm.toRingHom (splitYS F (phiMap u H)) =
    MvPolynomial.map Ψ.symm.toRingHom (splitYS F P)
  have hreconstruct : ∀ m : ℕ,
      rename (fun r : Fin 3 => (⟨r.val, by omega⟩ : Fin 9))
        (proj3 (Ψ.symm ((splitYS F P).coeff (diagExp m)))) =
      Ψ.symm ((splitYS F P).coeff (diagExp m)) := by
    intro m
    set q := Ψ.symm ((splitYS F P).coeff (diagExp m))
    have hq_no : ∀ γ ∈ q.support, ∀ j : Fin 9, 3 ≤ j.val → γ j = 0 := by
      intro γ hγ j hj
      let α : (Fin 9 ⊕ Fin 9) →₀ ℕ :=
        Finsupp.mapDomain Sum.inl γ + Finsupp.mapDomain Sum.inr (diagExp m)
      have hcoeff_eq : (Ψ₂.symm P).coeff α = q.coeff γ := by
        have hgen : ∀ Q : MvPolynomial (Fin 9 ⊕ Fin 9) F,
            Q.coeff α = ((splitYS F Q).coeff (diagExp m)).coeff γ := by
          intro Q
          induction Q using MvPolynomial.induction_on' with
          | monomial d c =>
            have hd_split : d = Finsupp.mapDomain Sum.inl (d.comapDomain Sum.inl Sum.inl_injective.injOn) +
                Finsupp.mapDomain Sum.inr (d.comapDomain Sum.inr Sum.inr_injective.injOn) := by
              ext x; rcases x with i | i <;>
                simp [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
                  Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_notin_range]
            have hmon : monomial d c = rename Sum.inl (monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c) *
                monomial (Finsupp.mapDomain Sum.inr (d.comapDomain Sum.inr Sum.inr_injective.injOn)) 1 := by
              rw [rename_monomial, monomial_mul, mul_one, ← hd_split]
            rw [hmon, map_mul, splitYS_rename_inl]
            have hsplit_inr : splitYS F (monomial (Finsupp.mapDomain Sum.inr
                (d.comapDomain Sum.inr Sum.inr_injective.injOn)) (1 : F)) =
                monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn) (1 : MvPolynomial (Fin 9) F) := by
              rw [monomial_eq, C_1, one_mul,
                Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
                map_finsuppProd]
              simp only [map_pow, splitYS_X_inr]
              rw [monomial_eq, C_1, one_mul]
            rw [hsplit_inr, C_mul_monomial, mul_one, coeff_monomial, ← hmon, coeff_monomial]
            by_cases hdR : d.comapDomain Sum.inr Sum.inr_injective.injOn = diagExp m
            · rw [if_pos hdR, coeff_monomial]
              have hiff : d.comapDomain Sum.inl Sum.inl_injective.injOn = γ ↔ d = α := by
                constructor
                · intro hdL
                  ext x; rcases x with i | i
                  · have := congr_arg (fun f : Fin 9 →₀ ℕ => f i) hdL
                    simpa [α, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
                      Finsupp.mapDomain_notin_range] using this
                  · have := congr_arg (fun f : Fin 9 →₀ ℕ => f i) hdR
                    simpa [α, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective,
                      Finsupp.mapDomain_notin_range] using this
                · rintro rfl
                  ext i
                  simp [α, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
                    Finsupp.mapDomain_notin_range]
              by_cases hdα : d = α
              · rw [if_pos (hiff.mpr hdα), if_pos hdα]
              · rw [if_neg (mt hiff.mp hdα), if_neg hdα]
            · rw [if_neg hdR, coeff_zero, if_neg]
              rintro rfl
              apply hdR
              ext i
              simp [α, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective,
                Finsupp.mapDomain_notin_range]
          | add q₁ q₂ h₁ h₂ => simp [map_add, coeff_add, h₁, h₂]
        rw [hgen (Ψ₂.symm P), hsplit_Ψ₂, MvPolynomial.coeff_map]
        rfl
      have hα_supp : α ∈ (Ψ₂.symm P).support := by
        rw [mem_support_iff, hcoeff_eq]; exact mem_support_iff.mp hγ
      have h0 := hno_tail_P α hα_supp j hj
      simpa [α, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_notin_range] using h0
    conv_lhs => rw [q.as_sum]
    conv_rhs => rw [q.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    dsimp only [proj3]
    rw [aeval_monomial, algebraMap_eq, map_mul, rename_C, map_finsuppProd, monomial_eq]
    congr 1
    refine Finsupp.prod_congr fun i hi => ?_
    have hi3 : i.val < 3 := lt_of_not_ge fun hge =>
      (Finsupp.mem_support_iff.mp hi) (hq_no γ hγ i hge)
    simp [hi3]
  have hH_coeff : ∀ m : ℕ, H.coeff m =
      if m ∈ mSet then proj3 (Ψ.symm ((splitYS F P).coeff (diagExp m))) else 0 := by
    intro m
    dsimp only [H]
    rw [Polynomial.finset_sum_coeff]
    by_cases hm : m ∈ mSet
    · rw [if_pos hm, Finset.sum_eq_single m]
      · rw [Polynomial.coeff_monomial, if_pos rfl]
      · intro m' _ hne; rw [Polynomial.coeff_monomial, if_neg hne]
      · intro hnot; exact (hnot hm).elim
    · rw [if_neg hm, Finset.sum_eq_zero]
      intro m' hm'
      rw [Polynomial.coeff_monomial, if_neg (fun (h : m' = m) => hm (h ▸ hm'))]
  apply MvPolynomial.ext; intro β
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  rw [splitYS_phiMap, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial]
  by_cases hβ : β ∈ (splitYS F P).support
  · rcases hdiag β hβ with ⟨m, rfl⟩
    have hm_mSet : m ∈ mSet := Finset.mem_image.mpr ⟨diagExp m, hβ, by simp [diagExp_apply]⟩
    have hsum_eq : (∑ k ∈ H.support, if diagExp k = diagExp m then aeval (zPoly u) (H.coeff k) else 0) =
        aeval (zPoly u) (H.coeff m) := by
      by_cases hmH : m ∈ H.support
      · rw [Finset.sum_eq_single m]
        · rw [if_pos rfl]
        · intro k _ hkm
          rw [if_neg]
          intro h
          exact hkm (by have := congr_arg (fun f : Fin 9 →₀ ℕ => f 0) h; simpa [diagExp_apply] using this)
        · intro hnot; exact (hnot hmH).elim
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.not_mem_support_iff.mp hmH, map_zero]
        · intro k hk
          rw [if_neg]
          intro h
          have hkm : k = m := by
            have := congr_arg (fun f : Fin 9 →₀ ℕ => f 0) h; simpa [diagExp_apply] using this
          exact hmH (hkm ▸ hk)
    rw [hsum_eq]
    change Ψ.symm (aeval (zPoly u) (H.coeff m)) = Ψ.symm ((splitYS F P).coeff (diagExp m))
    rw [hΨ_z, hH_coeff m, if_pos hm_mSet, hreconstruct m]
  · rw [MvPolynomial.not_mem_support_iff.mp hβ, map_zero]
    rw [Finset.sum_eq_zero]
    · exact map_zero _
    · intro k hk
      split_ifs with hkβ
      · exfalso
        have hk_mSet : k ∈ mSet := by
          have hk0 : H.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
          rw [hH_coeff k] at hk0
          refine Classical.byContradiction fun hnot => ?_
          rw [if_neg hnot] at hk0; exact hk0 rfl
        have h0 : (splitYS F P).coeff (diagExp k) = 0 := by
          rw [hkβ]; exact MvPolynomial.not_mem_support_iff.mp hβ
        have hHk0 : H.coeff k = 0 := by
          rw [hH_coeff k, if_pos hk_mSet, h0, map_zero Ψ.symm, map_zero proj3]
        exact Polynomial.mem_support_iff.mp hk hHk0
      · rfl

/-- `aeval (zPoly u)` preserves homogeneity (since `zPoly u r` is linear in `y`). -/
lemma aeval_zPoly_isHomogeneous (u : Fin 9 → F) {d : ℕ} {g : MvPolynomial (Fin 3) F}
    (hg : g.IsHomogeneous d) : (aeval (zPoly u) g).IsHomogeneous d := by
  have hz1 : ∀ r : Fin 3, (zPoly u r).IsHomogeneous 1 := by
    intro r
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa only [zero_add] using (isHomogeneous_C (Fin 9) (pt u j r)).mul (isHomogeneous_X F j)
  rw [g.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hαd : α 0 + α 1 + α 2 = d := by
    rw [← fin3_degree]; exact isHomogeneous_coeff_support hg hα
  rw [aeval_monomial, algebraMap_eq,
    Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_three]
  have h0 : (zPoly u 0 ^ α 0).IsHomogeneous (α 0) := by simpa only [one_mul] using (hz1 0).pow (α 0)
  have h1 : (zPoly u 1 ^ α 1).IsHomogeneous (α 1) := by simpa only [one_mul] using (hz1 1).pow (α 1)
  have h2 : (zPoly u 2 ^ α 2).IsHomogeneous (α 2) := by simpa only [one_mul] using (hz1 2).pow (α 2)
  have htot := ((isHomogeneous_C (Fin 9) (g.coeff α)).mul ((h0.mul h1).mul h2))
  simpa only [zero_add, hαd] using htot

/-- **Exact characterization**: `phiMap u H ∈ PolySub F ↔ H ∈ RSub u`. -/
lemma phiMap_mem_PolySub_iff {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0)
    (H : Polynomial (MvPolynomial (Fin 3) F)) :
    phiMap u H ∈ PolySub F ↔ H ∈ RSub u := by
  have hstep1 : phiMap u H ∈ PolySub F ↔
      ∀ (m : ℕ), ∀ γ ∈ (aeval (zPoly u) (H.coeff m)).support, ∀ j : Fin 9, γ j ≤ m := by
    have hcoeff_split : ∀ α : (Fin 9 ⊕ Fin 9) →₀ ℕ,
        (phiMap u H).coeff α =
          ((splitYS F (phiMap u H)).coeff (α.comapDomain Sum.inr Sum.inr_injective.injOn)).coeff
            (α.comapDomain Sum.inl Sum.inl_injective.injOn) := by
      intro α
      have hgen : ∀ Q : MvPolynomial (Fin 9 ⊕ Fin 9) F,
          Q.coeff α =
            ((splitYS F Q).coeff (α.comapDomain Sum.inr Sum.inr_injective.injOn)).coeff
              (α.comapDomain Sum.inl Sum.inl_injective.injOn) := by
        intro Q
        induction Q using MvPolynomial.induction_on' with
        | monomial d c =>
          have hd_split : d = Finsupp.mapDomain Sum.inl (d.comapDomain Sum.inl Sum.inl_injective.injOn) +
              Finsupp.mapDomain Sum.inr (d.comapDomain Sum.inr Sum.inr_injective.injOn) := by
            ext x; rcases x with i | i <;>
              simp [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
                Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_notin_range]
          have hmon : monomial d c = rename Sum.inl (monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c) *
              monomial (Finsupp.mapDomain Sum.inr (d.comapDomain Sum.inr Sum.inr_injective.injOn)) 1 := by
            rw [rename_monomial, monomial_mul, mul_one, ← hd_split]
          rw [hmon, map_mul, splitYS_rename_inl]
          have hsplit_inr : splitYS F (monomial (Finsupp.mapDomain Sum.inr
              (d.comapDomain Sum.inr Sum.inr_injective.injOn)) (1 : F)) =
              monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn) (1 : MvPolynomial (Fin 9) F) := by
            rw [monomial_eq, C_1, one_mul,
              Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              map_finsuppProd]
            simp only [map_pow, splitYS_X_inr]
            rw [monomial_eq, C_1, one_mul]
          rw [hsplit_inr, C_mul_monomial, mul_one, coeff_monomial, ← hmon, coeff_monomial]
          by_cases hdR : d.comapDomain Sum.inr Sum.inr_injective.injOn =
              α.comapDomain Sum.inr Sum.inr_injective.injOn
          · rw [if_pos hdR, coeff_monomial]
            have hiff : d.comapDomain Sum.inl Sum.inl_injective.injOn =
                α.comapDomain Sum.inl Sum.inl_injective.injOn ↔ d = α := by
              constructor
              · intro hdL
                ext x; rcases x with i | i
                · exact congr_arg (fun f : Fin 9 →₀ ℕ => f i) hdL
                · exact congr_arg (fun f : Fin 9 →₀ ℕ => f i) hdR
              · rintro rfl; rfl
            by_cases hdα : d = α
            · rw [if_pos (hiff.mpr hdα), if_pos hdα]
            · rw [if_neg (mt hiff.mp hdα), if_neg hdα]
          · rw [if_neg hdR, coeff_zero, if_neg (fun h : d = α => hdR (h ▸ rfl))]
        | add q₁ q₂ h₁ h₂ => simp [map_add, coeff_add, h₁, h₂]
      exact hgen _
    have hsplit_coeff_diag : ∀ m : ℕ,
        (splitYS F (phiMap u H)).coeff (diagExp m) = aeval (zPoly u) (H.coeff m) := by
      intro m
      rw [splitYS_phiMap, ← lcoeff_apply, map_sum]
      simp only [lcoeff_apply, coeff_monomial]
      by_cases hm : m ∈ H.support
      · rw [Finset.sum_eq_single m]
        · rw [if_pos rfl]
        · intro k _ hkm; rw [if_neg]
          intro h
          exact hkm (by have := congr_arg (fun f : Fin 9 →₀ ℕ => f 0) h; simpa [diagExp_apply] using this)
        · intro hnot; exact (hnot hm).elim
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.not_mem_support_iff.mp hm, map_zero]
        · intro k hk; rw [if_neg]
          intro h
          have hkm : k = m := by
            have := congr_arg (fun f : Fin 9 →₀ ℕ => f 0) h; simpa [diagExp_apply] using this
          exact hm (hkm ▸ hk)
    constructor
    · intro hP m γ hγ j
      let α : (Fin 9 ⊕ Fin 9) →₀ ℕ :=
        Finsupp.mapDomain Sum.inl γ + Finsupp.mapDomain Sum.inr (diagExp m)
      have hα_supp : α ∈ (phiMap u H).support := by
        rw [mem_support_iff, hcoeff_split]
        have hR : α.comapDomain Sum.inr Sum.inr_injective.injOn = diagExp m := by
          ext i; simp [α, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective,
            Finsupp.mapDomain_notin_range]
        have hL : α.comapDomain Sum.inl Sum.inl_injective.injOn = γ := by
          ext i; simp [α, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
            Finsupp.mapDomain_notin_range]
        rw [hR, hL, hsplit_coeff_diag]
        exact mem_support_iff.mp hγ
      have hle := hP α hα_supp j
      simpa [α, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_notin_range, diagExp_apply] using hle
    · intro hdeg α hα j
      rw [mem_support_iff, hcoeff_split] at hα
      set αR := α.comapDomain Sum.inr Sum.inr_injective.injOn
      set αL := α.comapDomain Sum.inl Sum.inl_injective.injOn
      have hαR_supp : αR ∈ (splitYS F (phiMap u H)).support := by
        rw [mem_support_iff]; intro h0; rw [h0, coeff_zero] at hα; exact hα rfl
      rw [splitYS_phiMap] at hαR_supp
      rcases Finset.mem_biUnion.mp (support_sum hαR_supp) with ⟨m, _, hm⟩
      have hαR_eq : αR = diagExp m := Finset.mem_singleton.mp (support_monomial_subset hm)
      rw [hαR_eq, hsplit_coeff_diag] at hα
      have hle := hdeg m αL (mem_support_iff.mpr hα) j
      have hαR_j : α (Sum.inr j) = m := by
        have := congr_arg (fun f : Fin 9 →₀ ℕ => f j) hαR_eq
        simpa [αR, diagExp_apply] using this
      rw [hαR_j]
      exact hle
  have hcomm_hom : ∀ (d : ℕ) (p : MvPolynomial (Fin 3) F),
      aeval (zPoly u) (homogeneousComponent d p) = homogeneousComponent d (aeval (zPoly u) p) := by
    intro d p
    conv_rhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
    by_cases hd : d ∈ Finset.range (p.totalDegree + 1)
    · rw [Finset.sum_eq_single d]
      · rw [homogeneousComponent_eq_self_of_isHomogeneous
          (aeval_zPoly_isHomogeneous u (homogeneousComponent_isHomogeneous d p))]
      · intro e _ hed
        rw [homogeneousComponent_eq_zero_of_isHomogeneous
          (aeval_zPoly_isHomogeneous u (homogeneousComponent_isHomogeneous e p)) (Ne.symm hed)]
      · intro hnot; exact (hnot hd).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : homogeneousComponent d p = 0 := by
          rw [Finset.mem_range, not_lt] at hd
          ext α
          rw [coeff_homogeneousComponent, coeff_zero]
          split_ifs with hα
          · refine Classical.byContradiction fun hne => ?_
            have hle : α.degree ≤ p.totalDegree :=
              Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ c => c) (mem_support_iff.mpr hne)
            omega
          · rfl
        rw [h0, map_zero]
      · intro e he
        have hed : d ≠ e := by
          intro h; subst h; exact hd he
        rw [homogeneousComponent_eq_zero_of_isHomogeneous
          (aeval_zPoly_isHomogeneous u (homogeneousComponent_isHomogeneous e p)) hed]
  rw [hstep1]
  constructor
  · intro hdeg m d j
    rw [← y_deg_le_iff_vanishesOrder hu_inj hu_prod3 j (homogeneousComponent_isHomogeneous d _)]
    intro α hα
    rw [hcomm_hom] at hα
    have hα_supp : α ∈ (aeval (zPoly u) (H.coeff m)).support := by
      rw [mem_support_iff, coeff_homogeneousComponent] at hα
      split_ifs at hα
      · exact mem_support_iff.mpr hα
      · exact (hα rfl).elim
    exact hdeg m α hα_supp j
  · intro hR m γ hγ j
    have hγ_d : γ ∈ (homogeneousComponent γ.degree (aeval (zPoly u) (H.coeff m))).support := by
      rw [mem_support_iff, coeff_homogeneousComponent, if_pos rfl]
      exact mem_support_iff.mp hγ
    rw [← hcomm_hom] at hγ_d
    exact (y_deg_le_iff_vanishesOrder hu_inj hu_prod3 j (homogeneousComponent_isHomogeneous _ _)).mpr
      (hR m γ.degree j) γ hγ_d

/-- The subfield `K_y = F(z_0, z_1, z_2, v)` inside `Frac(F[y_0..y_8, s_0..s_8])`. -/
noncomputable def KyField (u : Fin 9 → F) :
    IntermediateField F (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F)) :=
  IntermediateField.adjoin F
    { algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (zPolyInl u 0),
      algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (zPolyInl u 1),
      algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (zPolyInl u 2),
      algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (vPoly F) }

private noncomputable def KyFracField {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0) :
    IntermediateField F (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F)) :=
  let ι := algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  have hphi_inj : Function.Injective (phiMap u) := phiMap_injective hu_inj hu_prod3
  { carrier := { y | ∃ A B : Polynomial (MvPolynomial (Fin 3) F), B ≠ 0 ∧
      y = ι (phiMap u A) / ι (phiMap u B) }
    mul_mem' := by
      rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
      refine ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ?_⟩
      rw [map_mul (phiMap u), map_mul (phiMap u), ι.map_mul, ι.map_mul, div_mul_div_comm]
    one_mem' := ⟨1, 1, one_ne_zero, by rw [map_one (phiMap u), ι.map_one, div_one]⟩
    add_mem' := by
      rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
      refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ?_⟩
      have h1 : ι (phiMap u B₁) ≠ 0 := fun h =>
        hB₁ (hphi_inj ((hι_inj (h.trans (map_zero ι).symm)).trans (map_zero (phiMap u)).symm))
      have h2 : ι (phiMap u B₂) ≠ 0 := fun h =>
        hB₂ (hphi_inj ((hι_inj (h.trans (map_zero ι).symm)).trans (map_zero (phiMap u)).symm))
      rw [map_add (phiMap u), map_mul (phiMap u), map_mul (phiMap u), map_mul (phiMap u),
        ι.map_add, ι.map_mul, ι.map_mul, ι.map_mul, div_add_div _ _ h1 h2,
        mul_comm (ι (phiMap u B₁)) (ι (phiMap u A₂))]
    zero_mem' := ⟨0, 1, one_ne_zero, by rw [map_zero (phiMap u), map_one (phiMap u), ι.map_zero, ι.map_one, zero_div]⟩
    inv_mem' := by
      rintro _ ⟨A, B, hB, rfl⟩
      by_cases hA : A = 0
      · subst hA
        exact ⟨0, 1, one_ne_zero, by rw [map_zero (phiMap u), map_one (phiMap u), ι.map_zero, ι.map_one, zero_div, inv_zero, zero_div]⟩
      · exact ⟨B, A, hA, by rw [inv_div]⟩
    algebraMap_mem' := fun c => ⟨Polynomial.C (C c), 1, one_ne_zero, by
      rw [map_one (phiMap u), ι.map_one, div_one]
      have hcomm : phiMap u (Polynomial.C (C c)) = C c := by
        rw [← Polynomial.monomial_zero_left, phiMap_monomial, pow_zero, mul_one, aeval_C, algebraMap_eq, rename_C]
      rw [hcomm]
      exact IsScalarTower.algebraMap_apply F (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ c⟩ }

private lemma zPolyInl_mem_KyField (u : Fin 9 → F) (r : Fin 3) :
    algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))
      (zPolyInl u r) ∈ KyField u := by
  fin_cases r
  · exact IntermediateField.subset_adjoin F _ (Or.inl rfl)
  · exact IntermediateField.subset_adjoin F _ (Or.inr (Or.inl rfl))
  · exact IntermediateField.subset_adjoin F _ (Or.inr (Or.inr (Or.inl rfl)))

private lemma rename_aeval_zPoly_mem_KyField (u : Fin 9 → F) (g : MvPolynomial (Fin 3) F) :
    algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))
      (rename Sum.inl (aeval (zPoly u) g)) ∈ KyField u := by
  let ι := algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))
  change ι (rename Sum.inl (aeval (zPoly u) g)) ∈ KyField u
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_eq, rename_C]
    have hC : ι (C c) = algebraMap F (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F)) c :=
      (IsScalarTower.algebraMap_apply F (MvPolynomial (Fin 9 ⊕ Fin 9) F)
        (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F)) c).symm
    rw [hC]
    exact (KyField u).algebraMap_mem c
  | add p q hp hq =>
    rw [map_add (aeval (zPoly u)), map_add (rename Sum.inl), ι.map_add]
    exact add_mem hp hq
  | mul_X p r hp =>
    rw [map_mul (aeval (zPoly u)), map_mul (rename Sum.inl), ι.map_mul, aeval_X]
    exact mul_mem hp (zPolyInl_mem_KyField u r)

private lemma phiMap_mem_KyField (u : Fin 9 → F) (H : Polynomial (MvPolynomial (Fin 3) F)) :
    algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))
      (phiMap u H) ∈ KyField u := by
  let ι := algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))
  change ι (phiMap u H) ∈ KyField u
  rw [H.as_sum_support, map_sum (phiMap u), map_sum ι]
  refine sum_mem fun m _ => ?_
  rw [phiMap_monomial, ι.map_mul, ι.map_pow]
  have hv_mem : ι (vPoly F) ∈ KyField u :=
    IntermediateField.subset_adjoin F _ (Or.inr (Or.inr (Or.inr rfl)))
  exact mul_mem (rename_aeval_zPoly_mem_KyField u (H.coeff m)) (pow_mem hv_mem m)

/-- Every element of `KyField u` is a fraction `algebraMap (phiMap u A) / algebraMap (phiMap u B)`
with `B ≠ 0`. -/
lemma mem_KyField_iff {u : Fin 9 → F} (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0)
    (x : FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F)) :
    x ∈ KyField u ↔
      ∃ A B : Polynomial (MvPolynomial (Fin 3) F), B ≠ 0 ∧
        x = algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (phiMap u A) /
            algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (phiMap u B) := by
  have hKy_le : KyField u ≤ KyFracField hu_inj hu_prod3 := by
    rw [KyField, IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · refine ⟨Polynomial.C (X 0), 1, one_ne_zero, ?_⟩
      rw [map_one (phiMap u), map_one (algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _), div_one]
      congr 1
      change zPolyInl u 0 = phiMap u (Polynomial.monomial 0 (X 0))
      rw [phiMap_monomial, pow_zero, mul_one, aeval_X]; rfl
    · refine ⟨Polynomial.C (X 1), 1, one_ne_zero, ?_⟩
      rw [map_one (phiMap u), map_one (algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _), div_one]
      congr 1
      change zPolyInl u 1 = phiMap u (Polynomial.monomial 0 (X 1))
      rw [phiMap_monomial, pow_zero, mul_one, aeval_X]; rfl
    · refine ⟨Polynomial.C (X 2), 1, one_ne_zero, ?_⟩
      rw [map_one (phiMap u), map_one (algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _), div_one]
      congr 1
      change zPolyInl u 2 = phiMap u (Polynomial.monomial 0 (X 2))
      rw [phiMap_monomial, pow_zero, mul_one, aeval_X]; rfl
    · refine ⟨Polynomial.X, 1, one_ne_zero, ?_⟩
      rw [map_one (phiMap u), map_one (algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _), div_one]
      congr 1
      change vPoly F = phiMap u (Polynomial.monomial 1 1)
      rw [phiMap_monomial, map_one (aeval (zPoly u)), map_one (rename Sum.inl), pow_one, one_mul]
  constructor
  · exact fun hx => hKy_le hx
  · rintro ⟨A, B, _, rfl⟩
    exact div_mem (phiMap_mem_KyField u A) (phiMap_mem_KyField u B)

/-- Birational map `birat : F[x, s] → F[y, s]` sending `x_j ↦ y_j * s_j, s_j ↦ s_j`. -/
noncomputable def birat (F : Type) [Field F] :
    MvPolynomial (Fin 9 ⊕ Fin 9) F →ₐ[F] MvPolynomial (Fin 9 ⊕ Fin 9) F :=
  aeval fun
    | Sum.inl j => X (Sum.inl j) * X (Sum.inr j)
    | Sum.inr j => X (Sum.inr j)

lemma birat_injective (F : Type) [Field F] : Function.Injective (birat F) := by
  let fwd (α : (Fin 9 ⊕ Fin 9) →₀ ℕ) : (Fin 9 ⊕ Fin 9) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun
      | Sum.inl j => α (Sum.inl j)
      | Sum.inr j => α (Sum.inl j) + α (Sum.inr j)
  have hfwd_inj : Function.Injective fwd := by
    intro α β h
    ext x
    rcases x with j | j
    · have h1 := congr_arg (fun f : (Fin 9 ⊕ Fin 9) →₀ ℕ => f (Sum.inl j)) h
      simpa [fwd] using h1
    · have h1 := congr_arg (fun f : (Fin 9 ⊕ Fin 9) →₀ ℕ => f (Sum.inl j)) h
      have h2 := congr_arg (fun f : (Fin 9 ⊕ Fin 9) →₀ ℕ => f (Sum.inr j)) h
      simp only [fwd, Finsupp.equivFunOnFinite_symm_apply_toFun] at h1 h2
      omega
  have hbirat_mono : ∀ (α : (Fin 9 ⊕ Fin 9) →₀ ℕ) (c : F),
      birat F (monomial α c) = monomial (fwd α) c := by
    intro α c
    rw [birat, aeval_monomial, algebraMap_eq, monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset (fwd α) (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [mul_pow, Finset.prod_mul_distrib, fwd, Finsupp.equivFunOnFinite_symm_apply_toFun,
      pow_add]
    ring
  intro p q hpq
  have hcoeff : ∀ r : MvPolynomial (Fin 9 ⊕ Fin 9) F, ∀ α, (birat F r).coeff (fwd α) = r.coeff α := by
    intro r α
    induction r using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [hbirat_mono, coeff_monomial, coeff_monomial]
      by_cases hdα : d = α
      · rw [if_pos (congr_arg fwd hdα), if_pos hdα]
      · rw [if_neg (fun h => hdα (hfwd_inj h)), if_neg hdα]
    | add p₁ p₂ h₁ h₂ => rw [map_add, coeff_add, coeff_add, h₁, h₂]
  ext α
  rw [← hcoeff p α, ← hcoeff q α, hpq]

lemma birat_range_eq_PolySub (F : Type) [Field F] : (birat F).range = PolySub F := by
  ext P
  constructor
  · rintro ⟨Q, rfl⟩
    change birat F Q ∈ PolySub F
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [birat, aeval_C]
      exact (PolySub F).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact (PolySub F).add_mem hp hq
    | mul_X p x hp =>
      rw [map_mul]
      refine (PolySub F).mul_mem hp ?_
      rcases x with j | j
      · simp only [birat, aeval_X]
        intro α hα i
        rcases Finset.mem_add.mp (support_mul _ _ hα) with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
        rw [support_X, Finset.mem_singleton] at hβ₁ hβ₂
        subst hβ₁; subst hβ₂
        simp [Finsupp.add_apply, Finsupp.single_apply]
      · simp only [birat, aeval_X]
        intro α hα i
        rw [support_X, Finset.mem_singleton] at hα; subst hα
        simp [Finsupp.single_apply]
  · intro hP
    let bwd (α : (Fin 9 ⊕ Fin 9) →₀ ℕ) : (Fin 9 ⊕ Fin 9) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun
        | Sum.inl j => α (Sum.inl j)
        | Sum.inr j => α (Sum.inr j) - α (Sum.inl j)
    refine ⟨∑ α ∈ P.support, monomial (bwd α) (P.coeff α), ?_⟩
    change birat F _ = P
    rw [map_sum]
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [birat, aeval_monomial, algebraMap_eq, monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset (bwd α) (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [mul_pow, Finset.prod_mul_distrib, bwd, Finsupp.equivFunOnFinite_symm_apply_toFun]
    rw [mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Nat.add_sub_of_le (hP α hα j)]

private noncomputable def biratFwdPoly (F : Type) [Field F] :
    MvPolynomial (Fin 9 ⊕ Fin 9) F →ₐ[F]
      FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F) :=
  (Algebra.algHom F (MvPolynomial (Fin 9 ⊕ Fin 9) F)
    (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))).comp (birat F)

private lemma biratFwdPoly_injective (F : Type) [Field F] :
    Function.Injective (biratFwdPoly F) :=
  (IsFractionRing.injective (MvPolynomial (Fin 9 ⊕ Fin 9) F)
    (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))).comp (birat_injective F)

private noncomputable def biratFwd (F : Type) [Field F] :
    FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F) →ₐ[F]
      FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F) :=
  IsFractionRing.liftAlgHom (g := biratFwdPoly F) (biratFwdPoly_injective F)

private lemma biratFwd_algebraMap (F : Type) [Field F] (p : MvPolynomial (Fin 9 ⊕ Fin 9) F) :
    biratFwd F (algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ p) =
      algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (birat F p) :=
  (IsFractionRing.liftAlgHom_apply (biratFwdPoly_injective F) _).trans
    (IsFractionRing.lift_algebraMap (biratFwdPoly_injective F) p)

private noncomputable def biratBwdPoly (F : Type) [Field F] :
    MvPolynomial (Fin 9 ⊕ Fin 9) F →ₐ[F]
      FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F) :=
  aeval fun
    | Sum.inl j =>
        algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (X (Sum.inl j)) /
        algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (X (Sum.inr j))
    | Sum.inr j =>
        algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ (X (Sum.inr j))

private lemma biratBwdPoly_comp_birat (F : Type) [Field F] :
    (biratBwdPoly F).comp (birat F) =
      Algebra.algHom F (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ := by
  let ι := algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  refine MvPolynomial.algHom_ext fun x => ?_
  rw [AlgHom.comp_apply, birat, aeval_X]
  rcases x with j | j
  · rw [map_mul, biratBwdPoly, aeval_X, aeval_X]
    have hne : ι (X (Sum.inr j)) ≠ 0 :=
      fun h => X_ne_zero (Sum.inr j) (hι_inj (h.trans (map_zero ι).symm))
    exact div_mul_cancel₀ _ hne
  · rw [biratBwdPoly, aeval_X]; rfl

private lemma biratFwd_comp_bwdPoly (F : Type) [Field F] :
    (biratFwd F).comp (biratBwdPoly F) =
      Algebra.algHom F (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ := by
  let ι := algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  refine MvPolynomial.algHom_ext fun x => ?_
  rw [AlgHom.comp_apply, biratBwdPoly, aeval_X]
  rcases x with j | j
  · rw [map_div₀, biratFwd_algebraMap, biratFwd_algebraMap, birat, aeval_X, aeval_X, map_mul]
    have hne : ι (X (Sum.inr j)) ≠ 0 :=
      fun h => X_ne_zero (Sum.inr j) (hι_inj (h.trans (map_zero ι).symm))
    exact mul_div_cancel_right₀ _ hne
  · rw [biratFwd_algebraMap, birat, aeval_X]; rfl

private lemma biratBwdPoly_injective (F : Type) [Field F] :
    Function.Injective (biratBwdPoly F) := by
  have hι_inj : Function.Injective
      (algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F)
        (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))) :=
    IsFractionRing.injective _ _
  intro p q hpq
  have h1 : biratFwd F (biratBwdPoly F p) = algebraMap _ _ p :=
    AlgHom.congr_fun (biratFwd_comp_bwdPoly F) p
  have h2 : biratFwd F (biratBwdPoly F q) = algebraMap _ _ q :=
    AlgHom.congr_fun (biratFwd_comp_bwdPoly F) q
  exact hι_inj (by rw [← h1, ← h2, hpq])

private noncomputable def biratBwd (F : Type) [Field F] :
    FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F) →ₐ[F]
      FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F) :=
  IsFractionRing.liftAlgHom (g := biratBwdPoly F) (biratBwdPoly_injective F)

private lemma biratBwd_algebraMap (F : Type) [Field F] (p : MvPolynomial (Fin 9 ⊕ Fin 9) F) :
    biratBwd F (algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ p) = biratBwdPoly F p :=
  (IsFractionRing.liftAlgHom_apply (biratBwdPoly_injective F) _).trans
    (IsFractionRing.lift_algebraMap (biratBwdPoly_injective F) p)

private lemma biratBwd_comp_fwd (F : Type) [Field F] :
    (biratBwd F).comp (biratFwd F) = AlgHom.id F _ := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 9 ⊕ Fin 9) F))
  refine RingHom.ext fun p => ?_
  change biratBwd F (biratFwd F (algebraMap _ _ p)) = algebraMap _ _ p
  rw [biratFwd_algebraMap, biratBwd_algebraMap]
  exact AlgHom.congr_fun (biratBwdPoly_comp_birat F) p

private lemma biratFwd_comp_bwd (F : Type) [Field F] :
    (biratFwd F).comp (biratBwd F) = AlgHom.id F _ := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 9 ⊕ Fin 9) F))
  refine RingHom.ext fun p => ?_
  change biratFwd F (biratBwd F (algebraMap _ _ p)) = algebraMap _ _ p
  rw [biratBwd_algebraMap]
  exact AlgHom.congr_fun (biratFwd_comp_bwdPoly F) p

/-- Lift `birat` to an `F`-algebra automorphism of `FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F)`. -/
noncomputable def biratFrac (F : Type) [Field F] :
    FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F) ≃ₐ[F]
      FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F) :=
  AlgEquiv.ofAlgHom (biratFwd F) (biratBwd F) (biratFwd_comp_bwd F) (biratBwd_comp_fwd F)

/-- Over any field `F` with 9 non-torsion parameters `u`, there exists an intermediate field
`K_x ⊆ Frac(F[x_0..x_8, s_0..s_8])` such that `K_x ∩ F[x, s]` is NOT of finite type over `F`. -/
theorem exists_bad_subfield_over_field (u : Fin 9 → F) (hu_ne : ∀ j, u j ≠ 0)
    (hu_inj : Function.Injective u)
    (hu_prod3 : ∀ a b c : Fin 9, 1 + u a * u b * u c ≠ 0)
    (hu_pow : ∀ n, 0 < n → (-(∏ j : Fin 9, u j)) ^ n ≠ 1) :
    ∃ Kx : IntermediateField F (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F)),
      ¬ Algebra.FiniteType F (Kx.toSubalgebra ⊓
        (Algebra.algHom F (MvPolynomial (Fin 9 ⊕ Fin 9) F)
          (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))).range :
        Subalgebra F (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))) := by
  let ι := algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) F) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F))
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  let Kx : IntermediateField F (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F)) :=
    (KyField u).map (biratFrac F).symm.toAlgHom
  refine ⟨Kx, fun hft => ?_⟩
  let target : Subalgebra F (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) F)) :=
    Kx.toSubalgebra ⊓ (Algebra.algHom F (MvPolynomial (Fin 9 ⊕ Fin 9) F) _).range
  have hbirat_ι : ∀ p : MvPolynomial (Fin 9 ⊕ Fin 9) F, biratFrac F (ι p) = ι (birat F p) :=
    biratFwd_algebraMap F
  have hmem_target : ∀ H : RSub u, (biratFrac F).symm (ι (phiMap u H.1)) ∈ target := by
    intro H
    refine ⟨?_, ?_⟩
    · refine ⟨ι (phiMap u H.1), ?_, rfl⟩
      change ι (phiMap u H.1) ∈ KyField u
      rw [mem_KyField_iff hu_inj hu_prod3]
      refine ⟨H.1, 1, one_ne_zero, ?_⟩
      rw [map_one, map_one, div_one]
    · have hP : phiMap u H.1 ∈ PolySub F := (phiMap_mem_PolySub_iff hu_inj hu_prod3 H.1).mpr H.2
      rw [← birat_range_eq_PolySub F] at hP
      rcases hP with ⟨Q, hQ⟩
      refine ⟨Q, ?_⟩
      apply (biratFrac F).injective
      change biratFrac F (ι Q) = biratFrac F ((biratFrac F).symm (ι (phiMap u H.1)))
      rw [AlgEquiv.apply_symm_apply, hbirat_ι]
      exact congr_arg ι hQ
  let f : RSub u →ₐ[F] target :=
    { toFun := fun H => ⟨(biratFrac F).symm (ι (phiMap u H.1)), hmem_target H⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp
      commutes' := fun c => by
        ext
        change (biratFrac F).symm (ι (phiMap u (algebraMap F _ c))) = algebraMap F _ c
        rw [AlgHom.commutes]
        have : ι (algebraMap F (MvPolynomial (Fin 9 ⊕ Fin 9) F) c) = algebraMap F _ c :=
          (IsScalarTower.algebraMap_apply F (MvPolynomial (Fin 9 ⊕ Fin 9) F) _ c).symm
        rw [this, AlgEquiv.commutes] }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      ext1
      have h1 := congr_arg Subtype.val hxy
      exact phiMap_injective hu_inj hu_prod3 (hι_inj ((biratFrac F).symm.injective h1))
    · rintro ⟨z, hzK, hzR⟩
      rcases hzK with ⟨w, hwKy, rfl⟩
      rcases hzR with ⟨Q, hQ⟩
      have hw_eq : w = ι (birat F Q) := by
        have h1 : ι Q = (biratFrac F).symm w := hQ
        have h2 := congr_arg (biratFrac F) h1.symm
        rw [AlgEquiv.apply_symm_apply, hbirat_ι] at h2
        exact h2
      have hwKy' : ι (birat F Q) ∈ KyField u := by rw [← hw_eq]; exact hwKy
      rw [mem_KyField_iff hu_inj hu_prod3] at hwKy'
      rcases hwKy' with ⟨A, B, hB0, hfrac⟩
      have hB_ne : ι (phiMap u B) ≠ 0 :=
        fun h => hB0 (phiMap_injective hu_inj hu_prod3
          ((hι_inj (h.trans (map_zero ι).symm)).trans (map_zero (phiMap u)).symm))
      have hmul : phiMap u B * birat F Q = phiMap u A := by
        apply hι_inj
        rw [map_mul]
        have := (eq_div_iff hB_ne).mp hfrac
        rw [mul_comm]; exact this
      rcases exists_phiMap_of_phiMap_mul hu_inj hu_prod3 hB0 hmul with ⟨H, hH⟩
      have hHR : H ∈ RSub u := by
        rw [← phiMap_mem_PolySub_iff hu_inj hu_prod3, hH, ← birat_range_eq_PolySub F]
        exact ⟨Q, rfl⟩
      refine ⟨⟨H, hHR⟩, ?_⟩
      ext
      change (biratFrac F).symm (ι (phiMap u H)) = (biratFrac F).symm w
      rw [hH, hw_eq]
  have hequiv : RSub u ≃ₐ[F] target := AlgEquiv.ofBijective f hf_bij
  exact not_finiteType_RSub u hu_ne hu_inj hu_pow (Algebra.FiniteType.equiv hft hequiv.symm)

end BirationalAndSubfield

section MainTheorem

variable (k : Type) [Field k]

/-- The 9 parameters `u_j = t^{j+1}` in `RatFunc k`. -/
noncomputable def uRF (j : Fin 9) : RatFunc k :=
  algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ (j.val + 1))

lemma uRF_ne_zero (j : Fin 9) : uRF k j ≠ 0 := by
  intro h
  have h0 : (Polynomial.X : Polynomial k) ^ (j.val + 1) = 0 :=
    RatFunc.algebraMap_injective k (by simpa [uRF] using h)
  exact pow_ne_zero _ Polynomial.X_ne_zero h0

lemma uRF_injective : Function.Injective (uRF k) := by
  intro i j hij
  have hp : (Polynomial.X : Polynomial k) ^ (i.val + 1) = Polynomial.X ^ (j.val + 1) :=
    RatFunc.algebraMap_injective k hij
  have hdeg := congr_arg Polynomial.natDegree hp
  simp only [Polynomial.natDegree_X_pow] at hdeg
  exact Fin.ext (by omega)

lemma uRF_prod3 (a b c : Fin 9) : 1 + uRF k a * uRF k b * uRF k c ≠ 0 := by
  have h : (1 : RatFunc k) + uRF k a * uRF k b * uRF k c =
      algebraMap (Polynomial k) (RatFunc k)
        (1 + Polynomial.X ^ (a.val + 1 + (b.val + 1) + (c.val + 1))) := by
    simp [uRF, map_add, map_mul, pow_add]
  rw [h]
  intro h0
  have hp : (1 : Polynomial k) + Polynomial.X ^ (a.val + 1 + (b.val + 1) + (c.val + 1)) = 0 :=
    RatFunc.algebraMap_injective k (by simpa using h0)
  have hc := congr_arg (fun p => p.coeff 0) hp
  simp only [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hc
  have hne : (0 : ℕ) ≠ a.val + 1 + (b.val + 1) + (c.val + 1) := by omega
  simp [hne] at hc

lemma uRF_pow (n : ℕ) (hn : 0 < n) : (-(∏ j : Fin 9, uRF k j)) ^ n ≠ 1 := by
  have hprod : ∏ j : Fin 9, uRF k j =
      algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ 45) := by
    simp only [uRF, ← map_prod]
    congr 1
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_zero]
    simp only [Fin.val_zero, Fin.val_succ]
    ring
  rw [hprod]
  have hpow : (-(algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ 45))) ^ n =
      algebraMap (Polynomial k) (RatFunc k) ((-(Polynomial.X ^ 45 : Polynomial k)) ^ n) := by
    simp [map_pow, map_neg]
  rw [hpow]
  intro h1
  have hp : (-(Polynomial.X ^ 45 : Polynomial k)) ^ n = 1 :=
    RatFunc.algebraMap_injective k (by simpa using h1)
  have hc := congr_arg (fun p => Polynomial.eval 0 p) hp
  simp only [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
    zero_pow (by norm_num : 45 ≠ 0), neg_zero, zero_pow (Nat.ne_of_gt hn)] at hc
  exact zero_ne_one hc

/-- Bijection `Fin 19 ≃ Option (Fin 9 ⊕ Fin 9)`. -/
def fin19Equiv : Fin 19 ≃ Option (Fin 9 ⊕ Fin 9) where
  toFun := fun i =>
    if h0 : i.val = 0 then none
    else if h1 : i.val ≤ 9 then some (Sum.inl ⟨i.val - 1, by omega⟩)
    else some (Sum.inr ⟨i.val - 10, by omega⟩)
  invFun := fun
    | none => ⟨0, by omega⟩
    | some (Sum.inl j) => ⟨j.val + 1, by omega⟩
    | some (Sum.inr j) => ⟨j.val + 10, by omega⟩
  left_inv := fun i => by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; ext; dsimp; omega
    · by_cases h1 : i.val ≤ 9
      · simp only [h0, h1, ↓reduceDIte]; ext; dsimp; omega
      · simp only [h0, h1, ↓reduceDIte]; ext; dsimp; omega
  right_inv := fun
    | none => by simp
    | some (Sum.inl j) => by
      have h0 : j.val + 1 ≠ 0 := by omega
      have h1 : j.val + 1 ≤ 9 := by omega
      simp only [h0, h1, ↓reduceDIte]
      exact congr_arg some (congr_arg Sum.inl (Fin.ext (Nat.add_sub_cancel j.val 1)))
    | some (Sum.inr j) => by
      have h0 : j.val + 10 ≠ 0 := by omega
      have h1 : ¬ (j.val + 10 ≤ 9) := by omega
      simp only [h0, h1, ↓reduceDIte]
      exact congr_arg some (congr_arg Sum.inr (Fin.ext (Nat.add_sub_cancel j.val 10)))

/-- Clearing denominators in `MvPolynomial σ (RatFunc k)`: every polynomial over `RatFunc k`
can be multiplied by a nonzero `q ∈ Polynomial k` to land in the image of `MvPolynomial σ (Polynomial k)`. -/
lemma exists_denom_mvPoly {σ : Type*} (f : MvPolynomial σ (RatFunc k)) :
    ∃ (q : Polynomial k), q ≠ 0 ∧ ∃ (g : MvPolynomial σ (Polynomial k)),
      C (algebraMap (Polynomial k) (RatFunc k) q) * f =
        MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k)) g := by
  classical
  have h1 : ∀ r : RatFunc k, ∃ (a b : Polynomial k), b ≠ 0 ∧
      algebraMap (Polynomial k) (RatFunc k) b * r = algebraMap (Polynomial k) (RatFunc k) a := by
    intro r
    refine ⟨r.num, r.denom, RatFunc.denom_ne_zero r, ?_⟩
    conv_lhs => rw [mul_comm]; arg 1; rw [← RatFunc.num_div_denom r]
    rw [div_mul_cancel₀]
    intro h0
    exact RatFunc.denom_ne_zero r
      (RatFunc.algebraMap_injective k (h0.trans (map_zero (algebraMap (Polynomial k) (RatFunc k))).symm))
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    rcases h1 r with ⟨a, b, hb, hab⟩
    refine ⟨b, hb, monomial m a, ?_⟩
    rw [C_mul_monomial, hab, MvPolynomial.map_monomial]
  | add f₁ f₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, hq₁, g₁, hg₁⟩
    rcases ih₂ with ⟨q₂, hq₂, g₂, hg₂⟩
    refine ⟨q₁ * q₂, mul_ne_zero hq₁ hq₂, C q₂ * g₁ + C q₁ * g₂, ?_⟩
    rw [map_add, map_mul (MvPolynomial.map _), map_mul (MvPolynomial.map _),
      MvPolynomial.map_C, MvPolynomial.map_C, ← hg₁, ← hg₂, map_mul, map_mul]
    ring

noncomputable def fin19PolyEquiv :
    MvPolynomial (Fin 19) k ≃ₐ[k] MvPolynomial (Fin 9 ⊕ Fin 9) (Polynomial k) :=
  (MvPolynomial.renameEquiv k fin19Equiv).trans (MvPolynomial.optionEquivRight k (Fin 9 ⊕ Fin 9))

noncomputable def mapPolyToRF :
    MvPolynomial (Fin 9 ⊕ Fin 9) (Polynomial k) →ₐ[k]
      MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k) :=
  { MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k)) with
    commutes' := fun c => by
      change MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k))
          (MvPolynomial.C (Polynomial.C c)) =
        MvPolynomial.C (algebraMap k (RatFunc k) c)
      rw [MvPolynomial.map_C]
      congr 1 }

noncomputable def fin19Emb :
    MvPolynomial (Fin 19) k →ₐ[k] MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k) :=
  (mapPolyToRF k).comp (fin19PolyEquiv k).toAlgHom

lemma fin19Emb_injective : Function.Injective (fin19Emb k) :=
  (MvPolynomial.map_injective _ (RatFunc.algebraMap_injective k)).comp (fin19PolyEquiv k).injective

noncomputable def fin19EmbFrac :
    MvPolynomial (Fin 19) k →ₐ[k]
      FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)) :=
  (Algebra.algHom k (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))
    (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))).comp (fin19Emb k)

lemma fin19EmbFrac_injective : Function.Injective (fin19EmbFrac k) :=
  (IsFractionRing.injective (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))
    (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))).comp (fin19Emb_injective k)

noncomputable def fin19FracFwd :
    FractionRing (MvPolynomial (Fin 19) k) →ₐ[k]
      FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)) :=
  IsFractionRing.liftAlgHom (g := fin19EmbFrac k) (fin19EmbFrac_injective k)

lemma fin19FracFwd_algebraMap (p : MvPolynomial (Fin 19) k) :
    fin19FracFwd k (algebraMap (MvPolynomial (Fin 19) k) _ p) =
      algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)) _ (fin19Emb k p) :=
  (IsFractionRing.liftAlgHom_apply (fin19EmbFrac_injective k) _).trans
    (IsFractionRing.lift_algebraMap (fin19EmbFrac_injective k) p)

lemma fin19FracFwd_bijective : Function.Bijective (fin19FracFwd k) := by
  classical
  let P_k := MvPolynomial (Fin 19) k
  let P_RF := MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)
  let ι_k := algebraMap P_k (FractionRing P_k)
  let ι_RF := algebraMap P_RF (FractionRing P_RF)
  have hι_RF_inj : Function.Injective ι_RF := IsFractionRing.injective P_RF (FractionRing P_RF)
  constructor
  · exact (fin19FracFwd k).toRingHom.injective
  · intro y
    rcases IsLocalization.mk'_surjective (nonZeroDivisors P_RF) y with ⟨f, g, rfl⟩
    rcases exists_denom_mvPoly k f with ⟨qf, hqf, gf, hgf⟩
    rcases exists_denom_mvPoly k (g : P_RF) with ⟨qg, hqg, gg, hgg⟩
    let num_k : P_k := (fin19PolyEquiv k).symm (MvPolynomial.C qg * gf)
    let den_k : P_k := (fin19PolyEquiv k).symm (MvPolynomial.C qf * gg)
    refine ⟨ι_k num_k / ι_k den_k, ?_⟩
    rw [map_div₀, fin19FracFwd_algebraMap, fin19FracFwd_algebraMap]
    have hemb_n : fin19Emb k num_k =
        MvPolynomial.C (algebraMap (Polynomial k) (RatFunc k) (qf * qg)) * f := by
      change MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k))
        ((fin19PolyEquiv k) ((fin19PolyEquiv k).symm (MvPolynomial.C qg * gf))) = _
      rw [AlgEquiv.apply_symm_apply, map_mul (MvPolynomial.map _), MvPolynomial.map_C, ← hgf,
        map_mul (algebraMap (Polynomial k) (RatFunc k)), map_mul MvPolynomial.C]
      ring
    have hemb_d : fin19Emb k den_k =
        MvPolynomial.C (algebraMap (Polynomial k) (RatFunc k) (qf * qg)) * (g : P_RF) := by
      change MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k))
        ((fin19PolyEquiv k) ((fin19PolyEquiv k).symm (MvPolynomial.C qf * gg))) = _
      rw [AlgEquiv.apply_symm_apply, map_mul (MvPolynomial.map _), MvPolynomial.map_C, ← hgg,
        map_mul (algebraMap (Polynomial k) (RatFunc k)), map_mul MvPolynomial.C]
      ring
    change ι_RF (fin19Emb k num_k) / ι_RF (fin19Emb k den_k) = _
    rw [hemb_n, hemb_d, map_mul ι_RF, map_mul ι_RF, IsFractionRing.mk'_eq_div]
    have hqfg_ne : ι_RF (MvPolynomial.C (algebraMap (Polynomial k) (RatFunc k) (qf * qg))) ≠ 0 := by
      intro h
      have h1 : MvPolynomial.C (algebraMap (Polynomial k) (RatFunc k) (qf * qg)) = (0 : P_RF) :=
        hι_RF_inj (h.trans (map_zero ι_RF).symm)
      have h2 : algebraMap (Polynomial k) (RatFunc k) (qf * qg) = 0 :=
        MvPolynomial.C_injective (Fin 9 ⊕ Fin 9) (RatFunc k) (h1.trans (map_zero MvPolynomial.C).symm)
      exact mul_ne_zero hqf hqg
        (RatFunc.algebraMap_injective k (h2.trans (map_zero (algebraMap (Polynomial k) (RatFunc k))).symm))
    exact mul_div_mul_left (ι_RF f) (ι_RF (g : P_RF)) hqfg_ne

noncomputable def fin19FracEquiv :
    FractionRing (MvPolynomial (Fin 19) k) ≃ₐ[k]
      FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)) :=
  AlgEquiv.ofBijective (fin19FracFwd k) (fin19FracFwd_bijective k)

private lemma fin19_descent_adjoin
    (A : Subalgebra k (FractionRing (MvPolynomial (Fin 19) k)))
    (B : Subalgebra (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))))
    [DecidableEq B]
    (hAB : ∀ x ∈ A, fin19FracEquiv k x ∈ B)
    (S : Finset A) (x : A) (hx : x ∈ Algebra.adjoin k (S : Set A)) :
    (⟨fin19FracEquiv k x.1, hAB x.1 x.2⟩ : B) ∈
      Algebra.adjoin (RatFunc k) ((S.image fun s : A => (⟨fin19FracEquiv k s.1, hAB s.1 s.2⟩ : B)) : Set B) := by
  let eFrac := fin19FracEquiv k
  let ψ : A → B := fun s => ⟨eFrac s.1, hAB s.1 s.2⟩
  refine Algebra.adjoin_induction (p := fun y _ => ψ y ∈ Algebra.adjoin (RatFunc k) ((S.image ψ) : Set B))
    ?_ ?_ ?_ ?_ hx
  · intro s hsS
    exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hsS, rfl⟩))
  · intro c
    have hψc : ψ (algebraMap k A c) =
        algebraMap (RatFunc k) B (algebraMap k (RatFunc k) c) := by
      apply Subtype.ext
      change eFrac (algebraMap k (FractionRing (MvPolynomial (Fin 19) k)) c) =
        algebraMap (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))
          (algebraMap k (RatFunc k) c)
      rw [AlgEquiv.commutes]
      exact (IsScalarTower.algebraMap_apply k (RatFunc k)
        (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))) c).symm
    rw [hψc]
    exact Subalgebra.algebraMap_mem _ _
  · intro y₁ y₂ _ _ h₁ h₂
    have hadd : ψ (y₁ + y₂) = ψ y₁ + ψ y₂ := Subtype.ext (eFrac.map_add y₁.1 y₂.1)
    rw [hadd]
    exact add_mem h₁ h₂
  · intro y₁ y₂ _ _ h₁ h₂
    have hmul : ψ (y₁ * y₂) = ψ y₁ * ψ y₂ := Subtype.ext (eFrac.map_mul y₁.1 y₂.1)
    rw [hmul]
    exact mul_mem h₁ h₂

private lemma fin19_descent_mul_eq (q : Polynomial k)
    (f : MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))
    (g : MvPolynomial (Fin 9 ⊕ Fin 9) (Polynomial k))
    (hg : MvPolynomial.C (algebraMap (Polynomial k) (RatFunc k) q) * f =
      MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k)) g) :
    algebraMap (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))
        (algebraMap (Polynomial k) (RatFunc k) q) *
      algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)) _ f =
    fin19FracEquiv k (algebraMap (MvPolynomial (Fin 19) k) _ ((fin19PolyEquiv k).symm g)) := by
  let P_RF := MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)
  let ι_RF := algebraMap P_RF (FractionRing P_RF)
  have h1 : algebraMap (RatFunc k) (FractionRing P_RF) (algebraMap (Polynomial k) (RatFunc k) q) =
      ι_RF (MvPolynomial.C (algebraMap (Polynomial k) (RatFunc k) q)) :=
    IsScalarTower.algebraMap_apply (RatFunc k) P_RF (FractionRing P_RF) _
  rw [h1, ← ι_RF.map_mul, hg]
  have h2 : fin19FracEquiv k (algebraMap (MvPolynomial (Fin 19) k) _ ((fin19PolyEquiv k).symm g)) =
      ι_RF (fin19Emb k ((fin19PolyEquiv k).symm g)) := fin19FracFwd_algebraMap k _
  rw [h2]
  congr 1
  change MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k)) g =
    MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k))
      ((fin19PolyEquiv k) ((fin19PolyEquiv k).symm g))
  rw [AlgEquiv.apply_symm_apply]

private lemma fin19_descent_mem
    (Kx : IntermediateField (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))))
    (x : FractionRing (MvPolynomial (Fin 19) k))
    (hx : x ∈ (((Kx.restrictScalars k).map (fin19FracEquiv k).symm.toAlgHom).toSubalgebra ⊓
      (Algebra.algHom k (MvPolynomial (Fin 19) k)
        (FractionRing (MvPolynomial (Fin 19) k))).range :
      Subalgebra k (FractionRing (MvPolynomial (Fin 19) k)))) :
    fin19FracEquiv k x ∈
      (Kx.toSubalgebra ⊓ (Algebra.algHom (RatFunc k) (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))
        (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))).range :
        Subalgebra (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))) := by
  rcases hx with ⟨⟨y, hyKx, rfl⟩, ⟨p, hp⟩⟩
  refine ⟨?_, ⟨fin19Emb k p, ?_⟩⟩
  · change fin19FracEquiv k ((fin19FracEquiv k).symm y) ∈ Kx
    rw [AlgEquiv.apply_symm_apply]
    exact hyKx
  · change algebraMap _ _ (fin19Emb k p) = fin19FracEquiv k ((fin19FracEquiv k).symm y)
    rw [← fin19FracFwd_algebraMap k p]
    exact congr_arg (fin19FracEquiv k) hp

private lemma fin19_descent_step
    (B : Subalgebra (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))))
    (SRF : Finset B) (qRF : RatFunc k) (hqRF_ne : qRF ≠ 0) (y z : B)
    (hy : y ∈ Algebra.adjoin (RatFunc k) (SRF : Set B))
    (hmul : algebraMap (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))) qRF * z.1 = y.1) :
    z ∈ Algebra.adjoin (RatFunc k) (SRF : Set B) := by
  have hscale : (algebraMap (RatFunc k) B qRF⁻¹) * y = z := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← hmul, ← mul_assoc,
      ← RingHom.map_mul (algebraMap (RatFunc k) _), inv_mul_cancel₀ hqRF_ne,
      RingHom.map_one (algebraMap (RatFunc k) _), one_mul]
  rw [← hscale]
  exact mul_mem (Subalgebra.algebraMap_mem _ qRF⁻¹) hy

private lemma fin19_descent_abstract
    (A : Subalgebra k (FractionRing (MvPolynomial (Fin 19) k)))
    (B : Subalgebra (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))))
    (hAB : ∀ x ∈ A, fin19FracEquiv k x ∈ B)
    (hBA : ∀ z ∈ B, ∃ (q : RatFunc k), q ≠ 0 ∧ ∃ x ∈ A,
      algebraMap (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))) q * z =
        fin19FracEquiv k x)
    (hft : Algebra.FiniteType k A) :
    Algebra.FiniteType (RatFunc k) B := by
  classical
  rcases hft.out with ⟨S, hS⟩
  let SRF : Finset B := S.image fun s : A => ⟨fin19FracEquiv k s.1, hAB s.1 s.2⟩
  refine Algebra.FiniteType.mk ⟨SRF, ?_⟩
  rw [eq_top_iff]
  rintro ⟨z, hzB⟩ _
  rcases hBA z hzB with ⟨q, hq0, x, hxA, hmul⟩
  have hx_adjoin : (⟨x, hxA⟩ : A) ∈ Algebra.adjoin k (S : Set A) := by rw [hS]; trivial
  have hy_adjoin : (⟨fin19FracEquiv k x, hAB x hxA⟩ : B) ∈
      Algebra.adjoin (RatFunc k) (SRF : Set B) :=
    fin19_descent_adjoin k A B hAB S ⟨x, hxA⟩ hx_adjoin
  exact fin19_descent_step k B SRF q hq0 ⟨fin19FracEquiv k x, hAB x hxA⟩ ⟨z, hzB⟩ hy_adjoin hmul

private lemma fin19_descent_lift
    (Kx : IntermediateField (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))))
    (z : FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))
    (hz : z ∈ (Kx.toSubalgebra ⊓ (Algebra.algHom (RatFunc k) (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))
      (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))).range :
      Subalgebra (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))))) :
    ∃ (q : RatFunc k), q ≠ 0 ∧
      ∃ x ∈ (((Kx.restrictScalars k).map (fin19FracEquiv k).symm.toAlgHom).toSubalgebra ⊓
        (Algebra.algHom k (MvPolynomial (Fin 19) k)
          (FractionRing (MvPolynomial (Fin 19) k))).range :
        Subalgebra k (FractionRing (MvPolynomial (Fin 19) k))),
      algebraMap (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))) q * z =
        fin19FracEquiv k x := by
  rcases hz with ⟨hzK, ⟨f, rfl⟩⟩
  rcases exists_denom_mvPoly k f with ⟨q, hq0, g, hg⟩
  let qRF : RatFunc k := algebraMap (Polynomial k) (RatFunc k) q
  have hqRF_ne : qRF ≠ 0 := fun h => hq0
    (RatFunc.algebraMap_injective k (h.trans (map_zero (algebraMap (Polynomial k) (RatFunc k))).symm))
  let p_k : MvPolynomial (Fin 19) k := (fin19PolyEquiv k).symm g
  have hmul_eq := fin19_descent_mul_eq k q f g hg
  refine ⟨qRF, hqRF_ne, algebraMap (MvPolynomial (Fin 19) k) _ p_k, ⟨?_, ⟨p_k, rfl⟩⟩, hmul_eq⟩
  refine ⟨algebraMap (RatFunc k) _ qRF * algebraMap (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)) _ f,
    mul_mem (Kx.algebraMap_mem qRF) hzK, ?_⟩
  rw [hmul_eq]
  exact (fin19FracEquiv k).symm_apply_apply _

private lemma fin19_descent_finiteType
    (Kx : IntermediateField (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))))
    (hft : Algebra.FiniteType k
      (((Kx.restrictScalars k).map (fin19FracEquiv k).symm.toAlgHom).toSubalgebra ⊓
        (Algebra.algHom k (MvPolynomial (Fin 19) k)
          (FractionRing (MvPolynomial (Fin 19) k))).range :
        Subalgebra k (FractionRing (MvPolynomial (Fin 19) k)))) :
    Algebra.FiniteType (RatFunc k)
      (Kx.toSubalgebra ⊓ (Algebra.algHom (RatFunc k) (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k))
        (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))).range :
        Subalgebra (RatFunc k) (FractionRing (MvPolynomial (Fin 9 ⊕ Fin 9) (RatFunc k)))) :=
  fin19_descent_abstract k _ _ (fin19_descent_mem k Kx) (fin19_descent_lift k Kx) hft

end MainTheorem

end FateX90

/--
Given a field $k$, there exists some $n > 0$, there exists some subfield $K \subseteq k(x_1, \cdots ,x_n) $,
such that $K \cap k [X_1, \cdots, x_n]$ is not a finitely generated $k$-algebra.
-/
theorem not_finiteType_inf_algebraMap_range (k : Type) [Field k] :
    ∃ (n : ℕ) (K : IntermediateField k (FractionRing (MvPolynomial (Fin n) k))),
    ¬ Algebra.FiniteType k (K.toSubalgebra ⊓ (Algebra.algHom k (MvPolynomial (Fin n) k)
    (FractionRing (MvPolynomial (Fin n) k))).range :
    Subalgebra k (FractionRing (MvPolynomial (Fin n) k))) := by
  open FateX90 in
  rcases exists_bad_subfield_over_field (uRF k) (uRF_ne_zero k) (uRF_injective k)
      (uRF_prod3 k) (uRF_pow k) with ⟨Kx, hKx_not_ft⟩
  exact ⟨19, (Kx.restrictScalars k).map (fin19FracEquiv k).symm.toAlgHom,
    fun hft => hKx_not_ft (fin19_descent_finiteType k Kx hft)⟩
