import Mathlib

-- ==================== FX96_Mod0_Wronskian.lean ====================

/-!
# Module 2b: Hasse Derivatives, UFD Split Factorization, and Generalized Wronskian Lemma

1. `hasseDeriv k P` on `MvPolynomial σ R` over any `CommRing R`:
   - Explicit coefficient formula `(hasseDeriv k P).coeff a = (∏ v ∈ k.support, (a v + k v).choose (k v)) * P.coeff (a + k)`.
   - Linearity, ring-hom compatibility (`hasseDeriv_map`), composition, and **Leibniz Rule**.
   - Single-variable **Taylor Expansion** `P = ∑ j ≤ deg_v0 P, evalL (hasseDeriv (j • single v0 1) P) * (X v0 - L)^j`.
   - Relation to Mathlib's `MvPolynomial.pderiv`: `pderiv v (hasseDeriv k P) = (k v + 1) • hasseDeriv (k + single v 1) P`.
2. **UFD Split Factorization Lemma**: If `R` is a UFD and `C d * W = rename inl U * rename inr V` (`d ≠ 0`),
   then `∃ A B, W = rename inl A * rename inr B` (20-line prime-ideal quotient induction!).
3. **Generalized Wronskian Lemma** over any `[Field K] [CharZero K]`:
   If `φ : Fin t → MvPolynomial (Fin s) K` (`1 ≤ t`) is `K`-linearly independent, there exist
   `D : Fin t → (Fin s →₀ ℕ)` with `∀ i, (D i).sum (fun _ a => a) ≤ i.1` and
   `(Matrix.of fun i j => hasseDeriv (D i) (φ j)).det ≠ 0`.
-/

namespace SchmidtMod2b

open scoped BigOperators Matrix
open Finset

section HasseDerivatives

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- The Hasse derivative `D^k P` on `MvPolynomial σ R`:
for a monomial `X^m`, `D^k (X^m) = (∏ v ∈ k.support, (m v).choose (k v)) • X^(m - k)` if `k ≤ m`, else `0`. -/
noncomputable def hasseDeriv (k : σ →₀ ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  letI := Classical.decEq σ
  ∑ m ∈ P.support,
    if k ≤ m then
      MvPolynomial.monomial (m - k) (((∏ v ∈ k.support, (m v).choose (k v) : ℕ) : R) * P.coeff m)
    else 0

lemma coeff_hasseDeriv (k : σ →₀ ℕ) (P : MvPolynomial σ R) (a : σ →₀ ℕ) :
    (hasseDeriv k P).coeff a =
      ((∏ v ∈ k.support, (a v + k v).choose (k v) : ℕ) : R) * P.coeff (a + k) := by
  classical
  unfold hasseDeriv
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ m ∈ P.support,
      (if k ≤ m then MvPolynomial.monomial (m - k) (((∏ v ∈ k.support, (m v).choose (k v) : ℕ) : R) * P.coeff m)
        else 0).coeff a =
      if m = a + k then ((∏ v ∈ k.support, (a v + k v).choose (k v) : ℕ) : R) * P.coeff (a + k) else 0 := by
    intro m _
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte, MvPolynomial.coeff_monomial]
      by_cases heq : m = a + k
      · subst heq
        have hsub : a + k - k = a := by ext v; simp
        simp [hsub]
      · have hne : m - k ≠ a := by
          intro hsub; apply heq; ext v
          have h1 := congr_arg (fun f : σ →₀ ℕ => f v) hsub
          have h2 : k v ≤ m v := hkm v
          simp only [Finsupp.tsub_apply, Finsupp.add_apply] at h1 ⊢
          omega
        simp [heq, hne]
    · have hne : m ≠ a + k := by
        intro heq; apply hkm; subst heq; intro v; simp
      simp [hkm, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [MvPolynomial.not_mem_support_iff.mp hmem, mul_zero]

@[simp] lemma hasseDeriv_zero_poly (k : σ →₀ ℕ) : hasseDeriv k (0 : MvPolynomial σ R) = 0 := by
  ext a; simp [coeff_hasseDeriv]

@[simp] lemma hasseDeriv_zero_order (P : MvPolynomial σ R) : hasseDeriv 0 P = P := by
  ext a; simp [coeff_hasseDeriv]

lemma hasseDeriv_add (k : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    hasseDeriv k (P + Q) = hasseDeriv k P + hasseDeriv k Q := by
  ext a; simp [coeff_hasseDeriv, mul_add]

lemma hasseDeriv_sub (k : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    hasseDeriv k (P - Q) = hasseDeriv k P - hasseDeriv k Q := by
  ext a; simp [coeff_hasseDeriv, mul_sub]

lemma hasseDeriv_neg (k : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv k (-P) = -hasseDeriv k P := by
  ext a; simp [coeff_hasseDeriv]

lemma hasseDeriv_C_mul (k : σ →₀ ℕ) (c : R) (P : MvPolynomial σ R) :
    hasseDeriv k (MvPolynomial.C c * P) = MvPolynomial.C c * hasseDeriv k P := by
  ext a; simp only [coeff_hasseDeriv, MvPolynomial.coeff_C_mul]; ring

lemma hasseDeriv_smul (k : σ →₀ ℕ) (c : R) (P : MvPolynomial σ R) :
    hasseDeriv k (c • P) = c • hasseDeriv k P := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, hasseDeriv_C_mul]

lemma hasseDeriv_sum {ι : Type*} (k : σ →₀ ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    hasseDeriv k (∑ i ∈ s, f i) = ∑ i ∈ s, hasseDeriv k (f i) := by
  ext a; simp [coeff_hasseDeriv, MvPolynomial.coeff_sum, Finset.mul_sum]

lemma hasseDeriv_map (f : R →+* S) (k : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPolynomial.map f (hasseDeriv k P) = hasseDeriv k (MvPolynomial.map f P) := by
  ext a; simp [coeff_hasseDeriv, MvPolynomial.coeff_map]

lemma hasseDeriv_monomial (k m : σ →₀ ℕ) (c : R) :
    hasseDeriv k (MvPolynomial.monomial m c) =
      if k ≤ m then
        MvPolynomial.monomial (m - k) (((∏ v ∈ k.support, (m v).choose (k v) : ℕ) : R) * c)
      else 0 := by
  classical
  ext a
  rw [coeff_hasseDeriv, MvPolynomial.coeff_monomial]
  by_cases hkm : k ≤ m
  · simp only [hkm, ↓reduceIte, MvPolynomial.coeff_monomial]
    by_cases ha : m = a + k
    · subst ha
      have hsub : a + k - k = a := by ext v; simp
      simp [hsub]
    · have hne : m - k ≠ a := by
        intro hsub; apply ha; ext v
        have h1 := congr_arg (fun f : σ →₀ ℕ => f v) hsub
        have h2 := hkm v
        simp only [Finsupp.tsub_apply, Finsupp.add_apply] at h1 ⊢
        omega
      simp [ha, hne]
  · have hne : a + k ≠ m := fun heq => hkm (by subst heq; intro v; simp)
    simp [hkm, hne.symm]

/-- Degree bound: `hasseDeriv k P` never increases `degreeOf v`. -/
lemma degreeOf_hasseDeriv_le (k : σ →₀ ℕ) (P : MvPolynomial σ R) (v : σ) :
    (hasseDeriv k P).degreeOf v ≤ P.degreeOf v := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro a ha
  rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at ha
  have hne : P.coeff (a + k) ≠ 0 := right_ne_zero_of_mul ha
  have hmem : a + k ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (a + k) v ≤ P.support.sup (fun m => m v) := Finset.le_sup (f := fun m : σ →₀ ℕ => m v) hmem
  exact le_trans (Nat.le_add_right (a v) (k v)) hle

/-- Composition of Hasse derivatives:
`hasseDeriv k₁ (hasseDeriv k₂ P) = C (∏ v ∈ (k₁ + k₂).support, (k₁ v + k₂ v).choose (k₁ v)) * hasseDeriv (k₁ + k₂) P`. -/
lemma hasseDeriv_comp (k₁ k₂ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv k₁ (hasseDeriv k₂ P) =
      MvPolynomial.C ((∏ v ∈ (k₁ + k₂).support, (k₁ v + k₂ v).choose (k₁ v) : ℕ) : R) *
        hasseDeriv (k₁ + k₂) P := by
  classical
  ext a
  simp only [coeff_hasseDeriv, MvPolynomial.coeff_C_mul]
  rw [← mul_assoc, ← mul_assoc, add_assoc]
  congr 1
  -- Compare products over `k₁.support`, `k₂.support`, and `(k₁ + k₂).support` by extending all to `S = k₁.support ∪ k₂.support`!
  let S : Finset σ := k₁.support ∪ k₂.support
  have hS1 : ∏ v ∈ k₁.support, (a v + k₁ v).choose (k₁ v) = ∏ v ∈ S, (a v + k₁ v).choose (k₁ v) := by
    refine Finset.prod_subset Finset.subset_union_left fun v _ hv => ?_
    rw [Finsupp.not_mem_support_iff.mp hv]; simp
  have hS2 : ∏ v ∈ k₂.support, ((a + k₁) v + k₂ v).choose (k₂ v) =
      ∏ v ∈ S, (a v + k₁ v + k₂ v).choose (k₂ v) := by
    refine Finset.prod_subset Finset.subset_union_right fun v _ hv => ?_
    rw [Finsupp.not_mem_support_iff.mp hv]; simp
  have hS12_sub : (k₁ + k₂).support ⊆ S := Finsupp.support_add
  have hS12_a : ∏ v ∈ (k₁ + k₂).support, (a v + (k₁ + k₂) v).choose ((k₁ + k₂) v) =
      ∏ v ∈ S, (a v + k₁ v + k₂ v).choose (k₁ v + k₂ v) := by
    have h1 : ∏ v ∈ (k₁ + k₂).support, (a v + (k₁ + k₂) v).choose ((k₁ + k₂) v) =
        ∏ v ∈ (k₁ + k₂).support, (a v + k₁ v + k₂ v).choose (k₁ v + k₂ v) :=
      Finset.prod_congr rfl fun v _ => by simp [add_assoc]
    rw [h1]
    refine Finset.prod_subset hS12_sub fun v _ hv => ?_
    have h0 : k₁ v + k₂ v = 0 := by simpa using Finsupp.not_mem_support_iff.mp hv
    simp [h0]
  have hS12_b : ∏ v ∈ (k₁ + k₂).support, (k₁ v + k₂ v).choose (k₁ v) =
      ∏ v ∈ S, (k₁ v + k₂ v).choose (k₁ v) := by
    refine Finset.prod_subset hS12_sub fun v _ hv => ?_
    have h0 : k₁ v + k₂ v = 0 := by simpa using Finsupp.not_mem_support_iff.mp hv
    have hk1 : k₁ v = 0 := by omega
    simp [hk1]
  have hnat : (∏ v ∈ k₁.support, (a v + k₁ v).choose (k₁ v)) *
        (∏ v ∈ k₂.support, ((a + k₁) v + k₂ v).choose (k₂ v)) =
      (∏ v ∈ (k₁ + k₂).support, (k₁ v + k₂ v).choose (k₁ v)) *
        (∏ v ∈ (k₁ + k₂).support, (a v + (k₁ + k₂) v).choose ((k₁ + k₂) v)) := by
    rw [hS1, hS2, hS12_a, hS12_b, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    have h2 := Nat.choose_mul (n := a v + k₁ v + k₂ v) (k := k₁ v + k₂ v) (s := k₂ v)
      (by omega) (by omega)
    have hsub : k₁ v + k₂ v - k₂ v = k₁ v := Nat.add_sub_cancel _ _
    have hsub2 : a v + k₁ v + k₂ v - k₂ v = a v + k₁ v := Nat.add_sub_cancel _ _
    rw [hsub, hsub2] at h2
    have hsym : (k₁ v + k₂ v).choose (k₂ v) = (k₁ v + k₂ v).choose (k₁ v) := by
      rw [← Nat.choose_symm (Nat.le_add_left (k₂ v) (k₁ v)), Nat.add_sub_cancel]
    rw [hsym] at h2
    calc (a v + k₁ v).choose (k₁ v) * (a v + k₁ v + k₂ v).choose (k₂ v)
        = (a v + k₁ v + k₂ v).choose (k₂ v) * (a v + k₁ v).choose (k₁ v) := mul_comm _ _
      _ = (a v + k₁ v + k₂ v).choose (k₁ v + k₂ v) * (k₁ v + k₂ v).choose (k₁ v) := h2.symm
      _ = (k₁ v + k₂ v).choose (k₁ v) * (a v + k₁ v + k₂ v).choose (k₁ v + k₂ v) := mul_comm _ _
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact congr_arg (Nat.cast : ℕ → R) hnat

/-- Relation to Mathlib's `MvPolynomial.pderiv`:
`pderiv v P = hasseDeriv (Finsupp.single v 1) P`. -/
lemma pderiv_eq_hasseDeriv_single (v : σ) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv v P = hasseDeriv (Finsupp.single v 1) P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | h1 m c =>
    rw [MvPolynomial.pderiv_monomial, hasseDeriv_monomial]
    by_cases hv : 1 ≤ m v
    · have hle : Finsupp.single v 1 ≤ m := by
        intro w; by_cases h : w = v
        · subst h; simpa using hv
        · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; exact Nat.zero_le _
      rw [if_pos hle]
      have hprod : ∏ w ∈ (Finsupp.single v 1).support, (m w).choose ((Finsupp.single v 1) w) = m v := by
        rw [Finset.prod_eq_single v]
        · rw [Finsupp.single_eq_same, Nat.choose_one_right]
        · intro w _ hwv; rw [Finsupp.single_eq_of_ne hwv.symm, Nat.choose_zero_right]
        · intro h; exfalso; exact h (Finsupp.mem_support_iff.mpr (by simp))
      rw [hprod, mul_comm]
    · have hm0 : m v = 0 := by omega
      have hnot : ¬ Finsupp.single v 1 ≤ m := by
        intro h; have := h v; rw [Finsupp.single_eq_same, hm0] at this; omega
      rw [if_neg hnot, hm0, Nat.cast_zero, mul_zero, map_zero]
  | h2 P₁ P₂ h₁ h₂ =>
    rw [map_add, hasseDeriv_add, h₁, h₂]

/-- `pderiv v (hasseDeriv k P) = C ((k v + 1 : ℕ) : R) * hasseDeriv (k + Finsupp.single v 1) P`. -/
lemma pderiv_hasseDeriv (v : σ) (k : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv v (hasseDeriv k P) =
      MvPolynomial.C ((k v + 1 : ℕ) : R) * hasseDeriv (k + Finsupp.single v 1) P := by
  classical
  rw [pderiv_eq_hasseDeriv_single, hasseDeriv_comp, add_comm (Finsupp.single v 1) k]
  congr 1
  congr 1
  have hprod : ∏ w ∈ (k + Finsupp.single v 1).support,
      ((Finsupp.single v 1) w + k w).choose ((Finsupp.single v 1) w) = k v + 1 := by
    rw [Finset.prod_eq_single v]
    · rw [Finsupp.single_eq_same, Nat.choose_one_right, add_comm]
    · intro w _ hwv
      rw [Finsupp.single_eq_of_ne hwv.symm, Nat.choose_zero_right]
    · intro hv
      exfalso
      have hne : (k + Finsupp.single v 1 : σ →₀ ℕ) v ≠ 0 := by simp
      exact hv (Finsupp.mem_support_iff.mpr hne)
  exact congr_arg (Nat.cast : ℕ → R) hprod

/-- **Leibniz Rule for Hasse Derivatives**:
`hasseDeriv k (P * Q) = ∑ ab ∈ Finsupp.antidiagonal k, hasseDeriv ab.1 P * hasseDeriv ab.2 Q`. -/
theorem hasseDeriv_mul [DecidableEq σ] (k : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    hasseDeriv k (P * Q) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k, hasseDeriv ab.1 P * hasseDeriv ab.2 Q := by
  classical
  induction P using MvPolynomial.induction_on' with
  | h2 P₁ P₂ h₁ h₂ =>
    rw [add_mul, hasseDeriv_add, h₁, h₂, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ab _
    rw [hasseDeriv_add, add_mul]
  | h1 m₁ c₁ =>
    induction Q using MvPolynomial.induction_on' with
    | h2 Q₁ Q₂ h₁ h₂ =>
      rw [mul_add, hasseDeriv_add, h₁, h₂, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ab _
      rw [hasseDeriv_add, mul_add]
    | h1 m₂ c₂ =>
      rw [MvPolynomial.monomial_mul, hasseDeriv_monomial]
      have hterm : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          hasseDeriv ab.1 (MvPolynomial.monomial m₁ c₁) * hasseDeriv ab.2 (MvPolynomial.monomial m₂ c₂) =
            if k ≤ m₁ + m₂ then
              MvPolynomial.monomial (m₁ + m₂ - k)
                (((∏ v ∈ k.support, (m₁ v).choose (ab.1 v) * (m₂ v).choose (ab.2 v) : ℕ) : R) * (c₁ * c₂))
            else 0 := by
        intro ab hab
        have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [hasseDeriv_monomial, hasseDeriv_monomial]
        have hsub1 : ab.1.support ⊆ k.support := by
          intro v hv; rw [Finsupp.mem_support_iff] at hv ⊢
          rw [← hsum, Finsupp.add_apply]; omega
        have hsub2 : ab.2.support ⊆ k.support := by
          intro v hv; rw [Finsupp.mem_support_iff] at hv ⊢
          rw [← hsum, Finsupp.add_apply]; omega
        have hprod1 : ∏ v ∈ ab.1.support, (m₁ v).choose (ab.1 v) = ∏ v ∈ k.support, (m₁ v).choose (ab.1 v) :=
          Finset.prod_subset hsub1 fun v _ hv => by rw [Finsupp.not_mem_support_iff.mp hv]; simp
        have hprod2 : ∏ v ∈ ab.2.support, (m₂ v).choose (ab.2 v) = ∏ v ∈ k.support, (m₂ v).choose (ab.2 v) :=
          Finset.prod_subset hsub2 fun v _ hv => by rw [Finsupp.not_mem_support_iff.mp hv]; simp
        split_ifs with h1 h2 h12 h12' h12''
        · rw [MvPolynomial.monomial_mul]
          have hsub_eq : (m₁ - ab.1) + (m₂ - ab.2) = m₁ + m₂ - k := by
            ext v
            have := congr_arg (fun f : σ →₀ ℕ => f v) hsum
            have ha1 := h1 v; have ha2 := h2 v
            simp only [Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢
            omega
          rw [hsub_eq, hprod1, hprod2]
          congr 1
          rw [Finset.prod_mul_distrib, Nat.cast_mul]; ring
        · exfalso; apply h12; rw [← hsum]; exact add_le_add h1 h2
        · rw [mul_zero]
          have hex : ∃ v ∈ k.support, (m₂ v).choose (ab.2 v) = 0 := by
            have hnot : ∃ v, m₂ v < ab.2 v := by
              by_contra hall; push_neg at hall; exact h2 hall
            obtain ⟨v, hv⟩ := hnot
            refine ⟨v, ?_, Nat.choose_eq_zero_of_lt hv⟩
            rw [Finsupp.mem_support_iff, ← hsum, Finsupp.add_apply]; omega
          obtain ⟨v, hv, hzv⟩ := hex
          have hprod0 : ∏ w ∈ k.support, (m₁ w).choose (ab.1 w) * (m₂ w).choose (ab.2 w) = 0 :=
            Finset.prod_eq_zero hv (by rw [hzv, mul_zero])
          rw [hprod0, Nat.cast_zero, zero_mul, map_zero]
        · rw [mul_zero]
        · rw [zero_mul]
          have hex : ∃ v ∈ k.support, (m₁ v).choose (ab.1 v) = 0 := by
            have hnot : ∃ v, m₁ v < ab.1 v := by
              by_contra hall; push_neg at hall; exact h1 hall
            obtain ⟨v, hv⟩ := hnot
            refine ⟨v, ?_, Nat.choose_eq_zero_of_lt hv⟩
            rw [Finsupp.mem_support_iff, ← hsum, Finsupp.add_apply]; omega
          obtain ⟨v, hv, hzv⟩ := hex
          have hprod0 : ∏ w ∈ k.support, (m₁ w).choose (ab.1 w) * (m₂ w).choose (ab.2 w) = 0 :=
            Finset.prod_eq_zero hv (by rw [hzv, zero_mul])
          rw [hprod0, Nat.cast_zero, zero_mul, map_zero]
        · rw [zero_mul]
        · rw [zero_mul]
          have hex : ∃ v ∈ k.support, (m₁ v).choose (ab.1 v) = 0 := by
            have hnot : ∃ v, m₁ v < ab.1 v := by
              by_contra hall; push_neg at hall; exact h1 hall
            obtain ⟨v, hv⟩ := hnot
            refine ⟨v, ?_, Nat.choose_eq_zero_of_lt hv⟩
            rw [Finsupp.mem_support_iff, ← hsum, Finsupp.add_apply]; omega
          obtain ⟨v, hv, hzv⟩ := hex
          have hprod0 : ∏ w ∈ k.support, (m₁ w).choose (ab.1 w) * (m₂ w).choose (ab.2 w) = 0 :=
            Finset.prod_eq_zero hv (by rw [hzv, zero_mul])
          rw [hprod0, Nat.cast_zero, zero_mul, map_zero]
        · rw [zero_mul]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hk
      · rw [← map_sum, ← Finset.sum_mul]
        congr 2
        norm_cast
        have hvand : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
              ∏ v ∈ k.support, (m₁ v).choose (ab.1 v) * (m₂ v).choose (ab.2 v) =
            ∏ v ∈ k.support, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k v), (m₁ v).choose p.1 * (m₂ v).choose p.2 := by
          rw [Finset.prod_sum]
          symm
          refine Finset.sum_bij
            (fun g hg =>
              (Finsupp.onFinset k.support (fun v => if h : v ∈ k.support then (g v h).1 else 0)
                (fun v hv => by by_contra hnot; simp [hnot] at hv),
               Finsupp.onFinset k.support (fun v => if h : v ∈ k.support then (g v h).2 else 0)
                (fun v hv => by by_contra hnot; simp [hnot] at hv)))
            ?_ ?_ ?_ ?_
          · intro g hg
            rw [Finset.HasAntidiagonal.mem_antidiagonal]
            ext v
            by_cases hv : v ∈ k.support
            · simp only [Finsupp.add_apply, Finsupp.onFinset_apply, hv, ↓reduceDIte]
              exact Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_pi.mp hg v hv)
            · simp only [Finsupp.add_apply, Finsupp.onFinset_apply, hv, ↓reduceDIte, add_zero]
              exact (Finsupp.not_mem_support_iff.mp hv).symm
          · intro g₁ _ g₂ _ hEq
            ext v hv
            · have h1 := congr_arg (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 v) hEq
              have hne : k v ≠ 0 := Finsupp.mem_support_iff.mp hv
              simpa [Finsupp.onFinset_apply, hv, hne] using h1
            · have h2 := congr_arg (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.2 v) hEq
              have hne : k v ≠ 0 := Finsupp.mem_support_iff.mp hv
              simpa [Finsupp.onFinset_apply, hv, hne] using h2
          · intro ab hab
            have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            refine ⟨fun v _ => (ab.1 v, ab.2 v), ?_, ?_⟩
            · rw [Finset.mem_pi]; intro v _
              rw [Finset.HasAntidiagonal.mem_antidiagonal]
              exact congr_arg (fun f : σ →₀ ℕ => f v) hsum
            · apply Prod.ext <;> ext v <;> by_cases hv : v ∈ k.support
              · have hne : k v ≠ 0 := Finsupp.mem_support_iff.mp hv
                simp [Finsupp.onFinset_apply, hne]
              · simp only [Finsupp.onFinset_apply, hv, ↓reduceDIte]
                have hk0 : k v = 0 := Finsupp.not_mem_support_iff.mp hv
                have hadd : ab.1 v + ab.2 v = 0 := by rw [← hk0, ← hsum]; rfl
                omega
              · have hne : k v ≠ 0 := Finsupp.mem_support_iff.mp hv
                simp [Finsupp.onFinset_apply, hne]
              · simp only [Finsupp.onFinset_apply, hv, ↓reduceDIte]
                have hk0 : k v = 0 := Finsupp.not_mem_support_iff.mp hv
                have hadd : ab.1 v + ab.2 v = 0 := by rw [← hk0, ← hsum]; rfl
                omega
          · intro g _
            rw [← Finset.prod_attach k.support]
            apply Finset.prod_congr rfl; intro x _
            have hne : k x.1 ≠ 0 := Finsupp.mem_support_iff.mp x.2
            simp [Finsupp.onFinset_apply, hne]
        rw [hvand]
        congr 1
        apply Finset.prod_congr rfl; intro v _
        exact Nat.add_choose_eq (m₁ v) (m₂ v) (k v)
      · simp

end HasseDerivatives

section UFDSplit

/-- **UFD Split Factorization Lemma**:
If `R` is a `UniqueFactorizationMonoid` (`IsDomain`), `d ≠ 0` in `R`, and
`C d * W = rename Sum.inl U * rename Sum.inr V` in `MvPolynomial (σ ⊕ τ) R`,
then there exist `A : MvPolynomial σ R` and `B : MvPolynomial τ R` such that
`W = rename Sum.inl A * rename Sum.inr B`! -/
theorem ufd_split_factor {R σ τ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {d : R} (hd : d ≠ 0) {W : MvPolynomial (σ ⊕ τ) R}
    {U : MvPolynomial σ R} {V : MvPolynomial τ R}
    (hEq : MvPolynomial.C d * W = MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr V) :
    ∃ (A : MvPolynomial σ R) (B : MvPolynomial τ R),
      W = MvPolynomial.rename Sum.inl A * MvPolynomial.rename Sum.inr B := by
  classical
  -- Induct on `(UniqueFactorizationMonoid.factors d).card`!
  suffices ∀ (k : ℕ) (d : R) (U : MvPolynomial σ R) (V : MvPolynomial τ R),
      d ≠ 0 → (UniqueFactorizationMonoid.factors d).card = k →
      MvPolynomial.C d * W = MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr V →
      ∃ A B, W = MvPolynomial.rename Sum.inl A * MvPolynomial.rename Sum.inr B
    from this (UniqueFactorizationMonoid.factors d).card d U V hd rfl hEq
  intro k
  induction k with
  | zero =>
    intro d U V hd hcard hEq
    have hunit : IsUnit d := by
      have hemp : UniqueFactorizationMonoid.factors d = 0 := Multiset.card_eq_zero.mp hcard
      have hassoc := UniqueFactorizationMonoid.factors_prod hd
      rw [hemp, Multiset.prod_zero] at hassoc
      exact hassoc.isUnit_iff.mp isUnit_one
    obtain ⟨u, rfl⟩ := hunit
    refine ⟨MvPolynomial.C (u⁻¹ : Rˣ).1 * U, V, ?_⟩
    have hCmul : MvPolynomial.C (u⁻¹ : Rˣ).1 * MvPolynomial.C (u : R) = (1 : MvPolynomial (σ ⊕ τ) R) := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc W = 1 * W := (one_mul W).symm
      _ = MvPolynomial.C (u⁻¹ : Rˣ).1 * (MvPolynomial.C (u : R) * W) := by rw [← mul_assoc, hCmul]
      _ = MvPolynomial.C (u⁻¹ : Rˣ).1 * (MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr V) := by rw [hEq]
      _ = MvPolynomial.rename Sum.inl (MvPolynomial.C (u⁻¹ : Rˣ).1 * U) * MvPolynomial.rename Sum.inr V := by
          rw [map_mul, MvPolynomial.rename_C, mul_assoc]
  | succ k ih =>
    intro d U V hd hcard hEq
    have hne0 : UniqueFactorizationMonoid.factors d ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    obtain ⟨π, hπ_mem⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hπ_irr : Irreducible π := UniqueFactorizationMonoid.irreducible_of_factor π hπ_mem
    have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
    have hπ_dvd : π ∣ d := UniqueFactorizationMonoid.dvd_of_mem_factors hπ_mem
    obtain ⟨d', hd'⟩ := hπ_dvd
    have hd'_ne : d' ≠ 0 := fun h0 => hd (by rw [hd', h0, mul_zero])
    -- Count factors of `d'`: `factors d` has cardinality `factors d' + 1`!
    have hcard' : (UniqueFactorizationMonoid.factors d').card = k := by
      have hrel := UniqueFactorizationMonoid.factors_mul hπ_prime.ne_zero hd'_ne
      rw [← hd'] at hrel
      have hceq := Multiset.card_eq_card_of_rel hrel
      obtain ⟨q, _, hq_eq⟩ := prime_factors_irreducible hπ_irr
        ⟨fun x hx => UniqueFactorizationMonoid.prime_of_factor x hx,
          UniqueFactorizationMonoid.factors_prod hπ_prime.ne_zero⟩
      rw [Multiset.card_add, hq_eq, Multiset.card_singleton] at hceq
      omega
    -- Map into `(R ⧸ Ideal.span {π})[σ ⊕ τ]`, which is an integral domain!
    let I : Ideal R := Ideal.span {π}
    have hI_prime : I.IsPrime := (Ideal.span_singleton_prime hπ_prime.ne_zero).mpr hπ_prime
    have : I.IsPrime := hI_prime
    let q : R →+* R ⧸ I := Ideal.Quotient.mk I
    let φ : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ τ) (R ⧸ I) := MvPolynomial.map q
    have hqπ : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
    have hqd : q d = 0 := by rw [hd', map_mul, hqπ, zero_mul]
    have hφ0 : φ (MvPolynomial.rename Sum.inl U) * φ (MvPolynomial.rename Sum.inr V) = 0 := by
      rw [← map_mul, ← hEq, map_mul, show φ (MvPolynomial.C d) = MvPolynomial.C (q d) from MvPolynomial.map_C q d,
        hqd, map_zero, zero_mul]
    have hmem_I : ∀ r : R, q r = 0 ↔ π ∣ r := fun r => by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rcases mul_eq_zero.mp hφ0 with hU0 | hV0
    · -- Every coefficient of `U` is divisible by `π`!
      have hπU : ∀ m, π ∣ U.coeff m := fun m => by
        have hm := congr_arg (fun f : MvPolynomial (σ ⊕ τ) (R ⧸ I) => f.coeff (m.mapDomain Sum.inl)) hU0
        simp only [φ, MvPolynomial.coeff_map, MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective,
          MvPolynomial.coeff_zero] at hm
        exact (hmem_I _).mp hm
      let U' : MvPolynomial σ R := ∑ m ∈ U.support, MvPolynomial.monomial m (hπU m).choose
      have hU_eq : U = MvPolynomial.C π * U' := by
        ext m
        simp only [MvPolynomial.coeff_C_mul, U', MvPolynomial.coeff_sum]
        have hterm : ∑ x ∈ U.support, (MvPolynomial.monomial x (hπU x).choose).coeff m =
            if m ∈ U.support then (hπU m).choose else 0 := by
          simp [MvPolynomial.coeff_monomial]
        rw [hterm]
        split_ifs with hm
        · exact (hπU m).choose_spec
        · rw [MvPolynomial.not_mem_support_iff.mp hm, mul_zero]
      have hEq' : MvPolynomial.C d' * W = MvPolynomial.rename Sum.inl U' * MvPolynomial.rename Sum.inr V := by
        have hCπ_ne : MvPolynomial.C π ≠ (0 : MvPolynomial (σ ⊕ τ) R) := by
          intro h0; exact hπ_prime.ne_zero (MvPolynomial.C_eq_zero.mp h0)
        apply mul_left_cancel₀ hCπ_ne
        calc MvPolynomial.C π * (MvPolynomial.C d' * W)
            = MvPolynomial.C d * W := by rw [hd', map_mul, mul_assoc]
          _ = MvPolynomial.rename Sum.inl (MvPolynomial.C π * U') * MvPolynomial.rename Sum.inr V := by
              rw [← hU_eq, hEq]
          _ = MvPolynomial.C π * (MvPolynomial.rename Sum.inl U' * MvPolynomial.rename Sum.inr V) := by
              rw [map_mul, MvPolynomial.rename_C, mul_assoc]
      exact ih d' U' V hd'_ne hcard' hEq'
    · -- Every coefficient of `V` is divisible by `π`!
      have hπV : ∀ m, π ∣ V.coeff m := fun m => by
        have hm := congr_arg (fun f : MvPolynomial (σ ⊕ τ) (R ⧸ I) => f.coeff (m.mapDomain Sum.inr)) hV0
        simp only [φ, MvPolynomial.coeff_map, MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective,
          MvPolynomial.coeff_zero] at hm
        exact (hmem_I _).mp hm
      let V' : MvPolynomial τ R := ∑ m ∈ V.support, MvPolynomial.monomial m (hπV m).choose
      have hV_eq : V = MvPolynomial.C π * V' := by
        ext m
        simp only [MvPolynomial.coeff_C_mul, V', MvPolynomial.coeff_sum]
        have hterm : ∑ x ∈ V.support, (MvPolynomial.monomial x (hπV x).choose).coeff m =
            if m ∈ V.support then (hπV m).choose else 0 := by
          simp [MvPolynomial.coeff_monomial]
        rw [hterm]
        split_ifs with hm
        · exact (hπV m).choose_spec
        · rw [MvPolynomial.not_mem_support_iff.mp hm, mul_zero]
      have hEq' : MvPolynomial.C d' * W = MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr V' := by
        have hCπ_ne : MvPolynomial.C π ≠ (0 : MvPolynomial (σ ⊕ τ) R) := by
          intro h0; exact hπ_prime.ne_zero (MvPolynomial.C_eq_zero.mp h0)
        apply mul_left_cancel₀ hCπ_ne
        calc MvPolynomial.C π * (MvPolynomial.C d' * W)
            = MvPolynomial.C d * W := by rw [hd', map_mul, mul_assoc]
          _ = MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr (MvPolynomial.C π * V') := by
              rw [← hV_eq, hEq]
          _ = MvPolynomial.C π * (MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr V') := by
              rw [map_mul, MvPolynomial.rename_C]; ring
      exact ih d' U V' hd'_ne hcard' hEq'

end UFDSplit

section GeneralizedWronskian

open Polynomial

private lemma poly_deriv_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : R[X]) : Polynomial.derivative p = 0 ↔ p.natDegree = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hne
    have h1 := congr_arg (fun f : R[X] => f.coeff (p.natDegree - 1)) h
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h1
    have hsub : p.natDegree - 1 + 1 = p.natDegree := by omega
    have hsubR : ((p.natDegree - 1 : ℕ) : R) + 1 = ((p.natDegree : ℕ) : R) := by exact_mod_cast hsub
    rw [hsub, hsubR] at h1
    have hne1 : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hp0; rw [hp0, Polynomial.natDegree_zero] at hne; exact hne rfl)
    have hne2 : ((p.natDegree : ℕ) : R) ≠ 0 := by exact_mod_cast hne
    exact mul_ne_zero hne1 hne2 h1
  · intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.derivative_C]

private lemma poly_natDegree_deriv {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : R[X]) : (Polynomial.derivative p).natDegree = p.natDegree - 1 := by
  by_cases h0 : p.natDegree = 0
  · rw [(poly_deriv_eq_zero_iff p).mpr h0, Polynomial.natDegree_zero, h0]
  · apply le_antisymm (Polynomial.natDegree_derivative_le p)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_derivative]
    have hsub : p.natDegree - 1 + 1 = p.natDegree := by omega
    have hsubR : ((p.natDegree - 1 : ℕ) : R) + 1 = ((p.natDegree : ℕ) : R) := by exact_mod_cast hsub
    rw [hsub, hsubR]
    have hne1 : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hp0; rw [hp0, Polynomial.natDegree_zero] at h0; exact h0 rfl)
    have hne2 : ((p.natDegree : ℕ) : R) ≠ 0 := by exact_mod_cast h0
    exact mul_ne_zero hne1 hne2

/-- Over any `CharZero` integral domain `R`, if `p, q : R[X]` with `p ≠ 0` satisfy `p * q' = q * p'`,
then `C p.leadingCoeff * q = C q.leadingCoeff * p` (in fact `∃ a b : R, b ≠ 0 ∧ C b * q = C a * p`). -/
lemma poly_wronskian_zero_proportional {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p q : R[X]} (hp : p ≠ 0) (hW : p * Polynomial.derivative q = q * Polynomial.derivative p) :
    ∃ a b : R, b ≠ 0 ∧ Polynomial.C b * q = Polynomial.C a * p := by
  -- Strong induction on `q.natDegree`!
  suffices ∀ (d : ℕ) (q : R[X]), q.natDegree ≤ d →
      p * Polynomial.derivative q = q * Polynomial.derivative p →
      ∃ a b : R, b ≠ 0 ∧ Polynomial.C b * q = Polynomial.C a * p
    from this q.natDegree q le_rfl hW
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro q hqd hW
    by_cases hq : q = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hq]⟩
    -- Compare degrees of `p * q'` and `q * p'`!
    have hdeg_eq : q.natDegree = p.natDegree := by
      by_cases hpd : p.natDegree = 0
      · have hp' : Polynomial.derivative p = 0 := (poly_deriv_eq_zero_iff _).mpr hpd
        rw [hp', mul_zero] at hW
        have hq' : Polynomial.derivative q = 0 := (mul_eq_zero.mp hW).resolve_left hp
        rw [hpd]
        exact (poly_deriv_eq_zero_iff _).mp hq'
      · by_cases hqd0 : q.natDegree = 0
        · have hq' : Polynomial.derivative q = 0 := (poly_deriv_eq_zero_iff _).mpr hqd0
          rw [hq', mul_zero] at hW
          have hp' : Polynomial.derivative p = 0 := (mul_eq_zero.mp hW.symm).resolve_left hq
          exact absurd ((poly_deriv_eq_zero_iff _).mp hp') hpd
        · have hq'_ne : Polynomial.derivative q ≠ 0 := fun h0 => hqd0 ((poly_deriv_eq_zero_iff _).mp h0)
          have hp'_ne : Polynomial.derivative p ≠ 0 := fun h0 => hpd ((poly_deriv_eq_zero_iff _).mp h0)
          have hcoeff := congr_arg (fun f : R[X] => f.coeff (p.natDegree + q.natDegree - 1)) hW
          have hlhs : (p * Polynomial.derivative q).coeff (p.natDegree + q.natDegree - 1) =
              p.leadingCoeff * ((q.natDegree : R) * q.leadingCoeff) := by
            have h1 : p.natDegree + q.natDegree - 1 = p.natDegree + (Polynomial.derivative q).natDegree := by
              rw [poly_natDegree_deriv]; omega
            rw [h1, ← Polynomial.natDegree_mul hp hq'_ne, Polynomial.coeff_natDegree,
              Polynomial.leadingCoeff_mul]
            congr 1
            rw [Polynomial.leadingCoeff, poly_natDegree_deriv, Polynomial.coeff_derivative]
            have hq1 : q.natDegree - 1 + 1 = q.natDegree := by omega
            rw [mul_comm, hq1]
            congr 1
            exact_mod_cast hq1
          have hrhs : (q * Polynomial.derivative p).coeff (p.natDegree + q.natDegree - 1) =
              q.leadingCoeff * ((p.natDegree : R) * p.leadingCoeff) := by
            have h1 : p.natDegree + q.natDegree - 1 = q.natDegree + (Polynomial.derivative p).natDegree := by
              rw [poly_natDegree_deriv]; omega
            rw [h1, ← Polynomial.natDegree_mul hq hp'_ne, Polynomial.coeff_natDegree,
              Polynomial.leadingCoeff_mul]
            congr 1
            rw [Polynomial.leadingCoeff, poly_natDegree_deriv, Polynomial.coeff_derivative]
            have hp1 : p.natDegree - 1 + 1 = p.natDegree := by omega
            rw [mul_comm, hp1]
            congr 1
            exact_mod_cast hp1
          dsimp only at hcoeff; rw [hlhs, hrhs] at hcoeff
          have hne_lc : p.leadingCoeff * q.leadingCoeff ≠ 0 :=
            mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (Polynomial.leadingCoeff_ne_zero.mpr hq)
          have hcast : (q.natDegree : R) = (p.natDegree : R) := by
            apply mul_left_cancel₀ hne_lc
            linear_combination hcoeff
          exact Nat.cast_injective hcast
    -- Subtract leading terms: `r := C p.leadingCoeff * q - C q.leadingCoeff * p` has `r.natDegree < q.natDegree` (or `r = 0`)!
    let r : R[X] := Polynomial.C p.leadingCoeff * q - Polynomial.C q.leadingCoeff * p
    have hrW : p * Polynomial.derivative r = r * Polynomial.derivative p := by
      simp only [r, map_sub, Polynomial.derivative_C_mul]
      linear_combination Polynomial.C p.leadingCoeff * hW
    by_cases hr0 : r = 0
    · exact ⟨q.leadingCoeff, p.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hp, sub_eq_zero.mp hr0⟩
    · have hr_lt : r.natDegree < q.natDegree := by
        have hle : r.natDegree ≤ q.natDegree := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · exact Polynomial.natDegree_C_mul_le _ _
          · exact (Polynomial.natDegree_C_mul_le _ _).trans hdeg_eq.symm.le
        have hcoeff_top : r.coeff q.natDegree = 0 := by
          simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          rw [Polynomial.coeff_natDegree, show p.coeff q.natDegree = p.leadingCoeff by rw [hdeg_eq, Polynomial.coeff_natDegree]]
          ring
        by_contra hge
        have heq : r.natDegree = q.natDegree := le_antisymm hle (not_lt.mp hge)
        rw [← heq] at hcoeff_top
        exact Polynomial.leadingCoeff_ne_zero.mpr hr0 hcoeff_top
      obtain ⟨a', b', hb', hrel⟩ := ih r.natDegree (lt_of_lt_of_le hr_lt hqd) r le_rfl hrW
      refine ⟨a' + b' * q.leadingCoeff, b' * p.leadingCoeff,
        mul_ne_zero hb' (Polynomial.leadingCoeff_ne_zero.mpr hp), ?_⟩
      simp only [r, map_mul, map_add] at hrel ⊢
      linear_combination hrel

/-- Over any `[Field K] [CharZero K]`, if `p, q : MvPolynomial (Fin s) K` (`p ≠ 0`) satisfy
`∀ v, p * pderiv v q = q * pderiv v p`, then `∃ c : K, q = MvPolynomial.C c * p`! -/
lemma mv_wronskian_zero_const_mul {K : Type*} [Field K] [CharZero K] :
    ∀ (s : ℕ) {p q : MvPolynomial (Fin s) K}, p ≠ 0 →
      (∀ v : Fin s, p * MvPolynomial.pderiv v q = q * MvPolynomial.pderiv v p) →
      ∃ c : K, q = MvPolynomial.C c * p := by
  intro s
  induction s with
  | zero =>
    intro p q hp _
    have hpC : p = MvPolynomial.C (p.coeff 0) := by
      ext m; have hm : m = 0 := by ext i; exact Fin.elim0 i
      subst hm; simp
    have hqC : q = MvPolynomial.C (q.coeff 0) := by
      ext m; have hm : m = 0 := by ext i; exact Fin.elim0 i
      subst hm; simp
    have hp0 : p.coeff 0 ≠ 0 := fun h0 => hp (by rw [hpC, h0, map_zero])
    refine ⟨q.coeff 0 / p.coeff 0, ?_⟩
    calc q = MvPolynomial.C (q.coeff 0) := hqC
      _ = MvPolynomial.C (q.coeff 0 / p.coeff 0 * p.coeff 0) := by rw [div_mul_cancel₀ _ hp0]
      _ = MvPolynomial.C (q.coeff 0 / p.coeff 0) * MvPolynomial.C (p.coeff 0) := map_mul _ _ _
      _ = MvPolynomial.C (q.coeff 0 / p.coeff 0) * p := by rw [← hpC]
  | succ s ih =>
    intro p q hp hW
    let e := MvPolynomial.finSuccEquiv K s
    -- Check `e (pderiv 0 f) = Polynomial.derivative (e f)` and `e (pderiv i.succ f) = (e f).map (pderiv i)`!
    have hpderiv_zero : ∀ f : MvPolynomial (Fin (s + 1)) K,
        e (MvPolynomial.pderiv 0 f) = Polynomial.derivative (e f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | h_C a => simp [e, MvPolynomial.finSuccEquiv_apply]
      | h_add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | h_X f₁ j hj =>
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hj, map_mul, Polynomial.derivative_mul]
        refine Fin.cases ?_ ?_ j
        · simp [e, MvPolynomial.finSuccEquiv_X_zero]
        · intro i
          simp [e, MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Fin.succ_ne_zero i), MvPolynomial.finSuccEquiv_X_succ, Polynomial.derivative_C]
    have hW0 : e p * Polynomial.derivative (e q) = e q * Polynomial.derivative (e p) := by
      rw [← hpderiv_zero p, ← hpderiv_zero q, ← map_mul, ← map_mul, hW 0]
    have hep_ne : e p ≠ 0 := fun h0 => hp (e.injective (by rwa [map_zero]))
    obtain ⟨a, b, hb, hrel⟩ := poly_wronskian_zero_proportional hep_ne hW0
    -- Lift `a, b : MvPolynomial (Fin s) K` back via `e.symm ∘ Polynomial.C` (= `MvPolynomial.rename Fin.succ`)!
    have hC_symm : ∀ r : MvPolynomial (Fin s) K, e (MvPolynomial.rename Fin.succ r) = Polynomial.C r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | h_C c =>
        rw [MvPolynomial.rename_C]
        simpa [e] using (MvPolynomial.finSuccEquiv K s).commutes c
      | h_add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | h_X r₁ j hj => simp [e, map_mul, hj, MvPolynomial.finSuccEquiv_X_succ]
    have hrel_mv : MvPolynomial.rename Fin.succ b * q = MvPolynomial.rename Fin.succ a * p := by
      apply e.injective
      rw [map_mul, map_mul, hC_symm b, hC_symm a, hrel]
    -- Differentiate `rename Fin.succ b * q = rename Fin.succ a * p` w.r.t. `i.succ` for every `i : Fin s`!
    have hW_ab : ∀ i : Fin s, b * MvPolynomial.pderiv i a = a * MvPolynomial.pderiv i b := by
      intro i
      have hpderiv_ren : ∀ r : MvPolynomial (Fin s) K,
          MvPolynomial.pderiv i.succ (MvPolynomial.rename Fin.succ r) =
            MvPolynomial.rename Fin.succ (MvPolynomial.pderiv i r) := by
        intro r
        induction r using MvPolynomial.induction_on with
        | h_C c => simp
        | h_add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | h_X r₁ j hj =>
          simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, hj, MvPolynomial.pderiv_X]
          by_cases hji : j = i
          · subst hji; simp
          · have hne : j.succ ≠ i.succ := fun h => hji (Fin.succ_injective _ h)
            simp [hji, hne]
      have hdiff := congr_arg (MvPolynomial.pderiv i.succ) hrel_mv
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hpderiv_ren b, hpderiv_ren a] at hdiff
      have hmul : (MvPolynomial.rename Fin.succ (b * MvPolynomial.pderiv i a - a * MvPolynomial.pderiv i b)) * (p * p) = 0 := by
        rw [map_sub, map_mul, map_mul]
        linear_combination (MvPolynomial.rename Fin.succ b) *
            ((MvPolynomial.rename Fin.succ b) * hW i.succ - p * hdiff + (MvPolynomial.pderiv i.succ p) * hrel_mv) +
          p * (MvPolynomial.rename Fin.succ (MvPolynomial.pderiv i b)) * hrel_mv
      have hzero_ren : MvPolynomial.rename Fin.succ (b * MvPolynomial.pderiv i a - a * MvPolynomial.pderiv i b) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hp hp)
      have hzero : b * MvPolynomial.pderiv i a - a * MvPolynomial.pderiv i b = 0 :=
        MvPolynomial.rename_injective Fin.succ (Fin.succ_injective s) (by rwa [map_zero])
      exact sub_eq_zero.mp hzero
    obtain ⟨c, hc⟩ := ih hb hW_ab
    refine ⟨c, ?_⟩
    have hren_b_ne : MvPolynomial.rename Fin.succ b ≠ 0 :=
      fun h0 => hb (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective s) (by rwa [map_zero]))
    apply mul_left_cancel₀ hren_b_ne
    rw [hrel_mv, hc, map_mul, MvPolynomial.rename_C]
    ring

private lemma ord_add_single {s : ℕ} (d : Fin s →₀ ℕ) (v : Fin s) :
    (d + Finsupp.single v 1).sum (fun _ a => a) = d.sum (fun _ a => a) + 1 := by
  have h1 := Finsupp.sum_add_index' (f := d) (g := Finsupp.single v 1) (h := fun (_ : Fin s) (a : ℕ) => a)
    (fun _ => rfl) (fun _ _ _ => rfl)
  rw [h1, Finsupp.sum_single_index (by rfl)]

private noncomputable def wronskianRow {K F : Type*} [Field K] [Field F] {s t : ℕ}
    (ι : MvPolynomial (Fin s) K →+* F)
    (φ : Fin t → MvPolynomial (Fin s) K) (d : Fin s →₀ ℕ) : Fin t → F :=
  fun j => ι (hasseDeriv d (φ j))

private noncomputable def wronskianSubmodule {K F : Type*} [Field K] [Field F] {s t : ℕ}
    (ι : MvPolynomial (Fin s) K →+* F)
    (φ : Fin t → MvPolynomial (Fin s) K) (k : ℕ) : Submodule F (Fin t → F) :=
  Submodule.span F (wronskianRow ι φ '' {d : Fin s →₀ ℕ | d.sum (fun _ a => a) ≤ k})

private lemma wronskianSubmodule_mono {K F : Type*} [Field K] [Field F] {s t : ℕ}
    (ι : MvPolynomial (Fin s) K →+* F)
    (φ : Fin t → MvPolynomial (Fin s) K) : Monotone (wronskianSubmodule ι φ) :=
  fun _ _ hab => Submodule.span_mono (Set.image_mono fun _ hd => le_trans hd hab)

private lemma wronskianSubmodule_stab_step {K F : Type*} [Field K] [CharZero K] [Field F] {s t : ℕ}
    (ι : MvPolynomial (Fin s) K →+* F)
    (hι_inj : Function.Injective ι)
    (hι_surj : ∀ x : F, ∃ a b : MvPolynomial (Fin s) K, b ≠ 0 ∧ x = ι a / ι b)
    (φ : Fin t → MvPolynomial (Fin s) K) (k : ℕ)
    (hk : wronskianSubmodule ι φ k = wronskianSubmodule ι φ (k + 1)) :
    wronskianSubmodule ι φ (k + 1) = wronskianSubmodule ι φ (k + 2) := by
  classical
  let R := MvPolynomial (Fin s) K
  let row := wronskianRow ι φ
  let M := wronskianSubmodule ι φ
  apply le_antisymm (wronskianSubmodule_mono ι φ (Nat.le_succ _))
  unfold wronskianSubmodule
  rw [Submodule.span_le]
  rintro _ ⟨d', hd', rfl⟩
  by_cases hle : d'.sum (fun _ a => a) ≤ k + 1
  · exact Submodule.subset_span ⟨d', hle, rfl⟩
  · have hd'_pos : 0 < d'.sum (fun _ a => a) := by omega
    have hsupp_ne : d'.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : d'.sum (fun _ a => a) = 0 := by simp [Finsupp.sum, hemp]
      omega
    obtain ⟨v, hv⟩ := hsupp_ne
    have hdv_pos : 0 < d' v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    let d : Fin s →₀ ℕ := d' - Finsupp.single v 1
    have hd'_eq : d' = d + Finsupp.single v 1 := by
      ext w; by_cases hw : w = v
      · subst hw; simp only [d, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [d, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hw)]
    have hd'_le : d'.sum (fun _ a => a) ≤ k + 2 := hd'
    have hd_ord : d.sum (fun _ a => a) ≤ k + 1 := by
      have hsum : d'.sum (fun _ a => a) = d.sum (fun _ a => a) + 1 := by
        rw [hd'_eq, ord_add_single]
      omega
    have hrowd_in : row d ∈ wronskianSubmodule ι φ k := hk ▸ Submodule.subset_span ⟨d, hd_ord, rfl⟩
    unfold wronskianSubmodule at hrowd_in
    rw [Finsupp.mem_span_image_iff_linearCombination] at hrowd_in
    obtain ⟨l, hl_supp, hl_eq⟩ := hrowd_in
    have hclear : ∃ (g : R) (c : (Fin s →₀ ℕ) → R), g ≠ 0 ∧
        ∀ e ∈ l.support, l e = ι (c e) / ι g := by
      let num : (Fin s →₀ ℕ) → R := fun e => (hι_surj (l e)).choose
      let den : (Fin s →₀ ℕ) → R := fun e => (hι_surj (l e)).choose_spec.choose
      have hden_ne : ∀ e, den e ≠ 0 := fun e => (hι_surj (l e)).choose_spec.choose_spec.1
      have hfrac : ∀ e, l e = ι (num e) / ι (den e) := fun e => (hι_surj (l e)).choose_spec.choose_spec.2
      let g : R := ∏ e ∈ l.support, den e
      have hg_ne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hden_ne e
      let c : (Fin s →₀ ℕ) → R := fun e => num e * ∏ e' ∈ l.support.erase e, den e'
      refine ⟨g, c, hg_ne, fun e he => ?_⟩
      rw [hfrac e]
      have hg_eq : g = den e * ∏ e' ∈ l.support.erase e, den e' := (Finset.mul_prod_erase l.support den he).symm
      have hden_i : ι (den e) ≠ 0 := fun h0 => hden_ne e (hι_inj (by rwa [map_zero]))
      have hg_i : ι g ≠ 0 := fun h0 => hg_ne (hι_inj (by rwa [map_zero]))
      rw [div_eq_div_iff hden_i hg_i, hg_eq, map_mul, map_mul]; ring
    obtain ⟨g, c, hg_ne, hc_eq⟩ := hclear
    have hrel_R : ∀ j : Fin t, g * hasseDeriv d (φ j) = ∑ e ∈ l.support, c e * hasseDeriv e (φ j) := by
      intro j
      apply hι_inj
      rw [map_mul, map_sum]
      have hj := congr_fun hl_eq j
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, row, wronskianRow] at hj
      have hg_i : ι g ≠ 0 := fun h0 => hg_ne (hι_inj (by rwa [map_zero]))
      calc ι g * ι (hasseDeriv d (φ j))
          = ι g * ∑ e ∈ l.support, l e * ι (hasseDeriv e (φ j)) := by rw [← hj]
        _ = ∑ e ∈ l.support, ι g * (l e * ι (hasseDeriv e (φ j))) := Finset.mul_sum _ _ _
        _ = ∑ e ∈ l.support, ι (c e * hasseDeriv e (φ j)) := by
            apply Finset.sum_congr rfl; intro e he
            rw [hc_eq e he, map_mul, ← mul_assoc, mul_div_cancel₀ _ hg_i]
    have hdiff_R : ∀ j : Fin t,
        g * (MvPolynomial.C ((d v + 1 : ℕ) : K) * hasseDeriv d' (φ j)) =
        (∑ e ∈ l.support, MvPolynomial.pderiv v (c e) * hasseDeriv e (φ j)) +
        (∑ e ∈ l.support, (c e * MvPolynomial.C ((e v + 1 : ℕ) : K)) * hasseDeriv (e + Finsupp.single v 1) (φ j)) -
        MvPolynomial.pderiv v g * hasseDeriv d (φ j) := by
      intro j
      have h1 := congr_arg (MvPolynomial.pderiv v) (hrel_R j)
      rw [MvPolynomial.pderiv_mul, pderiv_hasseDeriv, ← hd'_eq, map_sum] at h1
      have hrhs : ∑ e ∈ l.support, MvPolynomial.pderiv v (c e * hasseDeriv e (φ j)) =
          (∑ e ∈ l.support, MvPolynomial.pderiv v (c e) * hasseDeriv e (φ j)) +
          (∑ e ∈ l.support, (c e * MvPolynomial.C ((e v + 1 : ℕ) : K)) * hasseDeriv (e + Finsupp.single v 1) (φ j)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _
        rw [MvPolynomial.pderiv_mul, pderiv_hasseDeriv]; ring
      rw [hrhs] at h1
      linear_combination h1
    let α : F := ι (g * MvPolynomial.C ((d v + 1 : ℕ) : K))
    have hα_ne : α ≠ 0 := by
      intro h0
      have h1 : g * MvPolynomial.C ((d v + 1 : ℕ) : K) = 0 := hι_inj (by rwa [map_zero])
      rcases mul_eq_zero.mp h1 with hg0 | hc0
      · exact hg_ne hg0
      · have : ((d v + 1 : ℕ) : K) = 0 := MvPolynomial.C_eq_zero.mp hc0
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d v)) this
    have hα_row : α • row d' =
        (∑ e ∈ l.support, ι (MvPolynomial.pderiv v (c e)) • row e) +
        (∑ e ∈ l.support, ι (c e * MvPolynomial.C ((e v + 1 : ℕ) : K)) • row (e + Finsupp.single v 1)) -
        ι (MvPolynomial.pderiv v g) • row d := by
      ext j
      have h1 := congr_arg ι (hdiff_R j)
      simp only [map_sub, map_add, map_mul, map_sum, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
        Finset.sum_apply, smul_eq_mul, α, row, wronskianRow] at h1 ⊢
      linear_combination h1
    have hα_mem : α • row d' ∈ M (k + 1) := by
      rw [hα_row]
      refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
        have he_ord : e.sum (fun _ a => a) ≤ k := hl_supp (Finset.mem_coe.mpr he)
        exact Submodule.subset_span ⟨e, Nat.le_succ_of_le he_ord, rfl⟩
      · refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
        have he_ord : e.sum (fun _ a => a) ≤ k := hl_supp (Finset.mem_coe.mpr he)
        have he'_ord : (e + Finsupp.single v 1).sum (fun _ a => a) ≤ k + 1 := by
          rw [ord_add_single]; omega
        exact Submodule.subset_span ⟨e + Finsupp.single v 1, he'_ord, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hd_ord, rfl⟩)
    have hmem' : row d' = α⁻¹ • (α • row d') := (inv_smul_smul₀ hα_ne (row d')).symm
    change row d' ∈ M (k + 1)
    rw [hmem']
    exact Submodule.smul_mem _ _ hα_mem

private lemma wronskianSubmodule_stab_all {K F : Type*} [Field K] [CharZero K] [Field F] {s t : ℕ}
    (ι : MvPolynomial (Fin s) K →+* F)
    (hι_inj : Function.Injective ι)
    (hι_surj : ∀ x : F, ∃ a b : MvPolynomial (Fin s) K, b ≠ 0 ∧ x = ι a / ι b)
    (φ : Fin t → MvPolynomial (Fin s) K) (k : ℕ)
    (hk : wronskianSubmodule ι φ k = wronskianSubmodule ι φ (k + 1)) :
    ∀ m, k ≤ m → wronskianSubmodule ι φ k = wronskianSubmodule ι φ m := by
  have hstep : ∀ r, wronskianSubmodule ι φ (k + r) = wronskianSubmodule ι φ (k + r + 1) := by
    intro r
    induction r with
    | zero => simpa using hk
    | succ r ihr => exact wronskianSubmodule_stab_step ι hι_inj hι_surj φ (k + r) ihr
  intro m hkm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction r with
  | zero => simp
  | succ r ihr => exact (ihr (Nat.le_add_right k r)).trans (hstep r)

private lemma wronskianSubmodule_zero_pos {K F : Type*} [Field K] [Field F] {s t : ℕ} [NeZero t]
    (ι : MvPolynomial (Fin s) K →+* F) (hι_inj : Function.Injective ι)
    (φ : Fin t → MvPolynomial (Fin s) K) (hφ : LinearIndependent K φ) :
    1 ≤ Module.finrank F (wronskianSubmodule ι φ 0) := by
  have hrow0_ne : wronskianRow ι φ 0 ≠ 0 := by
    intro h0
    have hφ0 : φ 0 = 0 := by
      have h1 := congr_fun h0 0
      simp only [wronskianRow, hasseDeriv_zero_order, Pi.zero_apply] at h1
      exact hι_inj (by rwa [map_zero])
    exact hφ.ne_zero 0 hφ0
  have hmem0 : wronskianRow ι φ 0 ∈ wronskianSubmodule ι φ 0 :=
    Submodule.subset_span ⟨0, by simp, rfl⟩
  have hne_bot : wronskianSubmodule ι φ 0 ≠ ⊥ :=
    fun hbot => hrow0_ne (by rwa [hbot, Submodule.mem_bot] at hmem0)
  exact Nat.pos_of_ne_zero fun h0 => hne_bot (Submodule.finrank_eq_zero.mp h0)

private lemma wronskianSubmodule_top {K F : Type*} [Field K] [CharZero K] [Field F] {s t : ℕ} [NeZero t]
    (ι : MvPolynomial (Fin s) K →+* F)
    (hι_inj : Function.Injective ι)
    (hι_surj : ∀ x : F, ∃ a b : MvPolynomial (Fin s) K, b ≠ 0 ∧ x = ι a / ι b)
    (φ : Fin t → MvPolynomial (Fin s) K) (hφ : LinearIndependent K φ) :
    wronskianSubmodule ι φ (t - 1) = ⊤ := by
  classical
  let R := MvPolynomial (Fin s) K
  let row := wronskianRow ι φ
  let M := wronskianSubmodule ι φ
  have hM_mono : Monotone M := wronskianSubmodule_mono ι φ
  have hM0_pos : 1 ≤ Module.finrank F (M 0) := wronskianSubmodule_zero_pos ι hι_inj φ hφ
  have hstab_ex : ∃ k ≤ t - 1, M k = M (k + 1) := by
    by_contra hno
    push_neg at hno
    have hgrow : ∀ k ≤ t, k + 1 ≤ Module.finrank F (M k) := by
      intro k
      induction k with
      | zero => intro _; exact hM0_pos
      | succ k ih =>
        intro hkt
        have hlt_k : k ≤ t - 1 := by omega
        have hlt_sub : M k < M (k + 1) := lt_of_le_of_ne (hM_mono (Nat.le_succ k)) (hno k hlt_k)
        have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have hih := ih (Nat.le_of_succ_le hkt)
        omega
    have hbig := hgrow t le_rfl
    have hle : Module.finrank F (M t) ≤ t := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (M t)
    omega
  obtain ⟨k₀, hk₀_le, hk₀_eq⟩ := hstab_ex
  have hall_in : ∀ d : Fin s →₀ ℕ, row d ∈ M (t - 1) := by
    intro d
    have h1 : M k₀ = M (max k₀ (d.sum (fun _ a => a))) :=
      wronskianSubmodule_stab_all ι hι_inj hι_surj φ k₀ hk₀_eq _ (le_max_left _ _)
    have h2 : M k₀ = M (t - 1) := wronskianSubmodule_stab_all ι hι_inj hι_surj φ k₀ hk₀_eq (t - 1) hk₀_le
    rw [← h2, h1]
    exact Submodule.subset_span ⟨d, (le_max_right _ _ : d.sum (fun _ a => a) ≤ max k₀ (d.sum (fun _ a => a))), rfl⟩
  by_contra hne_top
  let rdim := Module.finrank F (M (t - 1))
  have hrdim_lt : rdim < t := by
    have h1 : rdim < Module.finrank F (⊤ : Submodule F (Fin t → F)) :=
      Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
    rwa [finrank_top, Module.finrank_fin_fun] at h1
  let b := Module.finBasis F (M (t - 1))
  let B : Matrix (Fin rdim) (Fin t) F := Matrix.of fun i j => (b i : Fin t → F) j
  have hker_pos : 0 < Module.finrank F (LinearMap.ker B.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have h2 : Module.finrank F (LinearMap.range B.mulVecLin) ≤ rdim := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range B.mulVecLin)
    rw [Module.finrank_fin_fun] at h1; omega
  have hker_ne : LinearMap.ker B.mulVecLin ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_orth : ∀ d : Fin s →₀ ℕ, ∑ j : Fin t, w j * row d j = 0 := by
    intro d
    have hd_mem : row d ∈ M (t - 1) := hall_in d
    have hrepr : (⟨row d, hd_mem⟩ : M (t - 1)) = ∑ i : Fin rdim, b.repr ⟨row d, hd_mem⟩ i • b i :=
      (b.sum_repr ⟨row d, hd_mem⟩).symm
    have hrow_eq : row d = ∑ i : Fin rdim, b.repr ⟨row d, hd_mem⟩ i • (b i : Fin t → F) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congr_arg Subtype.val hrepr
    rw [hrow_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    have hBi : ∑ j : Fin t, (b i : Fin t → F) j * w j = 0 := by
      have h0 := congr_fun (LinearMap.mem_ker.mp hw_ker) i
      simpa [B, Matrix.mulVec, dotProduct] using h0
    calc ∑ j : Fin t, w j * (b.repr ⟨row d, hd_mem⟩ i * (b i : Fin t → F) j)
        = b.repr ⟨row d, hd_mem⟩ i * ∑ j : Fin t, (b i : Fin t → F) j * w j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = 0 := by rw [hBi, mul_zero]
  have hex_a : ∃ a : Fin t → R, a ≠ 0 ∧ ∀ d : Fin s →₀ ℕ, ∑ j : Fin t, a j * hasseDeriv d (φ j) = 0 := by
    let num : Fin t → R := fun j => (hι_surj (w j)).choose
    let den : Fin t → R := fun j => (hι_surj (w j)).choose_spec.choose
    have hden_ne : ∀ j, den j ≠ 0 := fun j => (hι_surj (w j)).choose_spec.choose_spec.1
    have hw_eq : ∀ j, w j = ι (num j) / ι (den j) := fun j => (hι_surj (w j)).choose_spec.choose_spec.2
    let G : R := ∏ j : Fin t, den j
    have hG_ne : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
    let a : Fin t → R := fun j => num j * ∏ j' ∈ Finset.univ.erase j, den j'
    have ha_eq : ∀ j, ι (a j) = ι G * w j := fun j => by
      rw [hw_eq j]
      have hG_split : G = den j * ∏ j' ∈ Finset.univ.erase j, den j' :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ j)).symm
      have hdi : ι (den j) ≠ 0 := fun h0 => hden_ne j (hι_inj (by rwa [map_zero]))
      rw [hG_split, map_mul, map_mul]
      field_simp [hdi]; ring
    refine ⟨a, ?_, fun d => ?_⟩
    · intro h0
      apply hw_ne; ext j
      have hj : ι (a j) = 0 := by rw [h0, Pi.zero_apply, map_zero]
      rw [ha_eq j] at hj
      have hGi : ι G ≠ 0 := fun h => hG_ne (hι_inj (by rwa [map_zero]))
      exact (mul_eq_zero.mp hj).resolve_left hGi
    · apply hι_inj
      rw [map_sum, map_zero]
      calc ∑ j : Fin t, ι (a j * hasseDeriv d (φ j))
          = ∑ j : Fin t, (ι G * w j) * row d j := by
            apply Finset.sum_congr rfl; intro j _; rw [map_mul, ha_eq j]; rfl
        _ = ι G * ∑ j : Fin t, w j * row d j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hw_orth d, mul_zero]
  have hex_card : ∃ m : ℕ, ∃ a : Fin t → R, a ≠ 0 ∧
      (Finset.univ.filter (fun j => a j ≠ 0)).card = m ∧
      ∀ d : Fin s →₀ ℕ, ∑ j : Fin t, a j * hasseDeriv d (φ j) = 0 := by
    obtain ⟨a, ha_ne, ha_eq⟩ := hex_a
    exact ⟨_, a, ha_ne, rfl, ha_eq⟩
  obtain ⟨a, ha_ne, ha_card, ha_eq⟩ := Nat.find_spec hex_card
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha_ne
  have hdiff_a : ∀ (v : Fin s) (d : Fin s →₀ ℕ),
      ∑ j : Fin t, MvPolynomial.pderiv v (a j) * hasseDeriv d (φ j) = 0 := by
    intro v d
    have h1 := congr_arg (MvPolynomial.pderiv v) (ha_eq d)
    rw [map_sum, map_zero] at h1
    have h2 : ∑ j : Fin t, MvPolynomial.pderiv v (a j * hasseDeriv d (φ j)) =
        (∑ j : Fin t, MvPolynomial.pderiv v (a j) * hasseDeriv d (φ j)) +
        MvPolynomial.C ((d v + 1 : ℕ) : K) * ∑ j : Fin t, a j * hasseDeriv (d + Finsupp.single v 1) (φ j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [MvPolynomial.pderiv_mul, pderiv_hasseDeriv]; ring
    rw [h2, ha_eq (d + Finsupp.single v 1), mul_zero, add_zero] at h1
    exact h1
  have hW_a : ∀ (j : Fin t) (v : Fin s),
      a j₀ * MvPolynomial.pderiv v (a j) = a j * MvPolynomial.pderiv v (a j₀) := by
    intro j v
    let b : Fin t → R := fun i => a j₀ * MvPolynomial.pderiv v (a i) - MvPolynomial.pderiv v (a j₀) * a i
    have hb_eq : ∀ d : Fin s →₀ ℕ, ∑ i : Fin t, b i * hasseDeriv d (φ i) = 0 := fun d => by
      calc ∑ i : Fin t, (a j₀ * MvPolynomial.pderiv v (a i) - MvPolynomial.pderiv v (a j₀) * a i) * hasseDeriv d (φ i)
          = a j₀ * (∑ i : Fin t, MvPolynomial.pderiv v (a i) * hasseDeriv d (φ i)) -
            MvPolynomial.pderiv v (a j₀) * (∑ i : Fin t, a i * hasseDeriv d (φ i)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
        _ = 0 := by rw [hdiff_a v d, ha_eq d, mul_zero, mul_zero, sub_self]
    have hb0 : b = 0 := by
      by_contra hb_ne
      have hsub : Finset.univ.filter (fun i => b i ≠ 0) ⊂ Finset.univ.filter (fun i => a i ≠ 0) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => ?_, fun hEq => ?_⟩
        · rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, fun hai => hi.2 ?_⟩
          simp [b, hai]
        · have hj0_in : j₀ ∈ Finset.univ.filter (fun i => a i ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
          rw [← hEq, Finset.mem_filter] at hj0_in
          exact hj0_in.2 (by simp [b]; ring)
      have hlt : (Finset.univ.filter (fun i => b i ≠ 0)).card < Nat.find hex_card := by
        rw [← ha_card]; exact Finset.card_lt_card hsub
      exact Nat.find_min hex_card hlt ⟨b, hb_ne, rfl, hb_eq⟩
    have hbj := congr_fun hb0 j
    simp only [b, Pi.zero_apply, sub_eq_zero] at hbj
    rw [hbj, mul_comm]
  have hex_c : ∀ j : Fin t, ∃ c : K, a j = MvPolynomial.C c * a j₀ := fun j =>
    mv_wronskian_zero_const_mul s hj₀ (hW_a j)
  let c : Fin t → K := fun j => (hex_c j).choose
  have hc_spec : ∀ j, a j = MvPolynomial.C (c j) * a j₀ := fun j => (hex_c j).choose_spec
  have hc_j0 : c j₀ = 1 := by
    have h1 := hc_spec j₀
    have h2 : MvPolynomial.C (c j₀) * a j₀ = MvPolynomial.C (1 : K) * a j₀ := by simpa using h1.symm
    exact MvPolynomial.C_injective _ _ (mul_right_cancel₀ hj₀ h2)
  have hlin_rel : ∑ j : Fin t, c j • φ j = 0 := by
    have h0 := ha_eq 0
    simp only [hasseDeriv_zero_order] at h0
    have hfac : a j₀ * ∑ j : Fin t, c j • φ j = 0 := by
      rw [Finset.mul_sum]
      convert h0 using 1
      apply Finset.sum_congr rfl; intro j _
      rw [hc_spec j, MvPolynomial.smul_eq_C_mul]; ring
    exact (mul_eq_zero.mp hfac).resolve_left hj₀
  exact one_ne_zero (hc_j0 ▸ Fintype.linearIndependent_iff.mp hφ c hlin_rel j₀)

private lemma wronskian_greedy_build {K F : Type*} [Field K] [CharZero K] [Field F] {s t : ℕ} [NeZero t]
    (ι : MvPolynomial (Fin s) K →+* F)
    (hι_inj : Function.Injective ι)
    (hι_surj : ∀ x : F, ∃ a b : MvPolynomial (Fin s) K, b ≠ 0 ∧ x = ι a / ι b)
    (φ : Fin t → MvPolynomial (Fin s) K) (hφ : LinearIndependent K φ) :
    ∀ r (_hr : r ≤ t),
      ∃ D : Fin r → (Fin s →₀ ℕ),
        (∀ i : Fin r, (D i).sum (fun _ a => a) ≤ i.1) ∧
        LinearIndependent F (fun i : Fin r => wronskianRow ι φ (D i)) := by
  classical
  have hM0_pos := wronskianSubmodule_zero_pos ι hι_inj φ hφ
  have hM_top := wronskianSubmodule_top ι hι_inj hι_surj φ hφ
  intro r
  induction r with
  | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
  | succ r ih =>
    intro hr
    obtain ⟨D, hD_ord, hD_lin⟩ := ih (Nat.le_of_succ_le hr)
    let U : Submodule F (Fin t → F) := Submodule.span F (Set.range (fun i : Fin r => wronskianRow ι φ (D i)))
    have hU_dim : Module.finrank F U = r := by
      rw [finrank_span_eq_card hD_lin, Fintype.card_fin]
    have hnot_le : ¬ wronskianSubmodule ι φ r ≤ U := by
      intro hle
      have hMr_dim : Module.finrank F (wronskianSubmodule ι φ r) ≤ r :=
        (Submodule.finrank_mono hle).trans hU_dim.le
      have hex_stab : ∃ k < r, wronskianSubmodule ι φ k = wronskianSubmodule ι φ (k + 1) := by
        by_contra hno
        push_neg at hno
        have hgrow : ∀ k ≤ r, k + 1 ≤ Module.finrank F (wronskianSubmodule ι φ k) := by
          intro k
          induction k with
          | zero => intro _; exact hM0_pos
          | succ k ihk =>
            intro hkr
            have hlt_sub : wronskianSubmodule ι φ k < wronskianSubmodule ι φ (k + 1) :=
              lt_of_le_of_ne (wronskianSubmodule_mono ι φ (Nat.le_succ k)) (hno k (Nat.lt_of_succ_le hkr))
            have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_sub
            have := ihk (Nat.le_of_succ_le hkr)
            omega
        have := hgrow r le_rfl; omega
      obtain ⟨k, hkr, hk_eq⟩ := hex_stab
      have htop_eq : wronskianSubmodule ι φ k = wronskianSubmodule ι φ (t - 1) :=
        wronskianSubmodule_stab_all ι hι_inj hι_surj φ k hk_eq (t - 1) (by omega)
      have hdim_top : Module.finrank F (wronskianSubmodule ι φ k) = t := by
        rw [htop_eq, hM_top, finrank_top, Module.finrank_fin_fun]
      have hMk_le : Module.finrank F (wronskianSubmodule ι φ k) ≤ r :=
        (Submodule.finrank_mono (wronskianSubmodule_mono ι φ (le_of_lt hkr))).trans hMr_dim
      omega
    have hex_d : ∃ d : Fin s →₀ ℕ, d.sum (fun _ a => a) ≤ r ∧ wronskianRow ι φ d ∉ U := by
      by_contra hall
      push_neg at hall
      apply hnot_le
      unfold wronskianSubmodule
      rw [Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      exact hall d hd
    obtain ⟨dr, hdr_ord, hdr_not⟩ := hex_d
    refine ⟨Fin.snoc D dr, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hdr_ord
      · intro j; simpa using hD_ord j
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
      have hglast : g (Fin.last r) = 0 := by
        by_contra hne
        apply hdr_not
        have h2 : g (Fin.last r) • wronskianRow ι φ dr =
            -(∑ j : Fin r, g j.castSucc • wronskianRow ι φ (D j)) :=
          eq_neg_of_add_eq_zero_right hg
        have h1 : wronskianRow ι φ dr =
            -(g (Fin.last r))⁻¹ • ∑ j : Fin r, g j.castSucc • wronskianRow ι φ (D j) := by
          calc wronskianRow ι φ dr = (g (Fin.last r))⁻¹ • (g (Fin.last r) • wronskianRow ι φ dr) :=
                (inv_smul_smul₀ hne _).symm
            _ = -(g (Fin.last r))⁻¹ • ∑ j : Fin r, g j.castSucc • wronskianRow ι φ (D j) := by
                rw [h2, smul_neg, neg_smul]
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      intro i
      refine Fin.lastCases (motive := fun i => g i = 0) hglast (fun j => ?_) i
      rw [hglast, zero_smul, add_zero] at hg
      exact Fintype.linearIndependent_iff.mp hD_lin (fun k => g k.castSucc) hg j

private theorem exists_generalized_wronskian_aux {K F : Type*} [Field K] [CharZero K] [Field F]
    {s t : ℕ} [NeZero t]
    (ι : MvPolynomial (Fin s) K →+* F)
    (hι_inj : Function.Injective ι)
    (hι_surj : ∀ x : F, ∃ a b : MvPolynomial (Fin s) K, b ≠ 0 ∧ x = ι a / ι b)
    (φ : Fin t → MvPolynomial (Fin s) K) (hφ : LinearIndependent K φ) :
    ∃ D : Fin t → (Fin s →₀ ℕ),
      (∀ i : Fin t, (D i).sum (fun _ a => a) ≤ i.1) ∧
      (Matrix.of fun i j : Fin t => hasseDeriv (D i) (φ j)).det ≠ 0 := by
  let R := MvPolynomial (Fin s) K
  obtain ⟨D, hD_ord, hD_lin⟩ := wronskian_greedy_build ι hι_inj hι_surj φ hφ t le_rfl
  refine ⟨D, hD_ord, ?_⟩
  let Wmat : Matrix (Fin t) (Fin t) R := Matrix.of fun i j => hasseDeriv (D i) (φ j)
  let WmatF : Matrix (Fin t) (Fin t) F := ι.mapMatrix Wmat
  have hWmatF_det : WmatF.det ≠ 0 := by
    intro hdet0
    have hker : ∃ v : Fin t → F, v ≠ 0 ∧ Matrix.vecMul v WmatF = 0 := by
      have hdetT : WmatF.transpose.det = 0 := by rw [Matrix.det_transpose, hdet0]
      obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
      refine ⟨v, hv_ne, ?_⟩
      rwa [Matrix.mulVec_transpose] at hv_mul
    obtain ⟨v, hv_ne, hv_eq⟩ := hker
    have hlin : ∑ i : Fin t, v i • wronskianRow ι φ (D i) = 0 := by
      ext j
      have hj := congr_fun hv_eq j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        WmatF, Wmat, wronskianRow] using hj
    have hv0 := Fintype.linearIndependent_iff.mp hD_lin v hlin
    exact hv_ne (funext hv0)
  intro h0
  apply hWmatF_det
  rw [show WmatF = ι.mapMatrix Wmat from rfl, ← RingHom.map_det, h0, map_zero]

/-- **Generalized Wronskian Lemma** over any `[Field K] [CharZero K]`:
Given `t ≥ 1` `K`-linearly independent polynomials `φ : Fin t → MvPolynomial (Fin s) K`,
there exist Hasse derivative multi-indices `D : Fin t → (Fin s →₀ ℕ)` with
`∀ i, (D i).sum (fun _ a => a) ≤ i.1` and `(Matrix.of fun i j => hasseDeriv (D i) (φ j)).det ≠ 0`! -/
theorem exists_generalized_wronskian {K : Type*} [Field K] [CharZero K]
    {s t : ℕ} [NeZero t] (φ : Fin t → MvPolynomial (Fin s) K)
    (hφ : LinearIndependent K φ) :
    ∃ D : Fin t → (Fin s →₀ ℕ),
      (∀ i : Fin t, (D i).sum (fun _ a => a) ≤ i.1) ∧
      (Matrix.of fun i j : Fin t => hasseDeriv (D i) (φ j)).det ≠ 0 := by
  let R := MvPolynomial (Fin s) K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have hι_inj : Function.Injective ι := IsFractionRing.injective R F
  have hι_surj : ∀ x : F, ∃ a b : R, b ≠ 0 ∧ x = ι a / ι b := fun x => by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) x
    refine ⟨a, b.1, mem_nonZeroDivisors_iff_ne_zero.mp b.2, ?_⟩
    have hb_ne : ι b.1 ≠ 0 := fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp b.2 (hι_inj (by rwa [map_zero]))
    exact (eq_div_iff hb_ne).mpr hab
  exact exists_generalized_wronskian_aux ι hι_inj hι_surj φ hφ

end GeneralizedWronskian

end SchmidtMod2b

-- ==================== FX96_Mod1_SiegelAux.lean ====================

/-!
# FX96 Module 1: Sup-Norm, Siegel's Lemma, Chebyshev Counting, and Auxiliary Polynomial

Self-contained `v4.16.0` foundation for Roth's Theorem:
1. `supNormZ` on `MvPolynomial σ ℤ` with exact disjoint-variable product identity
   `supNormZ (rename inl U * rename inr V) = supNormZ U * supNormZ V`.
2. `siegel_lemma_nat`: pure `ℕ`-bound pigeonhole Siegel's Lemma.
3. `count_low_index_le`: elementary variance/Chebyshev bound on low-index lattice points.
4. `alg_int_pow_repr` & `exists_aux_poly`: auxiliary polynomial with high index at an algebraic integer `α`.
-/

namespace FX96Mod1

open scoped BigOperators
open Finset SchmidtMod2b

section SupNorm

variable {σ τ : Type*}

/-- Sup-norm of an integer multivariate polynomial: maximum `natAbs` of its coefficients. -/
noncomputable def supNormZ (P : MvPolynomial σ ℤ) : ℕ :=
  P.support.sup fun m => (P.coeff m).natAbs

@[simp] lemma supNormZ_zero : supNormZ (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supNormZ]

lemma natAbs_coeff_le_supNormZ (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ supNormZ P := by
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun k => (P.coeff k).natAbs) hm
  · rw [MvPolynomial.not_mem_support_iff.mp hm]; simp

lemma supNormZ_le_iff {P : MvPolynomial σ ℤ} {B : ℕ} :
    supNormZ P ≤ B ↔ ∀ m : σ →₀ ℕ, (P.coeff m).natAbs ≤ B := by
  constructor
  · intro h m; exact le_trans (natAbs_coeff_le_supNormZ P m) h
  · intro h; exact Finset.sup_le fun m _ => h m

lemma supNormZ_eq_zero_iff (P : MvPolynomial σ ℤ) : supNormZ P = 0 ↔ P = 0 := by
  constructor
  · intro h
    ext m
    have h1 := le_trans (natAbs_coeff_le_supNormZ P m) (le_of_eq h)
    simpa [Nat.le_zero, Int.natAbs_eq_zero] using h1
  · rintro rfl; simp

lemma supNormZ_pos_of_ne_zero {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : 1 ≤ supNormZ P := by
  have h0 : supNormZ P ≠ 0 := fun h => hP ((supNormZ_eq_zero_iff P).mp h)
  omega

lemma supNormZ_neg (P : MvPolynomial σ ℤ) : supNormZ (-P) = supNormZ P := by
  apply le_antisymm
  · rw [supNormZ_le_iff]; intro m
    rw [MvPolynomial.coeff_neg, Int.natAbs_neg]
    exact natAbs_coeff_le_supNormZ P m
  · rw [supNormZ_le_iff]; intro m
    have := natAbs_coeff_le_supNormZ (-P) m
    rwa [MvPolynomial.coeff_neg, Int.natAbs_neg] at this

lemma supNormZ_add_le (P Q : MvPolynomial σ ℤ) :
    supNormZ (P + Q) ≤ supNormZ P + supNormZ Q := by
  rw [supNormZ_le_iff]; intro m
  rw [MvPolynomial.coeff_add]
  exact le_trans (Int.natAbs_add_le _ _)
    (Nat.add_le_add (natAbs_coeff_le_supNormZ P m) (natAbs_coeff_le_supNormZ Q m))

lemma finset_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

lemma supNormZ_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supNormZ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supNormZ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (supNormZ_add_le _ _) (Nat.add_le_add_left ih _)

lemma supNormZ_C_mul (c : ℤ) (P : MvPolynomial σ ℤ) :
    supNormZ (MvPolynomial.C c * P) = c.natAbs * supNormZ P := by
  apply le_antisymm
  · rw [supNormZ_le_iff]; intro m
    rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (natAbs_coeff_le_supNormZ P m)
  · by_cases hP : P = 0
    · simp [hP]
    · have hne : P.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he; apply hP; ext m
        have : m ∉ P.support := by simp [he]
        exact MvPolynomial.not_mem_support_iff.mp this
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P.support (fun k => (P.coeff k).natAbs) hne
      have hsup : supNormZ P = (P.coeff m).natAbs := by
        apply le_antisymm
        · exact Finset.sup_le fun k hk => hmax k hk
        · exact Finset.le_sup (f := fun k => (P.coeff k).natAbs) hm
      rw [hsup, ← Int.natAbs_mul, ← MvPolynomial.coeff_C_mul]
      exact natAbs_coeff_le_supNormZ (MvPolynomial.C c * P) m

/-- Exact sup-norm multiplicativity for polynomials in disjoint variable sets `σ ⊕ τ`! -/
lemma supNormZ_mul_disjoint (U : MvPolynomial σ ℤ) (V : MvPolynomial τ ℤ) :
    supNormZ (MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr V) =
      supNormZ U * supNormZ V := by
  classical
  have hcoeff : ∀ m : σ ⊕ τ →₀ ℕ,
      (MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr V).coeff m =
        U.coeff (m.comapDomain Sum.inl Sum.inl_injective.injOn) *
        V.coeff (m.comapDomain Sum.inr Sum.inr_injective.injOn) := by
    intro m
    let mL : σ →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
    let mR : τ →₀ ℕ := m.comapDomain Sum.inr Sum.inr_injective.injOn
    let eL : σ ⊕ τ →₀ ℕ := mL.mapDomain Sum.inl
    let eR : σ ⊕ τ →₀ ℕ := mR.mapDomain Sum.inr
    have hm_eq : eL + eR = m := by
      ext x; cases x with
      | inl a =>
        simp only [Finsupp.add_apply, eL, eR, mL, mR]
        rw [Finsupp.mapDomain_apply Sum.inl_injective,
            Finsupp.mapDomain_notin_range _ _ (by rintro ⟨b, h⟩; cases h)]
        simp [Finsupp.comapDomain_apply]
      | inr b =>
        simp only [Finsupp.add_apply, eL, eR, mL, mR]
        rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨a, h⟩; cases h),
            Finsupp.mapDomain_apply Sum.inr_injective]
        simp [Finsupp.comapDomain_apply]
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (eL, eR)]
    · rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective,
          MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective]
    · rintro ⟨a, b⟩ hab hne
      have hab_eq : a + b = m := Finset.mem_antidiagonal.mp hab
      by_cases ha : ∃ a' : σ →₀ ℕ, a'.mapDomain Sum.inl = a
      · rcases ha with ⟨a', rfl⟩
        by_cases hb : ∃ b' : τ →₀ ℕ, b'.mapDomain Sum.inr = b
        · rcases hb with ⟨b', rfl⟩
          exfalso; apply hne
          have ha' : a' = mL := by
            ext x
            have hx := congr_arg (fun f : σ ⊕ τ →₀ ℕ => f (Sum.inl x)) hab_eq
            simp only [Finsupp.add_apply] at hx
            rw [Finsupp.mapDomain_apply Sum.inl_injective,
                Finsupp.mapDomain_notin_range _ _ (by rintro ⟨y, h⟩; cases h), add_zero] at hx
            simp [mL, Finsupp.comapDomain_apply, hx]
          have hb' : b' = mR := by
            ext y
            have hy := congr_arg (fun f : σ ⊕ τ →₀ ℕ => f (Sum.inr y)) hab_eq
            simp only [Finsupp.add_apply] at hy
            rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨x, h⟩; cases h),
                Finsupp.mapDomain_apply Sum.inr_injective, zero_add] at hy
            simp [mR, Finsupp.comapDomain_apply, hy]
          rw [ha', hb']
        · have h0 : (MvPolynomial.rename Sum.inr V).coeff b = 0 := by
            rw [MvPolynomial.coeff_rename_eq_zero]
            intro b' hb'; exact (hb ⟨b', hb'⟩).elim
          rw [h0, mul_zero]
      · have h0 : (MvPolynomial.rename Sum.inl U).coeff a = 0 := by
          rw [MvPolynomial.coeff_rename_eq_zero]
          intro a' ha'; exact (ha ⟨a', ha'⟩).elim
        rw [h0, zero_mul]
    · intro hnot
      exfalso; exact hnot (Finset.mem_antidiagonal.mpr hm_eq)
  apply le_antisymm
  · rw [supNormZ_le_iff]; intro m
    rw [hcoeff m, Int.natAbs_mul]
    exact Nat.mul_le_mul (natAbs_coeff_le_supNormZ U _) (natAbs_coeff_le_supNormZ V _)
  · by_cases hU : U = 0
    · simp [hU]
    · by_cases hV : V = 0
      · simp [hV]
      · have hUne : U.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro he; apply hU; ext m
          exact MvPolynomial.not_mem_support_iff.mp (by simp [he])
        have hVne : V.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro he; apply hV; ext m
          exact MvPolynomial.not_mem_support_iff.mp (by simp [he])
        obtain ⟨mU, hmU, hmaxU⟩ := Finset.exists_max_image U.support (fun k => (U.coeff k).natAbs) hUne
        obtain ⟨mV, hmV, hmaxV⟩ := Finset.exists_max_image V.support (fun k => (V.coeff k).natAbs) hVne
        have hsU : supNormZ U = (U.coeff mU).natAbs :=
          le_antisymm (Finset.sup_le hmaxU) (Finset.le_sup (f := fun k => (U.coeff k).natAbs) hmU)
        have hsV : supNormZ V = (V.coeff mV).natAbs :=
          le_antisymm (Finset.sup_le hmaxV) (Finset.le_sup (f := fun k => (V.coeff k).natAbs) hmV)
        rw [hsU, hsV, ← Int.natAbs_mul]
        let m : σ ⊕ τ →₀ ℕ := mU.mapDomain Sum.inl + mV.mapDomain Sum.inr
        have h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = mU := by
          ext x; simp only [m, Finsupp.comapDomain_apply, Finsupp.add_apply]
          rw [Finsupp.mapDomain_apply Sum.inl_injective,
              Finsupp.mapDomain_notin_range _ _ (by rintro ⟨y, h⟩; cases h), add_zero]
        have h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = mV := by
          ext y; simp only [m, Finsupp.comapDomain_apply, Finsupp.add_apply]
          rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨x, h⟩; cases h),
              Finsupp.mapDomain_apply Sum.inr_injective, zero_add]
        have hm_coeff : (MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr V).coeff m =
            U.coeff mU * V.coeff mV := by
          rw [hcoeff m, h1, h2]
        rw [← hm_coeff]
        exact natAbs_coeff_le_supNormZ _ m

lemma supNormZ_rename_le {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    supNormZ (MvPolynomial.rename f P) = supNormZ P := by
  apply le_antisymm
  · rw [supNormZ_le_iff]; intro m
    by_cases hm : ∃ a : σ →₀ ℕ, a.mapDomain f = m
    · rcases hm with ⟨a, rfl⟩
      rw [MvPolynomial.coeff_rename_mapDomain _ hf]
      exact natAbs_coeff_le_supNormZ P a
    · rw [MvPolynomial.coeff_rename_eq_zero f P m (fun a ha => (hm ⟨a, ha⟩).elim)]
      simp
  · rw [supNormZ_le_iff]; intro a
    rw [← MvPolynomial.coeff_rename_mapDomain f hf P a]
    exact natAbs_coeff_le_supNormZ (MvPolynomial.rename f P) (a.mapDomain f)

lemma choose_le_two_pow_le (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hkn : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkn)]; exact Nat.zero_le _

/-- Bound on `supNormZ (hasseDeriv k P)` when `∀ v, P.degreeOf v ≤ d v` (in `Fin m`). -/
lemma supNormZ_hasseDeriv_le {m : ℕ} (k : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) ℤ)
    (d : Fin m → ℕ) (hd : ∀ j, P.degreeOf j ≤ d j) :
    supNormZ (hasseDeriv k P) ≤ 2 ^ (∑ j : Fin m, d j) * supNormZ P := by
  rw [supNormZ_le_iff]; intro a
  rw [coeff_hasseDeriv, Int.natAbs_mul, Int.natAbs_ofNat]
  by_cases h0 : P.coeff (a + k) = 0
  · simp [h0]
  · have hmem : a + k ∈ P.support := MvPolynomial.mem_support_iff.mpr h0
    have hle : ∀ j : Fin m, a j + k j ≤ d j := by
      intro j
      have h1 : (a + k) j ≤ P.degreeOf j := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun n : Fin m →₀ ℕ => n j) hmem
      exact le_trans h1 (hd j)
    have hprod : ∏ j ∈ k.support, (a j + k j).choose (k j) ≤ 2 ^ (∑ j : Fin m, d j) := by
      calc ∏ j ∈ k.support, (a j + k j).choose (k j)
          ≤ ∏ j ∈ k.support, 2 ^ (a j + k j) :=
            Finset.prod_le_prod' fun j _ => choose_le_two_pow_le _ _
        _ ≤ ∏ j ∈ k.support, 2 ^ (d j) :=
            Finset.prod_le_prod' fun j _ => Nat.pow_le_pow_right (by norm_num) (hle j)
        _ ≤ ∏ j : Fin m, 2 ^ (d j) :=
            Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) fun j _ _ =>
              Nat.one_le_pow _ _ (by norm_num)
        _ = 2 ^ (∑ j : Fin m, d j) := by rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.mul_le_mul hprod (natAbs_coeff_le_supNormZ P (a + k))

/-- Bound on `supNormZ (P * Q)` using degree bounds on `P`. -/
lemma supNormZ_mul_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ)
    (d : Fin m → ℕ) (hd : ∀ j, P.degreeOf j ≤ d j) :
    supNormZ (P * Q) ≤ (∏ j : Fin m, (d j + 1)) * supNormZ P * supNormZ Q := by
  classical
  rw [supNormZ_le_iff]; intro a
  rw [MvPolynomial.coeff_mul]
  let S : Finset ((Fin m →₀ ℕ) × (Fin m →₀ ℕ)) :=
    (Finset.antidiagonal a).filter (fun p => p.1 ∈ P.support)
  have hsum : ∑ p ∈ Finset.antidiagonal a, P.coeff p.1 * Q.coeff p.2 =
      ∑ p ∈ S, P.coeff p.1 * Q.coeff p.2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    simp only [S, Finset.mem_filter, hp, true_and] at hnot
    rw [MvPolynomial.not_mem_support_iff.mp hnot, zero_mul]
  rw [hsum]
  have hcard : S.card ≤ ∏ j : Fin m, (d j + 1) := by
    have hinj : S.card ≤ P.support.card := by
      have : S.image Prod.fst ⊆ P.support := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2
      have hfst : Set.InjOn Prod.fst (S : Set ((Fin m →₀ ℕ) × (Fin m →₀ ℕ))) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp₁).1
        have h2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp₂).1
        ext j
        · exact congr_arg (fun f : Fin m →₀ ℕ => f j) heq
        · have hj1 := congr_arg (fun f : Fin m →₀ ℕ => f j) h1
          have hj2 := congr_arg (fun f : Fin m →₀ ℕ => f j) h2
          have hj3 := congr_arg (fun f : Fin m →₀ ℕ => f j) heq
          simp only [Finsupp.add_apply] at hj1 hj2
          dsimp only at hj3
          omega
      rw [← Finset.card_image_of_injOn hfst]
      exact Finset.card_le_card this
    refine le_trans hinj ?_
    let box : Finset (Fin m →₀ ℕ) :=
      (Fintype.piFinset (fun j : Fin m => Finset.range (d j + 1))).image
        (fun f => Finsupp.equivFunOnFinite.symm f)
    have hsub : P.support ⊆ box := by
      intro n hn
      rw [Finset.mem_image]
      refine ⟨fun j => n j, ?_, by ext j; simp⟩
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have h1 : n j ≤ P.degreeOf j := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun k : Fin m →₀ ℕ => k j) hn
      exact le_trans h1 (hd j)
    calc P.support.card ≤ box.card := Finset.card_le_card hsub
      _ ≤ (Fintype.piFinset (fun j : Fin m => Finset.range (d j + 1))).card := Finset.card_image_le
      _ = ∏ j : Fin m, (d j + 1) := by simp
  calc (∑ p ∈ S, P.coeff p.1 * Q.coeff p.2).natAbs
      ≤ ∑ p ∈ S, (P.coeff p.1 * Q.coeff p.2).natAbs := finset_natAbs_sum_le _ _
    _ ≤ ∑ _p ∈ S, (supNormZ P * supNormZ Q) := by
        apply Finset.sum_le_sum; intro p _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (natAbs_coeff_le_supNormZ P p.1) (natAbs_coeff_le_supNormZ Q p.2)
    _ = S.card * (supNormZ P * supNormZ Q) := by simp
    _ ≤ (∏ j : Fin m, (d j + 1)) * supNormZ P * supNormZ Q := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ hcard

end SupNorm

section SiegelLemma

/-- **Siegel's Lemma over `ℤ`** (pure `ℕ` pigeonhole bound).
If `∀ i j, |A i j| ≤ B` and `(N * B * H + 1) ^ M < (H + 1) ^ N`, then there exists a nonzero
`x : Fin N → ℤ` with `∀ j, |x j| ≤ H` and `∀ i, ∑ j, A i j * x j = 0`. -/
theorem siegel_lemma_nat {M N : ℕ} (A : Fin M → Fin N → ℤ) (B H : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ B)
    (hcard : (N * B * H + 1) ^ M < (H + 1) ^ N) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧ (∀ j, (x j).natAbs ≤ H) ∧ (∀ i, ∑ j, A i j * x j = 0) := by
  classical
  -- Domain: `{y : Fin N → Fin (H + 1)}` of cardinality `(H + 1)^N`.
  -- For each row `i`, let `negSum i = ∑_{A i j < 0} (-A i j) * H` and `posSum i = ∑_{A i j ≥ 0} A i j * H`.
  -- Then `0 ≤ (∑ j, A i j * y j) + negSum i ≤ posSum i + negSum i ≤ N * B * H`.
  let negSum : Fin M → ℤ := fun i =>
    ∑ j : Fin N, if A i j < 0 then (-A i j) * (H : ℤ) else 0
  have hval_bounds : ∀ (y : Fin N → Fin (H + 1)) (i : Fin M),
      0 ≤ (∑ j : Fin N, A i j * ((y j : ℕ) : ℤ)) + negSum i ∧
      (∑ j : Fin N, A i j * ((y j : ℕ) : ℤ)) + negSum i ≤ (N * B * H : ℕ) := by
    intro y i
    have hcomb : (∑ j : Fin N, A i j * ((y j : ℕ) : ℤ)) + negSum i =
        ∑ j : Fin N, (A i j * ((y j : ℕ) : ℤ) + if A i j < 0 then (-A i j) * (H : ℤ) else 0) := by
      simp only [negSum, ← Finset.sum_add_distrib]
    rw [hcomb]
    constructor
    · apply Finset.sum_nonneg; intro j _
      have hy : ((y j : ℕ) : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y j).2
      have hy0 : (0 : ℤ) ≤ ((y j : ℕ) : ℤ) := by positivity
      split_ifs with hlt
      · nlinarith
      · push_neg at hlt; nlinarith
    · calc ∑ j : Fin N, (A i j * ((y j : ℕ) : ℤ) + if A i j < 0 then (-A i j) * (H : ℤ) else 0)
          ≤ ∑ _j : Fin N, ((B : ℤ) * (H : ℤ)) := by
            apply Finset.sum_le_sum; intro j _
            have hB : |A i j| ≤ (B : ℤ) := by
              rw [← Int.natCast_natAbs]; exact_mod_cast hA i j
            have hy : ((y j : ℕ) : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y j).2
            have hy0 : (0 : ℤ) ≤ ((y j : ℕ) : ℤ) := by positivity
            split_ifs with hlt
            · have hneg : -A i j ≤ (B : ℤ) := by linarith [neg_le_abs (A i j)]
              nlinarith
            · push_neg at hlt
              have hpos : A i j ≤ (B : ℤ) := by linarith [le_abs_self (A i j)]
              nlinarith
        _ = (N * B * H : ℕ) := by simp [mul_assoc]
  let f : (Fin N → Fin (H + 1)) → (Fin M → Fin (N * B * H + 1)) := fun y i =>
    ⟨((∑ j : Fin N, A i j * ((y j : ℕ) : ℤ)) + negSum i).toNat, by
      have ⟨h0, hle⟩ := hval_bounds y i
      omega⟩
  have hcard_lt : Fintype.card (Fin M → Fin (N * B * H + 1)) <
      Fintype.card (Fin N → Fin (H + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    exact hcard
  obtain ⟨y₁, y₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  refine ⟨fun j => ((y₁ j : ℕ) : ℤ) - ((y₂ j : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro h0; apply hne; ext j
    have hj := congr_fun h0 j
    simp only [Pi.zero_apply, sub_eq_zero] at hj
    exact_mod_cast hj
  · intro j
    dsimp only
    have h1 : (y₁ j : ℕ) ≤ H := Nat.le_of_lt_succ (y₁ j).2
    have h2 : (y₂ j : ℕ) ≤ H := Nat.le_of_lt_succ (y₂ j).2
    omega
  · intro i
    have hi : (f y₁ i).val = (f y₂ i).val := congr_arg Fin.val (congr_fun hfeq i)
    simp only [f] at hi
    have h1 := (hval_bounds y₁ i).1
    have h2 := (hval_bounds y₂ i).1
    have heq : (∑ j : Fin N, A i j * ((y₁ j : ℕ) : ℤ)) + negSum i =
        (∑ j : Fin N, A i j * ((y₂ j : ℕ) : ℤ)) + negSum i := by omega
    have heq' : ∑ j : Fin N, A i j * ((y₁ j : ℕ) : ℤ) =
        ∑ j : Fin N, A i j * ((y₂ j : ℕ) : ℤ) := add_right_cancel heq
    calc ∑ j : Fin N, A i j * (((y₁ j : ℕ) : ℤ) - ((y₂ j : ℕ) : ℤ))
        = (∑ j : Fin N, A i j * ((y₁ j : ℕ) : ℤ)) - ∑ j : Fin N, A i j * ((y₂ j : ℕ) : ℤ) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr heq'

end SiegelLemma

section ChebyshevCount

/-- Elementary mean-zero identity for uniform `{0, ..., d}`: `∑_{a=0}^d (a/d - 1/2) = 0`. -/
private lemma sum_centered_uniform (d : ℕ) (hd : 0 < d) :
    ∑ a : Fin (d + 1), (((a : ℕ) : ℝ) / (d : ℝ) - 1 / 2) = 0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let rev : Fin (d + 1) ≃ Fin (d + 1) := Fin.revPerm
  have hrev : ∑ a : Fin (d + 1), (((a : ℕ) : ℝ) / (d : ℝ) - 1 / 2) =
      ∑ a : Fin (d + 1), -(((a : ℕ) : ℝ) / (d : ℝ) - 1 / 2) := by
    conv_lhs => rw [← Equiv.sum_comp rev]
    apply Finset.sum_congr rfl; intro a _
    have hval : ((rev a : ℕ) : ℝ) = (d : ℝ) - ((a : ℕ) : ℝ) := by
      have ha : (a : ℕ) ≤ d := Nat.le_of_lt_succ a.2
      simp only [rev, Fin.revPerm_apply, Fin.val_rev]
      rw [show d + 1 - ((a : ℕ) + 1) = d - (a : ℕ) by omega, Nat.cast_sub ha]
    rw [hval]; field_simp; ring
  rw [Finset.sum_neg_distrib] at hrev
  linarith

/-- Variance bound for uniform `{0, ..., d}`: `∑_{a=0}^d (a/d - 1/2)^2 ≤ (d + 1) / 4`. -/
private lemma sum_sq_centered_uniform (d : ℕ) (hd : 0 < d) :
    ∑ a : Fin (d + 1), (((a : ℕ) : ℝ) / (d : ℝ) - 1 / 2) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) / 4 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc ∑ a : Fin (d + 1), (((a : ℕ) : ℝ) / (d : ℝ) - 1 / 2) ^ 2
      ≤ ∑ _a : Fin (d + 1), ((1 / 4 : ℝ)) := by
        apply Finset.sum_le_sum; intro a _
        have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) / (d : ℝ) := by positivity
        have ha1 : ((a : ℕ) : ℝ) / (d : ℝ) ≤ 1 := by
          rw [div_le_one hdR]
          exact_mod_cast Nat.le_of_lt_succ a.2
        nlinarith
    _ = ((d + 1 : ℕ) : ℝ) / 4 := by
        simp [Finset.sum_const, Finset.card_univ]; ring

/-- **Chebyshev / Variance Counting Bound**:
The number of `k : ∀ j : Fin m, Fin (d j + 1)` with `∑ j, k j / d j ≤ m * (1/2 - δ)` is at most
`(∏ j, (d j + 1)) / (4 * m * δ^2)`. -/
theorem count_low_index_le {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) (hd : ∀ j, 0 < d j)
    (δ : ℝ) (hδ : 0 < δ) :
    ((Finset.univ.filter (fun k : ∀ j : Fin m, Fin (d j + 1) =>
      ∑ j : Fin m, ((k j : ℕ) : ℝ) / (d j : ℝ) ≤ (m : ℝ) * (1 / 2 - δ))).card : ℝ) ≤
    (∏ j : Fin m, ((d j + 1 : ℕ) : ℝ)) / (4 * (m : ℝ) * δ ^ 2) := by
  classical
  let Box := (∀ j : Fin m, Fin (d j + 1))
  let X : Fin m → Box → ℝ := fun j k => ((k j : ℕ) : ℝ) / (d j : ℝ) - 1 / 2
  let Low : Finset Box := Finset.univ.filter fun k =>
    ∑ j : Fin m, ((k j : ℕ) : ℝ) / (d j : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)
  -- Step 1: Lower bound `∑_{k ∈ Box} (∑_j X j k)^2 ≥ Low.card * (m * δ)^2`.
  have hlow : (Low.card : ℝ) * ((m : ℝ) * δ) ^ 2 ≤
      ∑ k : Box, (∑ j : Fin m, X j k) ^ 2 := by
    calc (Low.card : ℝ) * ((m : ℝ) * δ) ^ 2
        = ∑ _k ∈ Low, ((m : ℝ) * δ) ^ 2 := by simp
      _ ≤ ∑ k ∈ Low, (∑ j : Fin m, X j k) ^ 2 := by
          apply Finset.sum_le_sum; intro k hk
          have hle := (Finset.mem_filter.mp hk).2
          have hsum : ∑ j : Fin m, X j k =
              (∑ j : Fin m, ((k j : ℕ) : ℝ) / (d j : ℝ)) - (m : ℝ) / 2 := by
            simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
          have hneg : ∑ j : Fin m, X j k ≤ -((m : ℝ) * δ) := by linarith
          have hpos : (0 : ℝ) ≤ (m : ℝ) * δ := by positivity
          nlinarith
      _ ≤ ∑ k : Box, (∑ j : Fin m, X j k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  -- Step 2: Expand `∑_k (∑_j X j k)^2 = ∑_{j₁, j₂} ∑_k X j₁ k * X j₂ k`.
  have hexpand : ∑ k : Box, (∑ j : Fin m, X j k) ^ 2 =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ k : Box, X j₁ k * X j₂ k := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j₁ _
    rw [Finset.sum_comm]
  -- Helper: sum of a product over `Box = ∀ j, Fin (d j + 1)` equals product of sums!
  have hpi_sum : ∀ f : ∀ j : Fin m, Fin (d j + 1) → ℝ,
      ∑ k : Box, ∏ j : Fin m, f j (k j) = ∏ j : Fin m, ∑ a : Fin (d j + 1), f j a := by
    intro f
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun j : Fin m => fun a : Fin (d j + 1) => f j a)).symm
  -- Step 3: Cross terms `j₁ ≠ j₂` vanish; diagonal terms `j₁ = j₂` are `≤ (1/4) * ∏ (d j + 1)`.
  have hcross : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ∑ k : Box, X j₁ k * X j₂ k = 0 := by
    intro j₁ j₂ hne
    let f : ∀ j : Fin m, Fin (d j + 1) → ℝ := fun j a =>
      if j = j₁ then ((a : ℕ) : ℝ) / (d j : ℝ) - 1 / 2
      else if j = j₂ then ((a : ℕ) : ℝ) / (d j : ℝ) - 1 / 2
      else 1
    have hprod_eq : ∀ k : Box, X j₁ k * X j₂ k = ∏ j : Fin m, f j (k j) := by
      intro k
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
      have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj₂_mem]
      have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, f j (k j) = 1 := by
        apply Finset.prod_eq_one; intro j hj
        have h1 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
        have h2 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [f, h1, h2]
      rw [hrest, mul_one]
      simp [f, X, hne.symm]
    simp_rw [hprod_eq]
    rw [hpi_sum f]
    apply Finset.prod_eq_zero (Finset.mem_univ j₁)
    simp only [f, ↓reduceIte]
    exact sum_centered_uniform (d j₁) (hd j₁)
  have hdiag : ∀ j₀ : Fin m,
      ∑ k : Box, X j₀ k * X j₀ k ≤ (1 / 4 : ℝ) * ∏ j : Fin m, ((d j + 1 : ℕ) : ℝ) := by
    intro j₀
    let f : ∀ j : Fin m, Fin (d j + 1) → ℝ := fun j a =>
      if j = j₀ then (((a : ℕ) : ℝ) / (d j : ℝ) - 1 / 2) ^ 2 else 1
    have hprod_eq : ∀ k : Box, X j₀ k * X j₀ k = ∏ j : Fin m, f j (k j) := by
      intro k
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hrest : ∏ j ∈ Finset.univ.erase j₀, f j (k j) = 1 := by
        apply Finset.prod_eq_one; intro j hj
        have h1 : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [f, h1]
      rw [hrest, mul_one]; simp [f, X, sq]
    simp_rw [hprod_eq]
    rw [hpi_sum f]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : ∏ j ∈ Finset.univ.erase j₀, ∑ a : Fin (d j + 1), f j a =
        ∏ j ∈ Finset.univ.erase j₀, ((d j + 1 : ℕ) : ℝ) := by
      apply Finset.prod_congr rfl; intro j hj
      have h1 : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [f, h1]
    rw [hrest]
    have h0 : ∑ a : Fin (d j₀ + 1), f j₀ a ≤ ((d j₀ + 1 : ℕ) : ℝ) / 4 := by
      simpa [f] using sum_sq_centered_uniform (d j₀) (hd j₀)
    have hnonneg : (0 : ℝ) ≤ ∏ j ∈ Finset.univ.erase j₀, ((d j + 1 : ℕ) : ℝ) := by positivity
    calc (∑ a : Fin (d j₀ + 1), f j₀ a) * ∏ j ∈ Finset.univ.erase j₀, ((d j + 1 : ℕ) : ℝ)
        ≤ (((d j₀ + 1 : ℕ) : ℝ) / 4) * ∏ j ∈ Finset.univ.erase j₀, ((d j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h0 hnonneg
      _ = (1 / 4 : ℝ) * (((d j₀ + 1 : ℕ) : ℝ) * ∏ j ∈ Finset.univ.erase j₀, ((d j + 1 : ℕ) : ℝ)) := by
          ring
      _ = (1 / 4 : ℝ) * ∏ j : Fin m, ((d j + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_prod_erase Finset.univ (fun j => ((d j + 1 : ℕ) : ℝ)) (Finset.mem_univ j₀)]
  -- Step 4: Combine upper and lower bounds.
  have hup : ∑ k : Box, (∑ j : Fin m, X j k) ^ 2 ≤
      ((m : ℝ) / 4) * ∏ j : Fin m, ((d j + 1 : ℕ) : ℝ) := by
    rw [hexpand]
    calc ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ k : Box, X j₁ k * X j₂ k
        = ∑ j₁ : Fin m, ∑ k : Box, X j₁ k * X j₁ k := by
          apply Finset.sum_congr rfl; intro j₁ _
          rw [Finset.sum_eq_single j₁]
          · intro j₂ _ hne; exact hcross j₁ j₂ hne.symm
          · intro h; exact (h (Finset.mem_univ j₁)).elim
      _ ≤ ∑ _j₁ : Fin m, ((1 / 4 : ℝ) * ∏ j : Fin m, ((d j + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j₁ _ => hdiag j₁
      _ = ((m : ℝ) / 4) * ∏ j : Fin m, ((d j + 1 : ℕ) : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  have hcomb : (Low.card : ℝ) * ((m : ℝ) * δ) ^ 2 ≤
      ((m : ℝ) / 4) * ∏ j : Fin m, ((d j + 1 : ℕ) : ℝ) := le_trans hlow hup
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden_pos : (0 : ℝ) < 4 * (m : ℝ) * δ ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  nlinarith

end ChebyshevCount

section AuxPoly

/-- Represent powers `α^k` of a real algebraic integer `α` (root of monic `g ∈ ℤ[X]` of degree `r ≥ 1`)
as `ℤ`-linear combinations of `1, α, ..., α^{r-1}` with coefficients bounded by `C_α^k`. -/
lemma alg_int_pow_repr (α : ℝ) (g : Polynomial ℤ) (hg_monic : g.Monic) (hr : 1 ≤ g.natDegree)
    (hroot : Polynomial.aeval α g = 0) :
    ∀ k : ℕ, ∃ c : Fin g.natDegree → ℤ,
      α ^ k = ∑ t : Fin g.natDegree, (c t : ℝ) * α ^ (t : ℕ) ∧
      ∀ t : Fin g.natDegree, (c t).natAbs ≤ (1 + ∑ s ∈ Finset.range g.natDegree, (g.coeff s).natAbs) ^ k := by
  set r := g.natDegree
  set Cα : ℕ := 1 + ∑ s ∈ Finset.range r, (g.coeff s).natAbs
  have hCα_pos : 1 ≤ Cα := Nat.le_add_right 1 _
  have hαr : α ^ r = -∑ s : Fin r, (g.coeff s : ℝ) * α ^ (s : ℕ) := by
    have hev : Polynomial.aeval α g =
        ∑ s ∈ Finset.range (r + 1), (g.coeff s : ℝ) * α ^ s := by
      rw [Polynomial.aeval_eq_sum_range]
      apply Finset.sum_congr rfl; intro s _
      simp [Algebra.smul_def]
    rw [Finset.sum_range_succ, hg_monic.coeff_natDegree, Int.cast_one, one_mul] at hev
    rw [hroot] at hev
    have hfin : ∑ s ∈ Finset.range r, (g.coeff s : ℝ) * α ^ s =
        ∑ s : Fin r, (g.coeff s : ℝ) * α ^ (s : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range]
    linarith
  intro k
  induction k with
  | zero =>
    refine ⟨fun t => if (t : ℕ) = 0 then 1 else 0, ?_, ?_⟩
    · let t0 : Fin r := ⟨0, hr⟩
      rw [Finset.sum_eq_single t0]
      · simp [t0]
      · intro t _ hne
        have : (t : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ t0)).elim
    · intro t; dsimp only; split_ifs <;> simp
  | succ k ih =>
    rcases ih with ⟨c, hc_eq, hc_bd⟩
    let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    let c' : Fin r → ℤ := fun t =>
      (if h : 0 < (t : ℕ) then c ⟨(t : ℕ) - 1, by omega⟩ else 0) - c last * g.coeff (t : ℕ)
    refine ⟨c', ?_, ?_⟩
    · calc α ^ (k + 1) = α ^ k * α := pow_succ α k
        _ = (∑ t : Fin r, (c t : ℝ) * α ^ (t : ℕ)) * α := by rw [hc_eq]
        _ = ∑ t : Fin r, (c t : ℝ) * α ^ ((t : ℕ) + 1) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro t _; rw [pow_succ]; ring
        _ = (∑ t ∈ Finset.univ.erase last, (c t : ℝ) * α ^ ((t : ℕ) + 1)) +
              (c last : ℝ) * α ^ r := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last), add_comm]
            congr 2; have : (last : ℕ) + 1 = r := by simp [last]; omega
            rw [this]
        _ = (∑ t ∈ Finset.univ.erase last, (c t : ℝ) * α ^ ((t : ℕ) + 1)) -
              ∑ t : Fin r, ((c last * g.coeff (t : ℕ) : ℤ) : ℝ) * α ^ (t : ℕ) := by
            rw [hαr, mul_neg, Finset.mul_sum, sub_eq_add_neg]
            congr 2; apply Finset.sum_congr rfl; intro t _; push_cast; ring
        _ = ∑ t : Fin r, (c' t : ℝ) * α ^ (t : ℕ) := by
            have hshift : ∑ t ∈ Finset.univ.erase last, (c t : ℝ) * α ^ ((t : ℕ) + 1) =
                ∑ t : Fin r, (if h : 0 < (t : ℕ) then (c ⟨(t : ℕ) - 1, by omega⟩ : ℝ) else 0) * α ^ (t : ℕ) := by
              let S1 := Finset.univ.erase last
              let S2 := Finset.univ.filter (fun t : Fin r => 0 < (t : ℕ))
              rw [show ∑ t : Fin r, (if h : 0 < (t : ℕ) then (c ⟨(t : ℕ) - 1, by omega⟩ : ℝ) else 0) * α ^ (t : ℕ) =
                    ∑ t ∈ S2, (c ⟨(t : ℕ) - 1, by omega⟩ : ℝ) * α ^ (t : ℕ) from by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl; intro t _
                split_ifs with h <;> simp [h]]
              refine Finset.sum_nbij'
                (fun t => if h : (t : ℕ) + 1 < r then ⟨(t : ℕ) + 1, h⟩ else ⟨0, hr⟩)
                (fun t => if h : 0 < (t : ℕ) then ⟨(t : ℕ) - 1, by omega⟩ else last)
                ?_ ?_ ?_ ?_ ?_
              · intro t ht
                have hne : (t : ℕ) ≠ r - 1 := by
                  have := (Finset.mem_erase.mp ht).1
                  intro h; exact this (Fin.ext h)
                have hlt : (t : ℕ) + 1 < r := by omega
                simp only [hlt, ↓reduceDIte, S2, Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              · intro t ht
                have hpos : 0 < (t : ℕ) := (Finset.mem_filter.mp ht).2
                simp only [hpos, ↓reduceDIte, S1, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, last]
                omega
              · intro t ht
                have hne : (t : ℕ) ≠ r - 1 := by
                  have := (Finset.mem_erase.mp ht).1
                  intro h; exact this (Fin.ext h)
                have hlt : (t : ℕ) + 1 < r := by omega
                simp only [hlt, ↓reduceDIte]
                have hpos : 0 < (t : ℕ) + 1 := Nat.succ_pos _
                simp only [hpos, ↓reduceDIte]
                ext; simp
              · intro t ht
                have hpos : 0 < (t : ℕ) := (Finset.mem_filter.mp ht).2
                simp only [hpos, ↓reduceDIte]
                have hlt : (t : ℕ) - 1 + 1 < r := by omega
                simp only [hlt, ↓reduceDIte]
                ext; simp; omega
              · intro t ht
                have hne : (t : ℕ) ≠ r - 1 := by
                  have := (Finset.mem_erase.mp ht).1
                  intro h; exact this (Fin.ext h)
                have hlt : (t : ℕ) + 1 < r := by omega
                simp only [hlt, ↓reduceDIte]
                have hfin : (⟨(t : ℕ) + 1 - 1, by omega⟩ : Fin r) = t := by ext; simp
                rw [hfin]
            rw [hshift, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro t _
            simp only [c']
            split_ifs with h <;> push_cast <;> ring
    · intro t
      have hterm1 : (if h : 0 < (t : ℕ) then c ⟨(t : ℕ) - 1, by omega⟩ else 0).natAbs ≤ Cα ^ k := by
        split_ifs with h
        · exact hc_bd _
        · simp
      have hcoeff : (g.coeff (t : ℕ)).natAbs ≤ ∑ s ∈ Finset.range r, (g.coeff s).natAbs :=
        Finset.single_le_sum (f := fun s => (g.coeff s).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr t.2)
      have hterm2 : (c last * g.coeff (t : ℕ)).natAbs ≤
          (∑ s ∈ Finset.range r, (g.coeff s).natAbs) * Cα ^ k := by
        rw [Int.natAbs_mul, mul_comm]
        exact Nat.mul_le_mul hcoeff (hc_bd last)
      calc (c' t).natAbs
          ≤ (if h : 0 < (t : ℕ) then c ⟨(t : ℕ) - 1, by omega⟩ else 0).natAbs +
              (c last * g.coeff (t : ℕ)).natAbs := Int.natAbs_sub_le _ _
        _ ≤ Cα ^ k + (∑ s ∈ Finset.range r, (g.coeff s).natAbs) * Cα ^ k :=
            Nat.add_le_add hterm1 hterm2
        _ = Cα * Cα ^ k := by simp only [Cα]; ring
        _ = Cα ^ (k + 1) := by rw [pow_succ']

/-- **Auxiliary Polynomial Construction for 1D Roth's Theorem**:
Given a real algebraic integer `α` (root of monic `g ∈ ℤ[X]` of degree `r ≥ 1`), `m ≥ 1`,
degrees `d : Fin m → ℕ` (`∀ j, 1 ≤ d j`), and `δ > 0` with `r ≤ 2 * m * δ^2`, there exists
a nonzero `P : MvPolynomial (Fin m) ℤ` with:
- `∀ j, P.degreeOf j ≤ d j`,
- `supNormZ P ≤ (4 * Cα) ^ (∑ j, d j)`,
- `∀ k : Fin m →₀ ℕ, ∑ j, (k j : ℝ) / (d j : ℝ) ≤ m * (1/2 - δ) → (hasseDeriv k P).eval (fun _ => α) = 0`. -/
theorem exists_aux_poly (α : ℝ) (g : Polynomial ℤ) (hg_monic : g.Monic) (hr : 1 ≤ g.natDegree)
    (hroot : Polynomial.aeval α g = 0)
    {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    (δ : ℝ) (hδ : 0 < δ) (hmδ : (g.natDegree : ℝ) ≤ 2 * (m : ℝ) * δ ^ 2) :
    ∃ P : MvPolynomial (Fin m) ℤ,
      P ≠ 0 ∧
      (∀ j : Fin m, P.degreeOf j ≤ d j) ∧
      supNormZ P ≤ (4 * (1 + ∑ s ∈ Finset.range g.natDegree, (g.coeff s).natAbs)) ^ (∑ j : Fin m, d j) ∧
      (∀ k : Fin m →₀ ℕ,
        ∑ j : Fin m, (k j : ℝ) / (d j : ℝ) ≤ (m : ℝ) * (1 / 2 - δ) →
        MvPolynomial.eval (fun _ : Fin m => α) (MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv k P)) = 0) := by
  classical
  set r := g.natDegree
  set Cα : ℕ := 1 + ∑ s ∈ Finset.range r, (g.coeff s).natAbs
  set D : ℕ := ∑ j : Fin m, d j
  have hCα_pos : 1 ≤ Cα := Nat.le_add_right 1 _
  -- Choose power representations `powRepr s t` for every `s : ℕ`.
  choose powRepr hpow_eq hpow_bd using alg_int_pow_repr α g hg_monic hr hroot
  -- Unknowns indexed by `Box := ∀ j : Fin m, Fin (d j + 1)`.
  let Box := (∀ j : Fin m, Fin (d j + 1))
  let Low : Finset Box := Finset.univ.filter fun k =>
    ∑ j : Fin m, ((k j : ℕ) : ℝ) / (d j : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)
  let N : ℕ := Fintype.card Box
  let M : ℕ := Low.card * r
  have hN_eq : N = ∏ j : Fin m, (d j + 1) := by
    simp [N, Box, Fintype.card_pi, Fintype.card_fin]
  have hN_pos : 1 ≤ N := by
    rw [hN_eq]
    exact Finset.one_le_prod' fun j _ => Nat.succ_pos _
  have hN_le : N ≤ 2 ^ D := by
    rw [hN_eq]
    calc ∏ j : Fin m, (d j + 1) ≤ ∏ j : Fin m, 2 ^ (d j) := by
          apply Finset.prod_le_prod'; intro j _
          exact Nat.lt_two_pow_self
      _ = 2 ^ D := by rw [Finset.prod_pow_eq_pow_sum]
  -- Count bound: `2 * M ≤ N`.
  have h2M_le_N : 2 * M ≤ N := by
    have hcnt := count_low_index_le hm d hd δ hδ
    have hden_pos : (0 : ℝ) < 4 * (m : ℝ) * δ ^ 2 := by
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      positivity
    have hmul : (Low.card : ℝ) * (4 * (m : ℝ) * δ ^ 2) ≤ (∏ j : Fin m, ((d j + 1 : ℕ) : ℝ)) :=
      (le_div_iff₀ hden_pos).mp hcnt
    have hNR : (N : ℝ) = ∏ j : Fin m, ((d j + 1 : ℕ) : ℝ) := by
      rw [hN_eq]; push_cast; rfl
    have hMR : (2 * M : ℝ) ≤ (N : ℝ) := by
      have hMcast : (2 * M : ℝ) = (Low.card : ℝ) * (2 * (r : ℝ)) := by
        simp [M]; ring
      rw [hMcast, hNR]
      calc (Low.card : ℝ) * (2 * (r : ℝ))
          ≤ (Low.card : ℝ) * (4 * (m : ℝ) * δ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            linarith
        _ ≤ ∏ j : Fin m, ((d j + 1 : ℕ) : ℝ) := hmul
    exact_mod_cast hMR
  -- Index unknowns by `eN : Box ≃ Fin N` and equations by `eM : (Low × Fin r) ≃ Fin M`.
  let eN : Box ≃ Fin N := Fintype.equivFin Box
  let eM : (↥Low × Fin r) ≃ Fin M :=
    (Fintype.equivFin (↥Low × Fin r)).trans (finCongr (by simp [M]))
  let A : Fin M → Fin N → ℤ := fun eqIdx varIdx =>
    if ∀ j : Fin m, ((eM.symm eqIdx).1.1 j : ℕ) ≤ (eN.symm varIdx j : ℕ) then
      ((∏ j : Fin m, (eN.symm varIdx j : ℕ).choose ((eM.symm eqIdx).1.1 j : ℕ) : ℕ) : ℤ) *
        powRepr (∑ j : Fin m, ((eN.symm varIdx j : ℕ) - ((eM.symm eqIdx).1.1 j : ℕ))) (eM.symm eqIdx).2
    else 0
  let B : ℕ := (2 * Cα) ^ D
  have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hA_bd : ∀ eqIdx varIdx, (A eqIdx varIdx).natAbs ≤ B := by
    intro eqIdx varIdx
    simp only [A]
    split_ifs with hle
    · rw [Int.natAbs_mul, Int.natAbs_ofNat]
      have h1 : ∏ j : Fin m, (eN.symm varIdx j : ℕ).choose ((eM.symm eqIdx).1.1 j : ℕ) ≤ 2 ^ D := by
        calc ∏ j : Fin m, (eN.symm varIdx j : ℕ).choose ((eM.symm eqIdx).1.1 j : ℕ)
            ≤ ∏ j : Fin m, 2 ^ (eN.symm varIdx j : ℕ) :=
              Finset.prod_le_prod' fun j _ => choose_le_two_pow_le _ _
          _ ≤ ∏ j : Fin m, 2 ^ (d j) :=
              Finset.prod_le_prod' fun j _ =>
                Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ (eN.symm varIdx j).2)
          _ = 2 ^ D := by rw [Finset.prod_pow_eq_pow_sum]
      have hsum_le : ∑ j : Fin m, ((eN.symm varIdx j : ℕ) - ((eM.symm eqIdx).1.1 j : ℕ)) ≤ D := by
        apply Finset.sum_le_sum; intro j _
        exact le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ (eN.symm varIdx j).2)
      have h2 : (powRepr (∑ j : Fin m, ((eN.symm varIdx j : ℕ) - ((eM.symm eqIdx).1.1 j : ℕ)))
          (eM.symm eqIdx).2).natAbs ≤ Cα ^ D :=
        le_trans (hpow_bd _ _) (Nat.pow_le_pow_right hCα_pos hsum_le)
      calc (∏ j : Fin m, (eN.symm varIdx j : ℕ).choose ((eM.symm eqIdx).1.1 j : ℕ)) *
            (powRepr _ _).natAbs
          ≤ 2 ^ D * Cα ^ D := Nat.mul_le_mul h1 h2
        _ = (2 * Cα) ^ D := (Nat.mul_pow 2 Cα D).symm
    · simp
  let H : ℕ := N * B
  have hH_pos : 1 ≤ H := Nat.mul_pos hN_pos hB_pos
  have hH_le : H ≤ (4 * Cα) ^ D := by
    calc H = N * B := rfl
      _ ≤ 2 ^ D * (2 * Cα) ^ D := Nat.mul_le_mul_right B hN_le
      _ = (2 * (2 * Cα)) ^ D := (Nat.mul_pow 2 (2 * Cα) D).symm
      _ = (4 * Cα) ^ D := by ring_nf
  have hcard_lt : (N * B * H + 1) ^ M < (H + 1) ^ N := by
    by_cases hM0 : M = 0
    · rw [hM0, pow_zero]
      have h2 : 2 ≤ H + 1 := by omega
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ (H + 1) ^ 1 := Nat.pow_le_pow_left h2 1
        _ ≤ (H + 1) ^ N := Nat.pow_le_pow_right (by omega) hN_pos
    · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
      have hsq : N * B * H + 1 < (H + 1) ^ 2 := by
        change H * H + 1 < (H + 1) ^ 2
        nlinarith
      calc (N * B * H + 1) ^ M
          < ((H + 1) ^ 2) ^ M := Nat.pow_lt_pow_left hsq hM0
        _ = (H + 1) ^ (2 * M) := by rw [← pow_mul]
        _ ≤ (H + 1) ^ N := Nat.pow_le_pow_right (by omega) h2M_le_N
  obtain ⟨x, hx_ne, hx_bd, hx_zero⟩ := siegel_lemma_nat A B H hA_bd hcard_lt
  -- Build `P : MvPolynomial (Fin m) ℤ` from `x`.
  let toExp : Box → (Fin m →₀ ℕ) := fun k => Finsupp.equivFunOnFinite.symm (fun j => (k j : ℕ))
  have htoExp_inj : Function.Injective toExp := by
    intro k₁ k₂ h
    ext j
    have := congr_arg (fun f : Fin m →₀ ℕ => f j) h
    simpa [toExp] using this
  let P : MvPolynomial (Fin m) ℤ :=
    ∑ k : Box, MvPolynomial.monomial (toExp k) (x (eN k))
  have hP_coeff_box : ∀ k : Box, P.coeff (toExp k) = x (eN k) := by
    intro k
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single k]
    · simp [MvPolynomial.coeff_monomial]
    · intro k' _ hne
      simp [MvPolynomial.coeff_monomial, htoExp_inj.ne hne]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hP_coeff_other : ∀ e : Fin m →₀ ℕ, (¬ ∃ k : Box, toExp k = e) → P.coeff e = 0 := by
    intro e hnot
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero; intro k _
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hnot ⟨k, h⟩)]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · -- `P ≠ 0`
    intro hP0; apply hx_ne; ext varIdx
    have h1 := hP_coeff_box (eN.symm varIdx)
    rw [hP0, MvPolynomial.coeff_zero, Equiv.apply_symm_apply] at h1
    exact h1.symm
  · -- `∀ j, P.degreeOf j ≤ d j`
    intro j
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le; intro e he
    by_cases hex : ∃ k : Box, toExp k = e
    · rcases hex with ⟨k, rfl⟩
      simpa [toExp] using Nat.le_of_lt_succ (k j).2
    · exact absurd (hP_coeff_other e hex) (MvPolynomial.mem_support_iff.mp he)
  · -- `supNormZ P ≤ (4 * Cα)^D`
    rw [supNormZ_le_iff]; intro e
    by_cases hex : ∃ k : Box, toExp k = e
    · rcases hex with ⟨k, rfl⟩
      rw [hP_coeff_box k]
      exact le_trans (hx_bd (eN k)) hH_le
    · rw [hP_coeff_other e hex]; simp
  · -- Vanishing of `hasseDeriv e P` at `(α, ..., α)` for low-index `e`.
    intro e he_idx
    by_cases he_box : ∀ j : Fin m, e j ≤ d j
    · let i : Box := fun j => ⟨e j, Nat.lt_succ_of_le (he_box j)⟩
      have hi_mem : i ∈ Low := by
        simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and, i]
        exact he_idx
      have he_eq : e = toExp i := by ext j; simp [toExp, i]
      -- Compute `hasseDeriv e P` explicitly on each monomial of `P`.
      have hderiv : hasseDeriv e P =
          ∑ k : Box,
            if ∀ j : Fin m, (i j : ℕ) ≤ (k j : ℕ) then
              MvPolynomial.monomial (toExp k - e)
                (((∏ j : Fin m, (k j : ℕ).choose (i j : ℕ) : ℕ) : ℤ) * x (eN k))
            else 0 := by
        simp only [P, hasseDeriv_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [hasseDeriv_monomial]
        have hiff : e ≤ toExp k ↔ ∀ j : Fin m, (i j : ℕ) ≤ (k j : ℕ) := by
          rw [he_eq]; simp [Finsupp.le_def, toExp, i]
        by_cases hle : ∀ j : Fin m, (i j : ℕ) ≤ (k j : ℕ)
        · rw [if_pos (hiff.mpr hle), if_pos hle]
          congr 2
          have hprod : ∏ j ∈ e.support, (toExp k j).choose (e j) =
              ∏ j : Fin m, (k j : ℕ).choose (i j : ℕ) := by
            refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
            have h0 : e j = 0 := Finsupp.not_mem_support_iff.mp hj
            simp [i, h0]
          rw [hprod]
        · rw [if_neg (fun h => hle (hiff.mp h)), if_neg hle]
      rw [hderiv, map_sum, map_sum]
      have heval_term : ∀ k : Box,
          MvPolynomial.eval (fun _ : Fin m => α)
            (MvPolynomial.map (Int.castRingHom ℝ)
              (if ∀ j : Fin m, (i j : ℕ) ≤ (k j : ℕ) then
                MvPolynomial.monomial (toExp k - e)
                  (((∏ j : Fin m, (k j : ℕ).choose (i j : ℕ) : ℕ) : ℤ) * x (eN k))
              else 0)) =
          ∑ t : Fin r,
            ((A (eM (⟨i, hi_mem⟩, t)) (eN k) * x (eN k) : ℤ) : ℝ) * α ^ (t : ℕ) := by
        intro k
        by_cases hle : ∀ j : Fin m, (i j : ℕ) ≤ (k j : ℕ)
        · rw [if_pos hle, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
          have hpow_prod : (toExp k - e).prod (fun _ n => α ^ n) =
              α ^ (∑ j : Fin m, ((k j : ℕ) - (i j : ℕ))) := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Finset.prod_pow_eq_pow_sum]
            exact congr_arg (α ^ ·) (Finset.sum_congr rfl fun j _ => by simp [toExp, i])
          rw [hpow_prod, hpow_eq (∑ j : Fin m, ((k j : ℕ) - (i j : ℕ)))]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t _
          have hA_val : A (eM (⟨i, hi_mem⟩, t)) (eN k) =
              ((∏ j : Fin m, (k j : ℕ).choose (i j : ℕ) : ℕ) : ℤ) *
                powRepr (∑ j : Fin m, ((k j : ℕ) - (i j : ℕ))) t := by
            simp only [A, Equiv.symm_apply_apply, if_pos hle]
          rw [hA_val, Int.coe_castRingHom]
          push_cast; ring
        · rw [if_neg hle, map_zero, map_zero]
          symm; apply Finset.sum_eq_zero; intro t _
          have hA_val : A (eM (⟨i, hi_mem⟩, t)) (eN k) = 0 := by
            simp only [A, Equiv.symm_apply_apply, if_neg hle]
          rw [hA_val, zero_mul, Int.cast_zero, zero_mul]
      simp_rw [heval_term]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro t _
      have hfactor : ∑ k : Box, ((A (eM (⟨i, hi_mem⟩, t)) (eN k) * x (eN k) : ℤ) : ℝ) * α ^ (t : ℕ) =
          (((∑ j : Fin N, A (eM (⟨i, hi_mem⟩, t)) j * x j : ℤ) : ℝ)) * α ^ (t : ℕ) := by
        rw [← Finset.sum_mul]
        congr 1
        rw [← Equiv.sum_comp eN]
        push_cast; rfl
      rw [hfactor, hx_zero (eM (⟨i, hi_mem⟩, t)), Int.cast_zero, zero_mul]
    · -- Some `e j > d j`: `hasseDeriv e P = 0` identically!
      push_neg at he_box
      rcases he_box with ⟨j₀, hj₀⟩
      have h0 : hasseDeriv e P = 0 := by
        ext a
        rw [coeff_hasseDeriv, MvPolynomial.coeff_zero]
        have hnot : ¬ ∃ k : Box, toExp k = a + e := by
          rintro ⟨k, hk⟩
          have h1 := congr_arg (fun f : Fin m →₀ ℕ => f j₀) hk
          simp only [toExp, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_toFun] at h1
          have h2 : (k j₀ : ℕ) ≤ d j₀ := Nat.le_of_lt_succ (k j₀).2
          omega
        rw [hP_coeff_other (a + e) hnot, mul_zero]
      rw [h0, map_zero, map_zero]

end AuxPoly

end FX96Mod1

-- ==================== FX96_Mod2_RothTheorem.lean ====================

/-!
# FX96 Module 2: 1D Roth's Lemma and Roth's Theorem over `ℝ`

1. `HasIndexAtLeast`: clean predicate-based multivariable index at rational points.
2. `roth_lemma_base`: sharp 1-variable bound `H(p/q)^t ≤ supNormZ P` via Gauss's lemma.
3. `roth_lemma_1d`: full `m`-variable 1D Roth's Lemma via generalized Wronskian + `ufd_split_factor`
   + exact disjoint-variable `supNormZ_mul_disjoint` + recursive `rothOmega`.
4. `mv_taylor_expand`: multivariate Taylor expansion around `(α, ..., α)`.
5. `roth_theorem_real`: Roth's Theorem (1955) for any real irrational algebraic number `α ∈ ℝ`.
-/

namespace FX96Mod2

open scoped BigOperators Matrix
open Finset SchmidtMod2b FX96Mod1

lemma degreeOf_map_le {σ R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial σ R) (v : σ) :
    (MvPolynomial.map f P).degreeOf v ≤ P.degreeOf v := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le; intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
  have hne : P.coeff m ≠ 0 := fun h0 => hm (by rw [h0, map_zero])
  exact Finset.le_sup (f := fun k : σ →₀ ℕ => k v) (MvPolynomial.mem_support_iff.mpr hne)

lemma mv_X_pow_eq_monomial {σ R : Type*} [CommRing R] (v : σ) (k : ℕ) :
    (MvPolynomial.X v : MvPolynomial σ R) ^ k = MvPolynomial.monomial (Finsupp.single v k) 1 := by
  induction k with
  | zero => simp [MvPolynomial.monomial_zero']
  | succ k ih =>
    rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, ← Finsupp.single_add]

lemma degreeOf_sum_le {σ R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → MvPolynomial σ R) (v : σ) :
    (∑ i ∈ s, f i).degreeOf v ≤ s.sup (fun i => (f i).degreeOf v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (MvPolynomial.degreeOf_add_le v _ _) (max_le_max le_rfl ih)

section DisjointHasse

variable {σ τ R : Type*} [CommRing R]

/-- `hasseDeriv` commutes with `MvPolynomial.rename` along an injective map when supported in its range. -/
lemma hasseDeriv_rename_mapDomain {f : σ → τ} (hf : Function.Injective f)
    (k : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv (k.mapDomain f) (MvPolynomial.rename f P) = MvPolynomial.rename f (hasseDeriv k P) := by
  classical
  ext a
  rw [coeff_hasseDeriv]
  by_cases ha : ∃ a' : σ →₀ ℕ, a'.mapDomain f = a
  · rcases ha with ⟨a', rfl⟩
    rw [MvPolynomial.coeff_rename_mapDomain _ hf, ← Finsupp.mapDomain_add,
      MvPolynomial.coeff_rename_mapDomain _ hf, coeff_hasseDeriv]
    congr 1
    congr 1
    have hsupp : (k.mapDomain f).support = k.support.image f := by
      ext y
      simp only [Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · intro hy
        by_contra hnot
        apply hy
        exact Finsupp.mapDomain_notin_range k y (fun ⟨x, hx⟩ => by
          subst hx
          by_cases hkx : k x = 0
          · simp [Finsupp.mapDomain_apply hf, hkx] at hy
          · exact hnot ⟨x, hkx, rfl⟩)
      · rintro ⟨x, hx, rfl⟩
        rwa [Finsupp.mapDomain_apply hf]
    rw [hsupp, Finset.prod_image (fun x _ y _ h => hf h)]
    apply Finset.prod_congr rfl; intro x _
    rw [Finsupp.mapDomain_apply hf, Finsupp.mapDomain_apply hf]
  · rw [MvPolynomial.coeff_rename_eq_zero f (hasseDeriv k P) a (fun a' h => (ha ⟨a', h⟩).elim)]
    have hnot : ¬ ∃ b' : σ →₀ ℕ, b'.mapDomain f = a + k.mapDomain f := by
      rintro ⟨b', hb'⟩
      apply ha
      have hle : k ≤ b' := by
        intro x
        have hx := congr_arg (fun g : τ →₀ ℕ => g (f x)) hb'
        simp only [Finsupp.add_apply, Finsupp.mapDomain_apply hf] at hx
        omega
      refine ⟨b' - k, ?_⟩
      ext y
      by_cases hy : ∃ x, f x = y
      · rcases hy with ⟨x, rfl⟩
        have hx := congr_arg (fun g : τ →₀ ℕ => g (f x)) hb'
        simp only [Finsupp.add_apply, Finsupp.mapDomain_apply hf, Finsupp.tsub_apply] at hx ⊢
        omega
      · rw [Finsupp.mapDomain_notin_range _ _ hy]
        have hy' := congr_arg (fun g : τ →₀ ℕ => g y) hb'
        simp only [Finsupp.add_apply] at hy'
        rw [Finsupp.mapDomain_notin_range _ _ hy, Finsupp.mapDomain_notin_range _ _ hy] at hy'
        omega
    rw [MvPolynomial.coeff_rename_eq_zero f P (a + k.mapDomain f) (fun b' h => (hnot ⟨b', h⟩).elim), mul_zero]

/-- If `k` has a nonzero entry outside the range of `f`, `hasseDeriv k (rename f P) = 0`. -/
lemma hasseDeriv_rename_eq_zero_of_outside {f : σ → τ} (k : τ →₀ ℕ) (P : MvPolynomial σ R)
    (y : τ) (hy_not : ∀ x, f x ≠ y) (hky : k y ≠ 0) :
    hasseDeriv k (MvPolynomial.rename f P) = 0 := by
  ext a
  rw [coeff_hasseDeriv, MvPolynomial.coeff_zero]
  have hnot : ∀ b' : σ →₀ ℕ, b'.mapDomain f ≠ a + k := by
    intro b' hb'
    have hy := congr_arg (fun g : τ →₀ ℕ => g y) hb'
    simp only [Finsupp.add_apply] at hy
    rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨x, hx⟩; exact hy_not x hx)] at hy
    omega
  rw [MvPolynomial.coeff_rename_eq_zero f P (a + k) (fun b' hb' => (hnot b' hb').elim), mul_zero]

/-- Hasse derivative of a product in disjoint variables `σ ⊕ τ`! -/
lemma hasseDeriv_mul_disjoint [DecidableEq σ] [DecidableEq τ]
    (kL : σ →₀ ℕ) (kR : τ →₀ ℕ) (U : MvPolynomial σ R) (V : MvPolynomial τ R) :
    hasseDeriv (kL.mapDomain Sum.inl + kR.mapDomain Sum.inr)
      (MvPolynomial.rename Sum.inl U * MvPolynomial.rename Sum.inr V) =
    MvPolynomial.rename Sum.inl (hasseDeriv kL U) * MvPolynomial.rename Sum.inr (hasseDeriv kR V) := by
  classical
  rw [hasseDeriv_mul]
  rw [Finset.sum_eq_single (kL.mapDomain Sum.inl, kR.mapDomain Sum.inr)]
  · rw [hasseDeriv_rename_mapDomain Sum.inl_injective, hasseDeriv_rename_mapDomain Sum.inr_injective]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = kL.mapDomain Sum.inl + kR.mapDomain Sum.inr :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases haR : ∃ y : τ, a (Sum.inr y) ≠ 0
    · rcases haR with ⟨y, hy⟩
      rw [hasseDeriv_rename_eq_zero_of_outside a U (Sum.inr y) (fun _ h => by cases h) hy, zero_mul]
    · by_cases hbL : ∃ x : σ, b (Sum.inl x) ≠ 0
      · rcases hbL with ⟨x, hx⟩
        rw [hasseDeriv_rename_eq_zero_of_outside b V (Sum.inl x) (fun _ h => by cases h) hx, mul_zero]
      · exfalso; apply hne
        push_neg at haR hbL
        have ha_eq : a = kL.mapDomain Sum.inl := by
          ext z; cases z with
          | inl x =>
            have hx := congr_arg (fun g : σ ⊕ τ →₀ ℕ => g (Sum.inl x)) hsum
            dsimp only at hx
            rw [Finsupp.add_apply, Finsupp.add_apply, hbL x, add_zero,
              Finsupp.mapDomain_apply Sum.inl_injective,
              Finsupp.mapDomain_notin_range kR (Sum.inl x) (by rintro ⟨y, h⟩; cases h), add_zero] at hx
            rw [hx, Finsupp.mapDomain_apply Sum.inl_injective]
          | inr y =>
            rw [haR y, Finsupp.mapDomain_notin_range _ _ (by rintro ⟨x, h⟩; cases h)]
        have hb_eq : b = kR.mapDomain Sum.inr := by
          ext z; cases z with
          | inl x =>
            rw [hbL x, Finsupp.mapDomain_notin_range _ _ (by rintro ⟨y, h⟩; cases h)]
          | inr y =>
            have hy := congr_arg (fun g : σ ⊕ τ →₀ ℕ => g (Sum.inr y)) hsum
            dsimp only at hy
            rw [Finsupp.add_apply, Finsupp.add_apply, haR y, zero_add,
              Finsupp.mapDomain_apply Sum.inr_injective,
              Finsupp.mapDomain_notin_range kL (Sum.inr y) (by rintro ⟨x, h⟩; cases h), zero_add] at hy
            rw [hy, Finsupp.mapDomain_apply Sum.inr_injective]
        exact Prod.ext ha_eq hb_eq
  · intro hnot
    exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

/-- Splitting equivalence `Fin m ⊕ Fin 1 ≃ Fin (m + 1)` putting `Fin m` on `castSucc` and `Fin 1` on `last`. -/
def splitEquiv (m : ℕ) : Fin m ⊕ Fin 1 ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ => Fin.last m)
  invFun := Fin.lastCases (Sum.inr 0) (fun i => Sum.inl i)
  left_inv x := by
    cases x with
    | inl i => simp
    | inr j => fin_cases j; simp
  right_inv i := by
    refine Fin.lastCases ?_ ?_ i <;> simp

noncomputable def renameL {m : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.rename Fin.castSucc

noncomputable def renameR {m : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.rename (fun _ : Fin 1 => Fin.last m)

lemma renameL_eq {m : ℕ} {R : Type*} [CommRing R] (U : MvPolynomial (Fin m) R) :
    renameL U = MvPolynomial.rename (splitEquiv m) (MvPolynomial.rename Sum.inl U) := by
  rw [MvPolynomial.rename_rename]; rfl

lemma renameR_eq {m : ℕ} {R : Type*} [CommRing R] (V : MvPolynomial (Fin 1) R) :
    renameR V = MvPolynomial.rename (splitEquiv m) (MvPolynomial.rename Sum.inr V) := by
  rw [MvPolynomial.rename_rename]; rfl

lemma supNormZ_mul_split {m : ℕ} (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ) :
    supNormZ (renameL U * renameR V) = supNormZ U * supNormZ V := by
  rw [renameL_eq, renameR_eq, ← map_mul, supNormZ_rename_le (splitEquiv m).injective,
    supNormZ_mul_disjoint]

lemma hasseDeriv_mul_split {m : ℕ} {R : Type*} [CommRing R]
    (kL : Fin m →₀ ℕ) (kR : Fin 1 →₀ ℕ) (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R) :
    hasseDeriv (kL.mapDomain Fin.castSucc + kR.mapDomain (fun _ : Fin 1 => Fin.last m))
      (renameL U * renameR V) =
    renameL (hasseDeriv kL U) * renameR (hasseDeriv kR V) := by
  rw [renameL_eq, renameR_eq, ← map_mul]
  have hmap : kL.mapDomain Fin.castSucc + kR.mapDomain (fun _ : Fin 1 => Fin.last m) =
      (kL.mapDomain Sum.inl + kR.mapDomain Sum.inr).mapDomain (splitEquiv m) := by
    rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  rw [hmap, hasseDeriv_rename_mapDomain (splitEquiv m).injective, hasseDeriv_mul_disjoint,
    map_mul, ← renameL_eq, ← renameR_eq]

lemma degreeOf_mul_split_castSucc {m : ℕ} {U : MvPolynomial (Fin m) ℤ} {V : MvPolynomial (Fin 1) ℤ}
    (hV : V ≠ 0) (j : Fin m) :
    (renameL U * renameR V).degreeOf j.castSucc = U.degreeOf j := by
  classical
  have hcoeff : ∀ (a : Fin m →₀ ℕ) (b : Fin 1 →₀ ℕ),
      (renameL U * renameR V).coeff (a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m)) =
        U.coeff a * V.coeff b := by
    intro a b
    rw [renameL_eq, renameR_eq, ← map_mul]
    have hm : a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m) =
        (a.mapDomain Sum.inl + b.mapDomain Sum.inr).mapDomain (splitEquiv m) := by
      rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
    rw [hm, MvPolynomial.coeff_rename_mapDomain _ (splitEquiv m).injective]
    -- Use `MvPolynomial.coeff_mul` directly on `Sum.inl` / `Sum.inr`.
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (a.mapDomain Sum.inl, b.mapDomain Sum.inr)]
    · rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective,
          MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective]
    · rintro ⟨x, y⟩ hxy hne
      have hsum := Finset.mem_antidiagonal.mp hxy
      by_cases hx : ∃ x' : Fin m →₀ ℕ, x'.mapDomain Sum.inl = x
      · rcases hx with ⟨x', rfl⟩
        by_cases hy : ∃ y' : Fin 1 →₀ ℕ, y'.mapDomain Sum.inr = y
        · rcases hy with ⟨y', rfl⟩
          exfalso; apply hne
          have hx' : x' = a := by
            ext i; have := congr_arg (fun g : Fin m ⊕ Fin 1 →₀ ℕ => g (Sum.inl i)) hsum
            dsimp only at this
            rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
              Finsupp.mapDomain_apply Sum.inl_injective,
              Finsupp.mapDomain_notin_range y' (Sum.inl i) (by rintro ⟨u, h⟩; cases h),
              Finsupp.mapDomain_notin_range b (Sum.inl i) (by rintro ⟨u, h⟩; cases h),
              add_zero, add_zero] at this
            exact this
          have hy' : y' = b := by
            apply Finsupp.ext; intro i; have := congr_arg (fun g : Fin m ⊕ Fin 1 →₀ ℕ => g (Sum.inr i)) hsum
            dsimp only at this
            rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective,
              Finsupp.mapDomain_apply Sum.inr_injective,
              Finsupp.mapDomain_notin_range x' (Sum.inr i) (by rintro ⟨u, h⟩; cases h),
              Finsupp.mapDomain_notin_range a (Sum.inr i) (by rintro ⟨u, h⟩; cases h),
              zero_add, zero_add] at this
            exact this
          rw [hx', hy']
        · rw [MvPolynomial.coeff_rename_eq_zero Sum.inr V y (fun y' h => (hy ⟨y', h⟩).elim), mul_zero]
      · rw [MvPolynomial.coeff_rename_eq_zero Sum.inl U x (fun x' h => (hx ⟨x', h⟩).elim), zero_mul]
    · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  apply le_antisymm
  · rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
    let a : Fin m →₀ ℕ := e.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
    let b : Fin 1 →₀ ℕ := Finsupp.single 0 (e (Fin.last m))
    have he_eq : e = a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m) := by
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp only [a, b, Finsupp.add_apply]
        rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨x, hx⟩ => (Fin.castSucc_lt_last x).ne hx), zero_add]
        have hinj : Function.Injective (fun _ : Fin 1 => Fin.last m) := fun u v _ => Subsingleton.elim u v
        rw [Finsupp.mapDomain_single, Finsupp.single_eq_same]
      · intro k
        simp only [a, b, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective m),
          Finsupp.comapDomain_apply]
        rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨x, hx⟩ => (Fin.castSucc_lt_last k).ne hx.symm),
          add_zero]
    rw [he_eq, MvPolynomial.mem_support_iff, hcoeff a b] at he
    have ha_mem : a ∈ U.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul he)
    have hj_eq : e j.castSucc = a j := by simp [a, Finsupp.comapDomain_apply]
    rw [hj_eq, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun k : Fin m →₀ ℕ => k j) ha_mem
  · obtain ⟨b, hb⟩ : ∃ b, V.coeff b ≠ 0 := by
      by_contra h; push_neg at h; apply hV; ext b; exact h b
    rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro a ha
    have hmem : a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m) ∈ (renameL U * renameR V).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff a b]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha) hb
    have hj : (a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m)) j.castSucc = a j := by
      simp only [Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective m)]
      rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨x, hx⟩ => (Fin.castSucc_lt_last j).ne hx.symm), add_zero]
    rw [← hj, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun e : Fin (m + 1) →₀ ℕ => e j.castSucc) hmem

lemma degreeOf_mul_split_last {m : ℕ} {U : MvPolynomial (Fin m) ℤ} {V : MvPolynomial (Fin 1) ℤ}
    (hU : U ≠ 0) :
    (renameL U * renameR V).degreeOf (Fin.last m) = V.degreeOf 0 := by
  classical
  have hcoeff : ∀ (a : Fin m →₀ ℕ) (b : Fin 1 →₀ ℕ),
      (renameL U * renameR V).coeff (a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m)) =
        U.coeff a * V.coeff b := by
    intro a b
    rw [renameL_eq, renameR_eq, ← map_mul]
    have hm : a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m) =
        (a.mapDomain Sum.inl + b.mapDomain Sum.inr).mapDomain (splitEquiv m) := by
      rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
    rw [hm, MvPolynomial.coeff_rename_mapDomain _ (splitEquiv m).injective, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (a.mapDomain Sum.inl, b.mapDomain Sum.inr)]
    · rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective,
          MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective]
    · rintro ⟨x, y⟩ hxy hne
      have hsum := Finset.mem_antidiagonal.mp hxy
      by_cases hx : ∃ x' : Fin m →₀ ℕ, x'.mapDomain Sum.inl = x
      · rcases hx with ⟨x', rfl⟩
        by_cases hy : ∃ y' : Fin 1 →₀ ℕ, y'.mapDomain Sum.inr = y
        · rcases hy with ⟨y', rfl⟩
          exfalso; apply hne
          have hx' : x' = a := by
            ext i; have := congr_arg (fun g : Fin m ⊕ Fin 1 →₀ ℕ => g (Sum.inl i)) hsum
            dsimp only at this
            rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
              Finsupp.mapDomain_apply Sum.inl_injective,
              Finsupp.mapDomain_notin_range y' (Sum.inl i) (by rintro ⟨u, h⟩; cases h),
              Finsupp.mapDomain_notin_range b (Sum.inl i) (by rintro ⟨u, h⟩; cases h),
              add_zero, add_zero] at this
            exact this
          have hy' : y' = b := by
            apply Finsupp.ext; intro i; have := congr_arg (fun g : Fin m ⊕ Fin 1 →₀ ℕ => g (Sum.inr i)) hsum
            dsimp only at this
            rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective,
              Finsupp.mapDomain_apply Sum.inr_injective,
              Finsupp.mapDomain_notin_range x' (Sum.inr i) (by rintro ⟨u, h⟩; cases h),
              Finsupp.mapDomain_notin_range a (Sum.inr i) (by rintro ⟨u, h⟩; cases h),
              zero_add, zero_add] at this
            exact this
          rw [hx', hy']
        · rw [MvPolynomial.coeff_rename_eq_zero Sum.inr V y (fun y' h => (hy ⟨y', h⟩).elim), mul_zero]
      · rw [MvPolynomial.coeff_rename_eq_zero Sum.inl U x (fun x' h => (hx ⟨x', h⟩).elim), zero_mul]
    · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  apply le_antisymm
  · rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
    let a : Fin m →₀ ℕ := e.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
    let b : Fin 1 →₀ ℕ := Finsupp.single 0 (e (Fin.last m))
    have he_eq : e = a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m) := by
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp only [a, b, Finsupp.add_apply]
        rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨x, hx⟩ => (Fin.castSucc_lt_last x).ne hx), zero_add]
        have hinj : Function.Injective (fun _ : Fin 1 => Fin.last m) := fun u v _ => Subsingleton.elim u v
        rw [Finsupp.mapDomain_single, Finsupp.single_eq_same]
      · intro k
        simp only [a, b, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective m),
          Finsupp.comapDomain_apply]
        rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨x, hx⟩ => (Fin.castSucc_lt_last k).ne hx.symm),
          add_zero]
    rw [he_eq, MvPolynomial.mem_support_iff, hcoeff a b] at he
    have hb_mem : b ∈ V.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul he)
    have hj_eq : e (Fin.last m) = b 0 := by simp [b]
    rw [hj_eq, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun k : Fin 1 →₀ ℕ => k 0) hb_mem
  · obtain ⟨a, ha⟩ : ∃ a, U.coeff a ≠ 0 := by
      by_contra h; push_neg at h; apply hU; ext a; exact h a
    rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro b hb
    have hmem : a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m) ∈ (renameL U * renameR V).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff a b]
      exact mul_ne_zero ha (MvPolynomial.mem_support_iff.mp hb)
    have hj : (a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last m)) (Fin.last m) = b 0 := by
      simp only [Finsupp.add_apply]
      rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨x, hx⟩ => (Fin.castSucc_lt_last x).ne hx), zero_add]
      have hinj : Function.Injective (fun _ : Fin 1 => Fin.last m) := fun x y _ => Subsingleton.elim x y
      exact Finsupp.mapDomain_apply hinj b 0
    rw [← hj, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun e : Fin (m + 1) →₀ ℕ => e (Fin.last m)) hmem

end DisjointHasse

section IndexPredicate

/-- Predicate: `P` has weighted index at least `θ` at `x : Fin m → ℚ` with weights `d : Fin m → ℕ`. -/
def HasIndexAtLeast {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℚ)
    (d : Fin m → ℕ) (θ : ℝ) : Prop :=
  ∀ k : Fin m →₀ ℕ,
    (∑ j : Fin m, (k j : ℝ) / (d j : ℝ)) < θ →
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℚ) (hasseDeriv k P)) = 0

lemma hasIndexAtLeast_mono {m : ℕ} {P : MvPolynomial (Fin m) ℤ} {x : Fin m → ℚ}
    {d : Fin m → ℕ} {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) (hP : HasIndexAtLeast P x d θ₂) :
    HasIndexAtLeast P x d θ₁ :=
  fun k hk => hP k (lt_of_lt_of_le hk h)

lemma hasIndexAtLeast_of_nonpos {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℚ)
    (d : Fin m → ℕ) {θ : ℝ} (hθ : θ ≤ 0) : HasIndexAtLeast P x d θ := by
  intro k hk
  have hnn : (0 : ℝ) ≤ ∑ j : Fin m, (k j : ℝ) / (d j : ℝ) :=
    Finset.sum_nonneg fun j _ => by positivity
  linarith

lemma hasIndexAtLeast_add {m : ℕ} {P Q : MvPolynomial (Fin m) ℤ} {x : Fin m → ℚ}
    {d : Fin m → ℕ} {θ : ℝ} (hP : HasIndexAtLeast P x d θ) (hQ : HasIndexAtLeast Q x d θ) :
    HasIndexAtLeast (P + Q) x d θ := by
  intro k hk
  rw [hasseDeriv_add, map_add, map_add, hP k hk, hQ k hk, add_zero]

lemma hasIndexAtLeast_neg {m : ℕ} {P : MvPolynomial (Fin m) ℤ} {x : Fin m → ℚ}
    {d : Fin m → ℕ} {θ : ℝ} (hP : HasIndexAtLeast P x d θ) :
    HasIndexAtLeast (-P) x d θ := by
  intro k hk
  rw [hasseDeriv_neg, map_neg, map_neg, hP k hk, neg_zero]

lemma hasIndexAtLeast_C_mul {m : ℕ} (c : ℤ) {P : MvPolynomial (Fin m) ℤ} {x : Fin m → ℚ}
    {d : Fin m → ℕ} {θ : ℝ} (hP : HasIndexAtLeast P x d θ) :
    HasIndexAtLeast (MvPolynomial.C c * P) x d θ := by
  intro k hk
  rw [hasseDeriv_C_mul, map_mul, map_mul, hP k hk, mul_zero]

lemma hasIndexAtLeast_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℤ) (x : Fin m → ℚ) (d : Fin m → ℕ) (θ : ℝ)
    (hf : ∀ i ∈ s, HasIndexAtLeast (f i) x d θ) :
    HasIndexAtLeast (∑ i ∈ s, f i) x d θ := by
  intro k hk
  rw [hasseDeriv_sum, map_sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi k hk

lemma hasIndexAtLeast_hasseDeriv {m : ℕ} (k₀ : Fin m →₀ ℕ) {P : MvPolynomial (Fin m) ℤ}
    {x : Fin m → ℚ} {d : Fin m → ℕ} {θ : ℝ} (hP : HasIndexAtLeast P x d θ) :
    HasIndexAtLeast (hasseDeriv k₀ P) x d (θ - ∑ j : Fin m, (k₀ j : ℝ) / (d j : ℝ)) := by
  intro k hk
  rw [hasseDeriv_comp, map_mul, map_mul]
  have hsum : ∑ j : Fin m, ((k + k₀) j : ℝ) / (d j : ℝ) < θ := by
    have heq : ∑ j : Fin m, ((k + k₀) j : ℝ) / (d j : ℝ) =
        (∑ j : Fin m, (k j : ℝ) / (d j : ℝ)) + ∑ j : Fin m, (k₀ j : ℝ) / (d j : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      simp only [Finsupp.add_apply, Nat.cast_add, add_div]
    linarith
  rw [hP (k + k₀) hsum, mul_zero]

lemma hasIndexAtLeast_mul {m : ℕ} {P Q : MvPolynomial (Fin m) ℤ} {x : Fin m → ℚ}
    {d : Fin m → ℕ} {θ₁ θ₂ : ℝ} (hP : HasIndexAtLeast P x d θ₁) (hQ : HasIndexAtLeast Q x d θ₂) :
    HasIndexAtLeast (P * Q) x d (θ₁ + θ₂) := by
  intro k hk
  rw [hasseDeriv_mul, map_sum, map_sum]
  apply Finset.sum_eq_zero; intro ab hab
  have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have hsplit : (∑ j : Fin m, (ab.1 j : ℝ) / (d j : ℝ)) + (∑ j : Fin m, (ab.2 j : ℝ) / (d j : ℝ)) =
      ∑ j : Fin m, (k j : ℝ) / (d j : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hj := congr_arg (fun g : Fin m →₀ ℕ => g j) hsum
    simp only [Finsupp.add_apply] at hj
    rw [← hj, Nat.cast_add, add_div]
  rw [map_mul, map_mul]
  by_cases h1 : (∑ j : Fin m, (ab.1 j : ℝ) / (d j : ℝ)) < θ₁
  · rw [hP ab.1 h1, zero_mul]
  · have h2 : (∑ j : Fin m, (ab.2 j : ℝ) / (d j : ℝ)) < θ₂ := by linarith
    rw [hQ ab.2 h2, mul_zero]

lemma hasIndexAtLeast_prod {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℤ) (x : Fin m → ℚ) (d : Fin m → ℕ) (θ : ι → ℝ)
    (hf : ∀ i ∈ s, HasIndexAtLeast (f i) x d (θ i)) :
    HasIndexAtLeast (∏ i ∈ s, f i) x d (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasIndexAtLeast_of_nonpos _ _ _ le_rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hasIndexAtLeast_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasIndexAtLeast_scale_deg {m : ℕ} {P : MvPolynomial (Fin m) ℤ} {x : Fin m → ℚ}
    {d : Fin m → ℕ} {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (hP : HasIndexAtLeast P x d θ) :
    HasIndexAtLeast P x (fun j => r * d j) (θ / (r : ℝ)) := by
  intro k hk
  apply hP k
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1 : ∑ j : Fin m, (k j : ℝ) / ((r * d j : ℕ) : ℝ) =
      (∑ j : Fin m, (k j : ℝ) / (d j : ℝ)) / (r : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    push_cast; rw [div_div, mul_comm]
  rw [h1, div_lt_div_iff_of_pos_right hr_pos] at hk
  exact hk

/-- Every nonzero polynomial `P` admits a minimizing derivative `k₀` where `(hasseDeriv k₀ P)(x) ≠ 0`. -/
lemma exists_min_nonvanishing_index {m : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : P ≠ 0)
    (x : Fin m → ℚ) (d : Fin m → ℕ) (hd : ∀ j, P.degreeOf j ≤ d j) :
    ∃ k₀ : Fin m →₀ ℕ,
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℚ) (hasseDeriv k₀ P)) ≠ 0 ∧
      HasIndexAtLeast P x d (∑ j : Fin m, (k₀ j : ℝ) / (d j : ℝ)) := by
  classical
  -- First produce a top-total-degree monomial `a₀ ∈ P.support` where `hasseDeriv a₀ P = C (P.coeff a₀) ≠ 0`.
  have hsupp_ne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he; apply hP; ext a
    exact MvPolynomial.not_mem_support_iff.mp (by simp [he])
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
    Finset.exists_max_image P.support (fun a => ∑ j : Fin m, a j) hsupp_ne
  have ha₀_deriv : hasseDeriv a₀ P = MvPolynomial.C (P.coeff a₀) := by
    ext b
    rw [coeff_hasseDeriv, MvPolynomial.coeff_C]
    by_cases hb : b = 0
    · subst hb; simp
    · rw [if_neg (Ne.symm hb)]
      have hlt : ∑ j : Fin m, a₀ j < ∑ j : Fin m, (b + a₀) j := by
        have hex : ∃ j, 0 < b j := by
          by_contra hall; push_neg at hall; apply hb; ext j; exact Nat.eq_zero_of_le_zero (hall j)
        rcases hex with ⟨j₀, hj₀⟩
        exact Finset.sum_lt_sum (fun j _ => by simp [Finsupp.add_apply])
          ⟨j₀, Finset.mem_univ j₀, by simp [Finsupp.add_apply]; omega⟩
      have hnot : b + a₀ ∉ P.support := fun h => not_lt_of_ge (ha₀_max _ h) hlt
      rw [MvPolynomial.not_mem_support_iff.mp hnot, mul_zero]
  have ha₀_eval : MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℚ) (hasseDeriv a₀ P)) ≠ 0 := by
    rw [ha₀_deriv, MvPolynomial.map_C, MvPolynomial.eval_C, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp ha₀_mem)
  -- Restrict to the finite box `Box = {k : Fin m →₀ ℕ | ∀ j, k j ≤ d j}`.
  let Box : Finset (Fin m →₀ ℕ) :=
    (Fintype.piFinset fun j : Fin m => Finset.range (d j + 1)).image
      (fun f => Finsupp.equivFunOnFinite.symm f)
  let S : Finset (Fin m →₀ ℕ) := Box.filter fun k =>
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℚ) (hasseDeriv k P)) ≠ 0
  have ha₀_in_S : a₀ ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨?_, ha₀_eval⟩
    rw [Finset.mem_image]
    refine ⟨fun j => a₀ j, ?_, by ext j; simp⟩
    rw [Fintype.mem_piFinset]; intro j
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun k => k j) ha₀_mem) (hd j)
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
    Finset.exists_min_image S (fun k => ∑ j : Fin m, (k j : ℝ) / (d j : ℝ)) ⟨a₀, ha₀_in_S⟩
  refine ⟨k₀, (Finset.mem_filter.mp hk₀_mem).2, ?_⟩
  intro k hk_lt
  by_contra hne
  by_cases hk_box : ∀ j : Fin m, k j ≤ d j
  · have hk_in_S : k ∈ S := by
      rw [Finset.mem_filter]; refine ⟨?_, hne⟩
      rw [Finset.mem_image]
      refine ⟨fun j => k j, ?_, by ext j; simp⟩
      rw [Fintype.mem_piFinset]; intro j
      rw [Finset.mem_range, Nat.lt_succ_iff]; exact hk_box j
    exact not_lt_of_ge (hk₀_min k hk_in_S) hk_lt
  · push_neg at hk_box
    rcases hk_box with ⟨j₀, hj₀⟩
    have h0 : hasseDeriv k P = 0 := by
      ext b; rw [coeff_hasseDeriv, MvPolynomial.coeff_zero]
      have hnot : b + k ∉ P.support := by
        intro hm
        have h1 : (b + k) j₀ ≤ d j₀ :=
          le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun n => n j₀) hm) (hd j₀)
        simp only [Finsupp.add_apply] at h1; omega
      rw [MvPolynomial.not_mem_support_iff.mp hnot, mul_zero]
    rw [h0, map_zero, map_zero] at hne
    exact hne rfl

/-- Exact additivity of index for disjoint-variable product `W = renameL U * renameR V`! -/
lemma hasIndexAtLeast_split_disjoint {m : ℕ} {U : MvPolynomial (Fin m) ℤ} {V : MvPolynomial (Fin 1) ℤ}
    (hU : U ≠ 0) (hV : V ≠ 0) (x : Fin (m + 1) → ℚ) (d : Fin (m + 1) → ℕ)
    (hdegU : ∀ j : Fin m, U.degreeOf j ≤ d j.castSucc) (hdegV : V.degreeOf 0 ≤ d (Fin.last m))
    {θ : ℝ} (hW : HasIndexAtLeast (renameL U * renameR V) x d θ) :
    ∃ θU θV : ℝ,
      HasIndexAtLeast U (fun j => x j.castSucc) (fun j => d j.castSucc) θU ∧
      HasIndexAtLeast V (fun _ => x (Fin.last m)) (fun _ => d (Fin.last m)) θV ∧
      θ ≤ θU + θV := by
  obtain ⟨kU, hkU_ne, hidxU⟩ :=
    exists_min_nonvanishing_index hU (fun j => x j.castSucc) (fun j => d j.castSucc) hdegU
  obtain ⟨kV, hkV_ne, hidxV⟩ :=
    exists_min_nonvanishing_index hV (fun _ => x (Fin.last m)) (fun _ => d (Fin.last m))
      (fun j => by fin_cases j; exact hdegV)
  refine ⟨∑ j : Fin m, (kU j : ℝ) / (d j.castSucc : ℝ),
    ∑ j : Fin 1, (kV j : ℝ) / (d (Fin.last m) : ℝ), hidxU, hidxV, ?_⟩
  by_contra hlt
  push_neg at hlt
  let k : Fin (m + 1) →₀ ℕ := kU.mapDomain Fin.castSucc + kV.mapDomain (fun _ => Fin.last m)
  have hk_sum : ∑ j : Fin (m + 1), (k j : ℝ) / (d j : ℝ) =
      (∑ j : Fin m, (kU j : ℝ) / (d j.castSucc : ℝ)) +
      (∑ j : Fin 1, (kV j : ℝ) / (d (Fin.last m) : ℝ)) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      have hj : k j.castSucc = kU j := by
        simp only [k, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective m)]
        rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨_, h⟩ => (Fin.castSucc_lt_last j).ne h.symm), add_zero]
      rw [hj]
    · simp only [Fin.sum_univ_one]
      have hlast : k (Fin.last m) = kV 0 := by
        simp only [k, Finsupp.add_apply]
        rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨i, h⟩ => (Fin.castSucc_lt_last i).ne h), zero_add]
        have hinj : Function.Injective (fun _ : Fin 1 => Fin.last m) := fun a b _ => Subsingleton.elim a b
        exact Finsupp.mapDomain_apply hinj kV 0
      rw [hlast]
  have hzero := hW k (by rwa [hk_sum])
  rw [hasseDeriv_mul_split, map_mul, map_mul] at hzero
  have hevalL : MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℚ) (renameL (hasseDeriv kU U))) =
      MvPolynomial.eval (fun j => x j.castSucc) (MvPolynomial.map (Int.castRingHom ℚ) (hasseDeriv kU U)) := by
    simp only [renameL, MvPolynomial.map_rename, MvPolynomial.eval_rename]; rfl
  have hevalR : MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℚ) (renameR (hasseDeriv kV V))) =
      MvPolynomial.eval (fun _ => x (Fin.last m)) (MvPolynomial.map (Int.castRingHom ℚ) (hasseDeriv kV V)) := by
    simp only [renameR, MvPolynomial.map_rename, MvPolynomial.eval_rename]; rfl
  rw [hevalL, hevalR] at hzero
  exact mul_ne_zero hkU_ne hkV_ne hzero

end IndexPredicate

section RothBase

/-- Convert `MvPolynomial (Fin 1) R` to `Polynomial R` via `X 0 ↦ X`. -/
noncomputable def toPoly1 {R : Type*} [CommRing R] : MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial R)))
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)))
    (by ext; simp)
    (by ext i; fin_cases i; simp)

lemma toPoly1_coeff {R : Type*} [CommRing R] (P : MvPolynomial (Fin 1) R) (k : ℕ) :
    (toPoly1 P).coeff k = P.coeff (Finsupp.single 0 k) := by
  induction P using MvPolynomial.induction_on' with
  | h1 m c =>
    have hm : m = Finsupp.single 0 (m 0) := by
      apply Finsupp.ext; intro j; fin_cases j; simp
    rw [hm]
    have hto : toPoly1 (MvPolynomial.monomial (Finsupp.single 0 (m 0)) c) =
        Polynomial.monomial (m 0) c := by
      rw [MvPolynomial.monomial_eq, map_mul]
      have hC : toPoly1 (MvPolynomial.C c) = Polynomial.C c := by
        simpa [Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] using AlgEquiv.commutes toPoly1 c
      have hprod : (Finsupp.single (0 : Fin 1) (m 0)).prod (fun j n => MvPolynomial.X j ^ n) =
          (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ (m 0) := by
        simp [Finsupp.prod_single_index]
      have hX : toPoly1 (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) = Polynomial.X := by
        simp [toPoly1]
      rw [hC, hprod, map_pow, hX, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hto, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : m 0 = k
    · subst h; simp
    · have hne : Finsupp.single (0 : Fin 1) (m 0) ≠ Finsupp.single 0 k := fun heq =>
        h (by simpa using congr_arg (fun f : Fin 1 →₀ ℕ => f 0) heq)
      simp [h, hne]
  | h2 P₁ P₂ h₁ h₂ =>
    rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, h₁, h₂]

lemma toPoly1_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 1) R) :
    toPoly1 (MvPolynomial.map f P) = (toPoly1 P).map f := by
  ext k; rw [toPoly1_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map, toPoly1_coeff]

lemma toPoly1_eval {R : Type*} [CommRing R] (P : MvPolynomial (Fin 1) R) (a : R) :
    (toPoly1 P).eval a = MvPolynomial.eval (fun _ : Fin 1 => a) P := by
  induction P using MvPolynomial.induction_on with
  | h_C c =>
    have hC : toPoly1 (MvPolynomial.C c) = Polynomial.C c := by
      simpa [Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] using AlgEquiv.commutes toPoly1 c
    rw [hC, Polynomial.eval_C, MvPolynomial.eval_C]
  | h_add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | h_X P₁ i hi =>
    fin_cases i
    dsimp only
    change Polynomial.eval a (toPoly1 (P₁ * MvPolynomial.X (0 : Fin 1))) =
      MvPolynomial.eval (fun _ : Fin 1 => a) (P₁ * MvPolynomial.X (0 : Fin 1))
    have hX : toPoly1 (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) = Polynomial.X := by simp [toPoly1]
    rw [map_mul, Polynomial.eval_mul, hX, Polynomial.eval_X, hi, map_mul, MvPolynomial.eval_X]

/-- Vanishing of the first `t` Hasse derivatives at `x : ℚ` implies `(X - C x)^t ∣ toPoly1 P`. -/
private lemma linear_pow_dvd_of_hasseDeriv_vanish (P : MvPolynomial (Fin 1) ℚ) (x : ℚ) :
    ∀ t : ℕ, (∀ j < t, MvPolynomial.eval (fun _ : Fin 1 => x) (hasseDeriv (Finsupp.single 0 j) P) = 0) →
      (Polynomial.X - Polynomial.C x) ^ t ∣ toPoly1 P := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro hvan
    obtain ⟨g, hg⟩ := ih (fun j hj => hvan j (Nat.lt_succ_of_lt hj))
    let G : MvPolynomial (Fin 1) ℚ := toPoly1.symm g
    let L : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 - MvPolynomial.C x
    have hP_eq : P = L ^ t * G := by
      apply toPoly1.injective
      rw [hg, map_mul, map_pow, AlgEquiv.apply_symm_apply]
      congr 2
      have hX : toPoly1 (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) = Polynomial.X := by simp [toPoly1]
      have hC : toPoly1 (MvPolynomial.C x) = Polynomial.C x := by
        simpa [Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] using AlgEquiv.commutes toPoly1 x
      rw [map_sub, hX, hC]
    have hL_deriv : ∀ a : ℕ, hasseDeriv (Finsupp.single 0 a) (L ^ t) =
        if a ≤ t then MvPolynomial.C ((t.choose a : ℕ) : ℚ) * L ^ (t - a) else 0 := by
      -- Prove by induction on `t` using `hasseDeriv_mul`!
      clear ih hg hP_eq hvan G g P
      induction t with
      | zero =>
        intro a; cases a with
        | zero => simp
        | succ a =>
          rw [pow_zero, if_neg (by omega)]
          ext b; rw [coeff_hasseDeriv, MvPolynomial.coeff_zero]
          have hne : b + Finsupp.single (0 : Fin 1) (a + 1) ≠ 0 := by
            intro h0; have := congr_arg (fun f : Fin 1 →₀ ℕ => f 0) h0
            simp [Finsupp.add_apply] at this
          rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne), mul_zero]
      | succ t iht =>
        intro a
        rw [pow_succ, hasseDeriv_mul]
        have hL1 : ∀ b : Fin 1 →₀ ℕ, hasseDeriv b L =
            if b = 0 then L else if b = Finsupp.single 0 1 then 1 else 0 := by
          intro b
          by_cases hb0 : b = 0
          · subst hb0; simp
          · rw [if_neg hb0]
            have hL_split : L = MvPolynomial.monomial (Finsupp.single 0 1) 1 - MvPolynomial.monomial 0 x := by
              rfl
            rw [hL_split, hasseDeriv_sub, hasseDeriv_monomial, hasseDeriv_monomial]
            have hnot0 : ¬ b ≤ 0 := fun h => hb0 (le_antisymm h (zero_le b))
            rw [if_neg hnot0, sub_zero]
            by_cases hb1 : b = Finsupp.single 0 1
            · subst hb1
              rw [if_pos le_rfl, if_pos rfl, tsub_self]
              have hprod : ∏ v ∈ (Finsupp.single (0 : Fin 1) 1).support,
                  ((Finsupp.single (0 : Fin 1) 1) v).choose ((Finsupp.single (0 : Fin 1) 1) v) = 1 :=
                Finset.prod_eq_one fun v _ => Nat.choose_self _
              rw [hprod, Nat.cast_one, mul_one]; rfl
            · rw [if_neg hb1]
              have hnot1 : ¬ b ≤ Finsupp.single 0 1 := by
                intro hle
                have h0 : b 0 ≤ 1 := by simpa using hle 0
                have hcases : b 0 = 0 ∨ b 0 = 1 := by omega
                rcases hcases with h0' | h1'
                · exact hb0 (by apply Finsupp.ext; intro i; fin_cases i; exact h0')
                · exact hb1 (by apply Finsupp.ext; intro i; fin_cases i; simpa using h1')
              rw [if_neg hnot1]
        -- Only `b = 0` and `b = single 0 1` contribute!
        have hsum_eq : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) a),
            hasseDeriv ab.1 (L ^ t) * hasseDeriv ab.2 L =
            hasseDeriv (Finsupp.single 0 a) (L ^ t) * L +
            (if 1 ≤ a then hasseDeriv (Finsupp.single 0 (a - 1)) (L ^ t) else 0) := by
          by_cases ha0 : a = 0
          · subst ha0
            simp only [Finsupp.single_zero, show ¬ 1 ≤ 0 by omega, ↓reduceIte, add_zero]
            rw [Finset.sum_eq_single (0, 0)]
            · simp
            · rintro ⟨u, v⟩ huv hne
              have h0 := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
              have hu : u = 0 := by apply Finsupp.ext; intro i; have := congr_arg (fun f : Fin 1 →₀ ℕ => f i) h0; dsimp only at this; rw [Finsupp.add_apply, Finsupp.zero_apply] at this; rw [Finsupp.zero_apply]; omega
              have hv : v = 0 := by apply Finsupp.ext; intro i; have := congr_arg (fun f : Fin 1 →₀ ℕ => f i) h0; dsimp only at this; rw [Finsupp.add_apply, Finsupp.zero_apply] at this; rw [Finsupp.zero_apply]; omega
              exact (hne (Prod.ext hu hv)).elim
            · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero 0))).elim
          · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
            rw [if_pos ha1]
            let p0 : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) := (Finsupp.single 0 a, 0)
            let p1 : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) := (Finsupp.single 0 (a - 1), Finsupp.single 0 1)
            have hp01 : p0 ≠ p1 := fun h => by
              have := congr_arg (fun p : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) => p.2 0) h
              simp [p0, p1] at this
            have hp0_mem : p0 ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) a) :=
              Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _)
            have hp1_mem : p1 ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) a) := by
              rw [Finset.HasAntidiagonal.mem_antidiagonal]
              apply Finsupp.ext; intro i; fin_cases i; simp [p1, Finsupp.add_apply]; omega
            rw [← Finset.sum_subset (s₁ := {p0, p1})]
            · rw [Finset.sum_pair hp01]
              have h1ne0 : Finsupp.single (0 : Fin 1) 1 ≠ 0 := by
                intro h; have := congr_arg (fun f : Fin 1 →₀ ℕ => f 0) h; simp at this
              rw [hL1 0, if_pos rfl, hL1 (Finsupp.single 0 1), if_neg h1ne0, if_pos rfl, mul_one]
            · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl <;> assumption
            · intro p hp hnot
              rw [hL1 p.2]
              split_ifs with h0 h1
              · exfalso; apply hnot; simp only [Finset.mem_insert, Finset.mem_singleton]; left
                have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
                rw [h0, add_zero] at hs; exact Prod.ext hs h0
              · exfalso; apply hnot; simp only [Finset.mem_insert, Finset.mem_singleton]; right
                have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
                have hfst : p.1 = Finsupp.single 0 (a - 1) := by
                  apply Finsupp.ext; intro i; fin_cases i
                  have := congr_arg (fun f : Fin 1 →₀ ℕ => f 0) hs
                  simp [h1, Finsupp.add_apply] at this ⊢; omega
                exact Prod.ext hfst h1
              · rw [mul_zero]
        rw [hsum_eq, iht a]
        by_cases ha0 : a = 0
        · subst ha0; simp [pow_succ]
        · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
          rw [if_pos ha1, iht (a - 1)]
          by_cases hat : a ≤ t
          · have hat1 : a - 1 ≤ t := by omega
            have hat2 : a ≤ t + 1 := by omega
            rw [if_pos hat, if_pos hat1, if_pos hat2]
            have hpow : L ^ (t - a) * L = L ^ (t + 1 - a) := by
              rw [← pow_succ]; congr 1; omega
            have hpow2 : t - (a - 1) = t + 1 - a := by omega
            rw [mul_assoc, hpow, hpow2, ← add_mul, ← map_add, ← Nat.cast_add]
            congr 2
            have hch : (t + 1).choose a = t.choose (a - 1) + t.choose a := by
              cases a with | zero => omega | succ a' => simp [Nat.choose_succ_succ]
            rw [hch, add_comm]
          · by_cases haeq : a = t + 1
            · subst haeq; simp
            · have h1 : ¬ a - 1 ≤ t := by omega
              have h2 : ¬ a ≤ t + 1 := by omega
              rw [if_neg hat, if_neg h1, if_neg h2]; simp
    -- Now evaluate `hasseDeriv (single 0 t) P` at `x`: it equals `g.eval x`!
    have hgt : g.eval x = 0 := by
      have h0 := hvan t (Nat.lt_succ_self t)
      rw [hP_eq, hasseDeriv_mul, map_sum] at h0
      have hterm : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) t),
          MvPolynomial.eval (fun _ : Fin 1 => x) (hasseDeriv ab.1 (L ^ t) * hasseDeriv ab.2 G) =
          if ab = (Finsupp.single 0 t, 0) then g.eval x else 0 := by
        intro ab hab
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have ha_eq : ab.1 = Finsupp.single 0 (ab.1 0) := by apply Finsupp.ext; intro i; fin_cases i; simp
        have hb_eq : ab.2 = Finsupp.single 0 (ab.2 0) := by apply Finsupp.ext; intro i; fin_cases i; simp
        have hadd : ab.1 0 + ab.2 0 = t := by
          have := congr_arg (fun f : Fin 1 →₀ ℕ => f 0) hsum
          simpa [Finsupp.add_apply] using this
        rw [ha_eq, hL_deriv (ab.1 0), if_pos (by omega), map_mul, map_mul, MvPolynomial.eval_C, map_pow]
        have hLx : MvPolynomial.eval (fun _ : Fin 1 => x) L = 0 := by simp [L]
        rw [hLx]
        by_cases hfull : ab.1 0 = t
        · have hb0 : ab.2 = 0 := by rw [hb_eq]; apply Finsupp.ext; intro i; fin_cases i; simp; omega
          have hab_eq : ab = (Finsupp.single 0 t, 0) := Prod.ext (by rw [ha_eq, hfull]) hb0
          rw [if_pos hab_eq, hfull, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
            one_mul, one_mul, hb0, hasseDeriv_zero_order, ← toPoly1_eval, AlgEquiv.apply_symm_apply]
        · have hab_ne : ab ≠ (Finsupp.single 0 t, 0) := fun h => hfull (by
            have := congr_arg (fun p : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) => p.1 0) h; simpa using this)
          rw [if_neg hab_ne, zero_pow (by omega), mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
      have hmem : (Finsupp.single (0 : Fin 1) t, (0 : Fin 1 →₀ ℕ)) ∈
          Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) t) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _)
      rwa [if_pos hmem] at h0
    obtain ⟨g', hg'⟩ := Polynomial.dvd_iff_isRoot.mpr hgt
    refine ⟨g', ?_⟩
    rw [hg, hg', pow_succ]; ring

/-- **Sharp 1-Variable Roth Base Case**:
If `P : MvPolynomial (Fin 1) ℤ` (`P ≠ 0`, `deg ≤ d₀`) has index `≥ θ` at `x : ℚ`, then
there exists `t : ℕ` with `θ * d₀ ≤ t` and `(max x.num.natAbs x.den) ^ t ≤ supNormZ P`. -/
theorem roth_lemma_base (P : MvPolynomial (Fin 1) ℤ) (hP : P ≠ 0)
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (hdeg : P.degreeOf 0 ≤ d₀)
    (x : ℚ) (θ : ℝ) (hidx : HasIndexAtLeast P (fun _ => x) (fun _ => d₀) θ) :
    ∃ t : ℕ, θ * (d₀ : ℝ) ≤ (t : ℝ) ∧ (max x.num.natAbs x.den) ^ t ≤ supNormZ P := by
  classical
  obtain ⟨k₀, hk₀_ne, hk₀_min⟩ :=
    exists_min_nonvanishing_index hP (fun _ => x) (fun _ => d₀) (fun j => by fin_cases j; exact hdeg)
  let t : ℕ := k₀ 0
  have ht_ge : θ * (d₀ : ℝ) ≤ (t : ℝ) := by
    have hnot : ¬ (∑ j : Fin 1, (k₀ j : ℝ) / (d₀ : ℝ)) < θ := fun hlt => hk₀_ne (hidx k₀ hlt)
    simp only [Fin.sum_univ_one] at hnot
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀
    rw [not_lt, le_div_iff₀ hd₀_pos] at hnot
    exact hnot
  -- Show `(C x.den * X - C x.num)^t ∣ toPoly1 P` in `Polynomial ℤ`!
  have hvan : ∀ j < t, MvPolynomial.eval (fun _ : Fin 1 => x)
      (hasseDeriv (Finsupp.single 0 j) (MvPolynomial.map (Int.castRingHom ℚ) P)) = 0 := by
    intro j hj
    rw [← hasseDeriv_map]
    apply hk₀_min (Finsupp.single 0 j)
    simp only [Fin.sum_univ_one, Finsupp.single_eq_same]
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀
    exact div_lt_div_of_pos_right (by exact_mod_cast hj) hd₀_pos
  have hdvdQ : (Polynomial.X - Polynomial.C x) ^ t ∣ (toPoly1 P).map (Int.castRingHom ℚ) := by
    rw [← toPoly1_map]
    exact linear_pow_dvd_of_hasseDeriv_vanish _ x t hvan
  let linZ : Polynomial ℤ := Polynomial.C (x.den : ℤ) * Polynomial.X - Polynomial.C x.num
  have hlinQ : linZ.map (Int.castRingHom ℚ) =
      Polynomial.C (x.den : ℚ) * (Polynomial.X - Polynomial.C x) := by
    simp only [linZ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Int.coe_castRingHom, Int.cast_natCast]
    have hxq : (x.den : ℚ) * x = (x.num : ℚ) := by
      have hpos : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
      calc (x.den : ℚ) * x = (x.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by rw [Rat.num_div_den]
        _ = (x.num : ℚ) := mul_div_cancel₀ _ hpos
    rw [mul_sub, ← Polynomial.C_mul, hxq]
  have hdvdQ' : (linZ ^ t).map (Int.castRingHom ℚ) ∣ (toPoly1 P).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_pow, hlinQ, mul_pow]
    rcases hdvdQ with ⟨q, hq⟩
    refine ⟨Polynomial.C ((x.den : ℚ) ^ t)⁻¹ * q, ?_⟩
    have hq_ne : ((x.den : ℚ) ^ t) ≠ 0 := pow_ne_zero t (by exact_mod_cast x.pos.ne')
    rw [hq, ← map_pow]
    calc (Polynomial.X - Polynomial.C x) ^ t * q
        = (Polynomial.C ((x.den : ℚ) ^ t) * Polynomial.C ((x.den : ℚ) ^ t)⁻¹) *
          ((Polynomial.X - Polynomial.C x) ^ t * q) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ hq_ne, map_one, one_mul]
      _ = Polynomial.C ((x.den : ℚ) ^ t) * (Polynomial.X - Polynomial.C x) ^ t *
          (Polynomial.C ((x.den : ℚ) ^ t)⁻¹ * q) := by ring
  -- `linZ` is primitive in `ℤ[X]` since `Nat.Coprime x.num.natAbs x.den`!
  have hlin_prim : linZ.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hr1 : r ∣ linZ.coeff 1 := by
      rcases hr with ⟨q, hq⟩
      exact ⟨q.coeff 1, by rw [hq, Polynomial.coeff_C_mul]⟩
    have hr0 : r ∣ linZ.coeff 0 := by
      rcases hr with ⟨q, hq⟩
      exact ⟨q.coeff 0, by rw [hq, Polynomial.coeff_C_mul]⟩
    have hc1 : linZ.coeff 1 = (x.den : ℤ) := by
      simp only [linZ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hc0 : linZ.coeff 0 = -x.num := by
      simp only [linZ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hc1] at hr1; rw [hc0] at hr0
    have hcop : IsCoprime (x.num : ℤ) (x.den : ℤ) := by
      exact Int.isCoprime_iff_nat_coprime.mpr x.reduced
    exact hcop.isUnit_of_dvd' (dvd_neg.mp hr0) hr1
  have hpow_prim : (linZ ^ t).IsPrimitive := by
    induction t with
    | zero =>
      rw [pow_zero, Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r ⟨q, hq⟩
      have h0 := congr_arg (fun f : Polynomial ℤ => f.coeff 0) hq
      simp only [Polynomial.coeff_one_zero, Polynomial.coeff_C_mul] at h0
      exact isUnit_of_mul_eq_one r (q.coeff 0) h0.symm
    | succ t iht => rw [pow_succ]; exact iht.mul hlin_prim
  have hdvdZ : linZ ^ t ∣ toPoly1 P := by
    have hP1_ne : toPoly1 P ≠ 0 := fun h => hP (toPoly1.injective (by rwa [map_zero]))
    have hprim_P : (toPoly1 P).primPart.IsPrimitive := Polynomial.isPrimitive_primPart (toPoly1 P)
    have hcont_ne : ((toPoly1 P).content : ℚ) ≠ 0 := by
      exact_mod_cast (Polynomial.content_eq_zero_iff.not.mpr hP1_ne)
    have hdvd_primQ : (linZ ^ t).map (algebraMap ℤ ℚ) ∣ (toPoly1 P).primPart.map (algebraMap ℤ ℚ) := by
      have h1 : (linZ ^ t).map (algebraMap ℤ ℚ) ∣ (toPoly1 P).map (algebraMap ℤ ℚ) := hdvdQ'
      rw [(toPoly1 P).eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C] at h1
      rcases h1 with ⟨q, hq⟩
      refine ⟨Polynomial.C ((toPoly1 P).content : ℚ)⁻¹ * q, ?_⟩
      have h2 := congr_arg (fun f => Polynomial.C ((toPoly1 P).content : ℚ)⁻¹ * f) hq
      simp only [← mul_assoc, ← Polynomial.C_mul, eq_intCast, inv_mul_cancel₀ hcont_ne, map_one, one_mul] at h2
      rw [h2]; ring
    have hdvd_primZ : linZ ^ t ∣ (toPoly1 P).primPart :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hpow_prim hprim_P).mpr hdvd_primQ
    rw [(toPoly1 P).eq_C_content_mul_primPart]
    exact dvd_mul_of_dvd_right hdvd_primZ _
  rcases hdvdZ with ⟨g, hg⟩
  have hf_ne : toPoly1 P ≠ 0 := fun h => hP (toPoly1.injective (by rwa [map_zero]))
  have hg_ne : g ≠ 0 := fun h => hf_ne (by rw [hg, h, mul_zero])
  have hlin_deg : linZ.natDegree = 1 := by
    have hlc : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.pos.ne'
    have h1 : (Polynomial.C (x.den : ℤ) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ hlc
    have h2 : (Polynomial.C x.num : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_C _
    change (Polynomial.C (x.den : ℤ) * Polynomial.X - Polynomial.C x.num).natDegree = 1
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, h2]; norm_num), h1]
  have hlin_lc : linZ.leadingCoeff = (x.den : ℤ) := by
    rw [Polynomial.leadingCoeff, hlin_deg]
    simp only [linZ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hcoeff_le : ∀ k : ℕ, ((toPoly1 P).coeff k).natAbs ≤ supNormZ P := fun k => by
    rw [toPoly1_coeff]; exact natAbs_coeff_le_supNormZ P _
  -- Bound 1: `x.den ^ t ≤ supNormZ P` from leading coefficient!
  have hden_le : x.den ^ t ≤ supNormZ P := by
    have hlc_eq : (toPoly1 P).leadingCoeff = (x.den : ℤ) ^ t * g.leadingCoeff := by
      rw [hg, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hlin_lc]
    have hg_lc : 1 ≤ g.leadingCoeff.natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))
    calc x.den ^ t = x.den ^ t * 1 := (mul_one _).symm
      _ ≤ x.den ^ t * g.leadingCoeff.natAbs := Nat.mul_le_mul_left _ hg_lc
      _ = ((toPoly1 P).leadingCoeff).natAbs := by
          rw [hlc_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_ofNat]
      _ ≤ supNormZ P := hcoeff_le (toPoly1 P).natDegree
  -- Bound 2: `x.num.natAbs ^ t ≤ supNormZ P` from lowest-degree nonzero coefficient!
  have hnum_le : x.num.natAbs ^ t ≤ supNormZ P := by
    by_cases hnum0 : x.num = 0
    · rw [hnum0, Int.natAbs_zero]
      cases t with
      | zero => simpa using supNormZ_pos_of_ne_zero hP
      | succ t' => simp
    · have hg_supp : g.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he; apply hg_ne; ext k
        exact Polynomial.not_mem_support_iff.mp (by simp [he])
      let s := g.support.min' hg_supp
      have hs_mem : s ∈ g.support := Finset.min'_mem g.support hg_supp
      have hs_min : ∀ k < s, g.coeff k = 0 := fun k hk => by
        by_contra hne
        exact not_lt_of_ge (Finset.min'_le g.support k (Polynomial.mem_support_iff.mpr hne)) hk
      have hcoeff_s : (toPoly1 P).coeff s = (-x.num) ^ t * g.coeff s := by
        rw [hg, Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (0, s)]
        · have h0 : (linZ ^ t).coeff 0 = (-x.num) ^ t := by
            rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
            simp [linZ]
          rw [h0]
        · rintro ⟨a, b⟩ hab hne
          have hadd := Finset.mem_antidiagonal.mp hab
          have hb_lt : b < s := by
            by_contra hge
            have hb_eq : b = s := by omega
            have ha_eq : a = 0 := by omega
            exact hne (Prod.ext ha_eq hb_eq)
          rw [hs_min b hb_lt, mul_zero]
        · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add s))).elim
      have hgs : 1 ≤ (g.coeff s).natAbs :=
        Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Polynomial.mem_support_iff.mp hs_mem))
      calc x.num.natAbs ^ t = x.num.natAbs ^ t * 1 := (mul_one _).symm
        _ ≤ x.num.natAbs ^ t * (g.coeff s).natAbs := Nat.mul_le_mul_left _ hgs
        _ = ((toPoly1 P).coeff s).natAbs := by
            rw [hcoeff_s, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]
        _ ≤ supNormZ P := hcoeff_le s
  refine ⟨t, ht_ge, ?_⟩
  rcases max_choice x.num.natAbs x.den with h | h <;> rw [h]
  · exact hnum_le
  · exact hden_le

end RothBase

section RothLemma

/-- Recursive ratio/exponent parameter for `m`-variable 1D Roth's Lemma. -/
noncomputable def rothOmega : ℕ → ℝ → ℝ
  | 0, σ => σ
  | 1, σ => σ / 2
  | m + 2, σ => min (σ ^ 2 / 32) (rothOmega (m + 1) (σ ^ 2 / 8))
termination_by m _ => m

lemma rothOmega_pos (m : ℕ) : ∀ {σ : ℝ}, 0 < σ → 0 < rothOmega m σ := by
  induction m with
  | zero => intro σ hσ; rw [rothOmega]; exact hσ
  | succ m ih =>
    cases m with
    | zero => intro σ hσ; rw [rothOmega]; linarith
    | succ m' => intro σ hσ; rw [rothOmega]; exact lt_min (by positivity) (ih (by positivity))

lemma rothOmega_le_one (m : ℕ) {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 2) : rothOmega m σ ≤ 1 := by
  cases m with
  | zero => rw [rothOmega]; linarith
  | succ m' =>
    cases m' with
    | zero => rw [rothOmega]; linarith
    | succ m'' => rw [rothOmega]; exact le_trans (min_le_left _ _) (by nlinarith)

/-- Elementary index sum lower bound for `∑_{b=0}^{r-1} max(0, σ - b / d) ≥ r * σ^2 / 4`
whenever `0 ≤ σ ≤ 1`, `1 ≤ d`, `1 ≤ r ≤ d + 1`. -/
private lemma wronskian_index_sum_ge (r d : ℕ) (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hr2 : r ≤ d + 1)
    (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    (r : ℝ) * σ ^ 2 / 4 ≤ ∑ b : Fin r, max (0 : ℝ) (σ - ((b : ℕ) : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hcase : (r : ℝ) ≤ σ * (d : ℝ)
  · -- Case 1: every `b < r` satisfies `σ - b / d ≥ 0`.
    have hge : ∑ b : Fin r, (σ - ((b : ℕ) : ℝ) / (d : ℝ)) ≤
        ∑ b : Fin r, max (0 : ℝ) (σ - ((b : ℕ) : ℝ) / (d : ℝ)) :=
      Finset.sum_le_sum fun b _ => le_max_right _ _
    have hsum_nat : (∑ b : Fin r, ((b : ℕ) : ℝ)) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      have h1 : 2 * ∑ b ∈ Finset.range r, b = r * (r - 1) := by
        rw [mul_comm]; exact Finset.sum_range_id_mul_two r
      have h2 : ∑ b : Fin r, ((b : ℕ) : ℝ) = ((∑ b ∈ Finset.range r, b : ℕ) : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range]; push_cast; rfl
      rw [h2]
      have h3 : 2 * ((∑ b ∈ Finset.range r, b : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
        have hcast : ((2 * ∑ b ∈ Finset.range r, b : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_ofNat, Nat.cast_one] at hcast
        exact hcast
      linarith
    have hsum : ∑ b : Fin r, (σ - ((b : ℕ) : ℝ) / (d : ℝ)) =
        (r : ℝ) * σ - ((r : ℝ) * ((r : ℝ) - 1) / 2) / (d : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, hsum_nat]
    have hle1 : ((r : ℝ) * ((r : ℝ) - 1) / 2) / (d : ℝ) ≤ (r : ℝ) * σ / 2 := by
      rw [div_le_iff₀ hd_pos]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
      nlinarith
    have hfinal : (r : ℝ) * σ ^ 2 / 4 ≤ (r : ℝ) * σ / 2 := by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
      have hrσ : (0 : ℝ) ≤ (r : ℝ) * σ := by positivity
      have hσsq : σ ^ 2 ≤ σ := by nlinarith
      have hmul : (r : ℝ) * σ ^ 2 ≤ (r : ℝ) * σ := mul_le_mul_of_nonneg_left hσsq hr0
      linarith
    linarith
  · -- Case 2: `r > σ * d`, so all `b ≤ ⌊σ * d⌋` lie in `Fin r`.
    push_neg at hcase
    let k : ℕ := Nat.floor (σ * (d : ℝ))
    have hk_le : (k : ℝ) ≤ σ * (d : ℝ) := Nat.floor_le (by positivity)
    have hk_lt_add : σ * (d : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_r : k < r := by
      have : (k : ℝ) < (r : ℝ) := lt_of_le_of_lt hk_le hcase
      exact_mod_cast this
    let S : Finset (Fin r) := Finset.univ.filter fun b => (b : ℕ) ≤ k
    have hS_sub : ∑ b ∈ S, max (0 : ℝ) (σ - ((b : ℕ) : ℝ) / (d : ℝ)) ≤
        ∑ b : Fin r, max (0 : ℝ) (σ - ((b : ℕ) : ℝ) / (d : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_left _ _
    have hS_eq : ∑ b ∈ S, (σ - ((b : ℕ) : ℝ) / (d : ℝ)) =
        ∑ b ∈ Finset.range (k + 1), (σ - (b : ℝ) / (d : ℝ)) := by
      refine Finset.sum_nbij (fun b => (b : ℕ)) ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_range, Nat.lt_succ_iff]; exact (Finset.mem_filter.mp hb).2
      · intro b₁ _ b₂ _ h; exact Fin.ext h
      · intro b hb
        rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hb
        refine ⟨⟨b, by omega⟩, ?_, rfl⟩
        simp [S, hb]
      · intro _ _; rfl
    have hsum_range : ∑ b ∈ Finset.range (k + 1), (σ - (b : ℝ) / (d : ℝ)) =
        ((k : ℝ) + 1) * (σ - (k : ℝ) / (2 * (d : ℝ))) := by
      have h1 : 2 * ∑ b ∈ Finset.range (k + 1), b = (k + 1) * k := by
        rw [mul_comm]; simpa [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (k + 1)
      have h2 : ∑ b ∈ Finset.range (k + 1), (b : ℝ) = ((k : ℝ) + 1) * (k : ℝ) / 2 := by
        have hcast : ((2 * ∑ b ∈ Finset.range (k + 1), b : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
          exact_mod_cast h1
        simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hcast
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, h2]
      field_simp [hd_pos.ne']; ring
    have hge1 : ((k : ℝ) + 1) * (σ - (k : ℝ) / (2 * (d : ℝ))) ≥ σ ^ 2 * (d : ℝ) / 2 := by
      have hterm2 : σ / 2 ≤ σ - (k : ℝ) / (2 * (d : ℝ)) := by
        have : (k : ℝ) / (2 * (d : ℝ)) ≤ σ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      nlinarith
    have hr_le_2d : (r : ℝ) ≤ 2 * (d : ℝ) := by
      have : r ≤ 2 * d := by omega
      exact_mod_cast this
    have hge2 : (r : ℝ) * σ ^ 2 / 4 ≤ σ ^ 2 * (d : ℝ) / 2 := by nlinarith
    have hS_le : ∑ b ∈ S, (σ - ((b : ℕ) : ℝ) / (d : ℝ)) ≤
        ∑ b ∈ S, max (0 : ℝ) (σ - ((b : ℕ) : ℝ) / (d : ℝ)) :=
      Finset.sum_le_sum fun b _ => le_max_right _ _
    linarith

/-- Helper: sup-norm of a product of `r` polynomials each bounded by degrees `d` and sup-norm `M`. -/
private lemma supNormZ_prod_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℤ) (d : Fin n → ℕ) (M : ℕ)
    (hdeg : ∀ i ∈ s, ∀ j, (f i).degreeOf j ≤ d j)
    (hM : ∀ i ∈ s, supNormZ (f i) ≤ M) :
    supNormZ (∏ i ∈ s, f i) ≤ (2 ^ (∑ j : Fin n, d j) * M) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [supNormZ_le_iff]; intro a
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_not_mem ha, pow_succ']
    have h1 := supNormZ_mul_le (f a) (∏ i ∈ s, f i) d (hdeg a (Finset.mem_insert_self a s))
    have hprod_d : ∏ j : Fin n, (d j + 1) ≤ 2 ^ (∑ j : Fin n, d j) := by
      calc ∏ j : Fin n, (d j + 1) ≤ ∏ j : Fin n, 2 ^ (d j) :=
            Finset.prod_le_prod' fun j _ => Nat.lt_two_pow_self
        _ = 2 ^ (∑ j : Fin n, d j) := by rw [Finset.prod_pow_eq_pow_sum]
    have hih := ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
    calc supNormZ (f a * ∏ i ∈ s, f i)
        ≤ (∏ j : Fin n, (d j + 1)) * supNormZ (f a) * supNormZ (∏ i ∈ s, f i) := h1
      _ ≤ (2 ^ (∑ j : Fin n, d j) * M) * (2 ^ (∑ j : Fin n, d j) * M) ^ s.card :=
          Nat.mul_le_mul (Nat.mul_le_mul hprod_d (hM a (Finset.mem_insert_self a s))) hih

/-- Minimal-rank decomposition of `P ∈ ℚ[Fin (m + 1)]` into `r` linearly independent pairs `(φ, ψ)`
with `1 ≤ r ≤ d_last + 1`. -/
private lemma minimal_rank_decomp {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℚ) (hP : P ≠ 0)
    (dLast : ℕ) (hdeg : P.degreeOf (Fin.last m) ≤ dLast) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ dLast + 1)
      (φ : Fin r → MvPolynomial (Fin m) ℚ) (ψ : Fin r → MvPolynomial (Fin 1) ℚ),
      LinearIndependent ℚ φ ∧ LinearIndependent ℚ ψ ∧
      P = ∑ i : Fin r, renameL (φ i) * renameR (ψ i) := by
  classical
  -- Extract the coefficient of `X (Fin.last m) ^ k` in `P` as a polynomial `c k ∈ MvPolynomial (Fin m) ℚ`.
  let c : Fin (dLast + 1) → MvPolynomial (Fin m) ℚ := fun k =>
    ∑ e ∈ P.support.filter (fun e => e (Fin.last m) = (k : ℕ)),
      MvPolynomial.monomial (e.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) (P.coeff e)
  have hP_expand : P = ∑ k : Fin (dLast + 1), renameL (c k) * renameR (MvPolynomial.X 0 ^ (k : ℕ)) := by
    have hterm : ∀ k : Fin (dLast + 1),
        renameL (c k) * renameR (MvPolynomial.X 0 ^ (k : ℕ)) =
        ∑ e ∈ P.support.filter (fun e => e (Fin.last m) = (k : ℕ)),
          MvPolynomial.monomial e (P.coeff e) := by
      intro k
      simp only [c, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e he
      have hk_eq : e (Fin.last m) = (k : ℕ) := (Finset.mem_filter.mp he).2
      simp only [renameL, renameR, MvPolynomial.rename_monomial, map_pow, MvPolynomial.rename_X]
      rw [mv_X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
      refine congr_arg (fun a => MvPolynomial.monomial a (P.coeff e)) ?_
      apply Finsupp.ext; intro i; refine Fin.lastCases ?_ ?_ i
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same, hk_eq]
        rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨x, hx⟩ => (Fin.castSucc_lt_last x).ne hx), zero_add]
      · intro j
        simp only [Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective m),
          Finsupp.comapDomain_apply, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne.symm, add_zero]
    simp_rw [hterm]
    rw [← Finset.sum_biUnion]
    · have hunion : (Finset.univ.biUnion fun k : Fin (dLast + 1) =>
          P.support.filter (fun e => e (Fin.last m) = (k : ℕ))) = P.support := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · rintro ⟨_, he, _⟩; exact he
        · intro he
          have hle : e (Fin.last m) ≤ dLast :=
            le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun n => n (Fin.last m)) he) hdeg
          exact ⟨⟨e (Fin.last m), Nat.lt_succ_of_le hle⟩, he, rfl⟩
      rw [hunion]
      exact MvPolynomial.as_sum P
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e h1 h2
      have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext this)
  -- Let `V := Submodule.span ℚ (Set.range c)`. It is finite-dimensional of rank `1 ≤ r ≤ dLast + 1`.
  haveI : NoZeroSMulDivisors ℚ (MvPolynomial (Fin m) ℚ) := ⟨fun {a p} h => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right; ext e
      have := congr_arg (fun f : MvPolynomial (Fin m) ℚ => f.coeff e) h
      simp [MvPolynomial.coeff_smul, ha] at this
      exact this⟩
  let V : Submodule ℚ (MvPolynomial (Fin m) ℚ) := Submodule.span ℚ (Set.range c)
  haveI : Fintype (Set.range c) := (Set.finite_range c).fintype
  haveI : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range c)
  let r := Module.finrank ℚ V
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hr0
    apply hP; rw [hP_expand]
    apply Finset.sum_eq_zero; intro k _
    have hck : c k = 0 := by
      have hm : c k ∈ V := Submodule.subset_span ⟨k, rfl⟩
      rwa [hVbot, Submodule.mem_bot] at hm
    rw [hck, map_zero, zero_mul]
  have hr_le : r ≤ dLast + 1 := by
    have h1 : Module.finrank ℚ V ≤ (Set.range c).toFinset.card := finrank_span_le_card (Set.range c)
    have h1' : (Set.range c).toFinset.card = Fintype.card (Set.range c) := Set.toFinset_card (Set.range c)
    have h2 : Fintype.card (Set.range c) ≤ Fintype.card (Fin (dLast + 1)) :=
      Fintype.card_le_of_surjective (Set.rangeFactorization c) Set.surjective_onto_range
    rw [Fintype.card_fin] at h2
    exact le_trans h1 (by rwa [h1'])
  let b := Module.finBasis ℚ V
  let φ : Fin r → MvPolynomial (Fin m) ℚ := fun i => (b i : MvPolynomial (Fin m) ℚ)
  let coord : Fin (dLast + 1) → Fin r → ℚ := fun k i =>
    b.repr ⟨c k, Submodule.subset_span ⟨k, rfl⟩⟩ i
  let ψ : Fin r → MvPolynomial (Fin 1) ℚ := fun i =>
    ∑ k : Fin (dLast + 1), MvPolynomial.C (coord k i) * MvPolynomial.X 0 ^ (k : ℕ)
  have hφ_lin : LinearIndependent ℚ φ := by
    have h1 := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro g hg
    apply h1 g
    apply Subtype.ext
    simpa [φ] using hg
  have hψ_lin : LinearIndependent ℚ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    -- For every `k : Fin (dLast + 1)`, the coefficient of `X 0 ^ k` in `∑ i, g i • ψ i = 0` is `∑ i, g i * coord k i = 0`.
    have hcoeff_k : ∀ k : Fin (dLast + 1), ∑ j : Fin r, g j * coord k j = 0 := by
      intro k
      have hk := congr_arg (fun f : MvPolynomial (Fin 1) ℚ => f.coeff (Finsupp.single 0 (k : ℕ))) hg
      dsimp only at hk; rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hk
      have hterm : ∀ j : Fin r,
          (g j • ψ j).coeff (Finsupp.single 0 (k : ℕ)) = g j * coord k j := by
        intro j
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        congr 1
        simp only [ψ, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single k]
        · rw [MvPolynomial.coeff_C_mul, mv_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
            if_pos rfl, mul_one]
        · intro k' _ hne
          rw [MvPolynomial.coeff_C_mul, mv_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
            if_neg (fun h => hne (Fin.ext (by simpa using congr_arg (fun f : Fin 1 →₀ ℕ => f 0) h))),
            mul_zero]
        · intro h; exact (h (Finset.mem_univ k)).elim
      simp_rw [hterm] at hk
      exact hk
    -- Thus the linear functional `f(v) = ∑ j, g j * b.repr v j` vanishes on every `c k`, hence on all of `V`!
    let f : V →ₗ[ℚ] ℚ :=
      ∑ j : Fin r, g j • ((Finsupp.lapply j).comp b.repr.toLinearMap)
    have hf_range : ∀ v (hv : v ∈ Set.range c), f ⟨v, Submodule.subset_span hv⟩ = 0 := by
      rintro _ ⟨k, rfl⟩
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        Finsupp.lapply_apply, LinearEquiv.coe_toLinearMap, smul_eq_mul]
      exact hcoeff_k k
    have hf_all : ∀ v : V, f v = 0 := by
      intro ⟨v, hv⟩
      refine Submodule.span_induction (p := fun w hw => f ⟨w, hw⟩ = 0) ?_ ?_ ?_ ?_ hv
      · intro w hw; exact hf_range w hw
      · exact map_zero f
      · intro w₁ w₂ hw₁ hw₂ h1 h2
        change f (⟨w₁, hw₁⟩ + ⟨w₂, hw₂⟩) = 0
        rw [map_add, h1, h2, add_zero]
      · intro a w hw h1
        change f (a • ⟨w, hw⟩) = 0
        rw [map_smul, h1, smul_zero]
    have hbi : ∑ j : Fin r, g j * (b.repr (b i)) j = 0 := by
      have h0 := hf_all (b i)
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        Finsupp.lapply_apply, smul_eq_mul] at h0
      exact h0
    rw [Finset.sum_eq_single i] at hbi
    · simpa [Basis.repr_self] using hbi
    · intro j _ hne; rw [Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hdecomp : P = ∑ i : Fin r, renameL (φ i) * renameR (ψ i) := by
    rw [hP_expand]
    have hc_eq : ∀ k : Fin (dLast + 1), c k = ∑ i : Fin r, coord k i • φ i := by
      intro k
      have h1 := (b.sum_repr ⟨c k, Submodule.subset_span ⟨k, rfl⟩⟩).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, φ, coord] using congr_arg Subtype.val h1
    calc ∑ k : Fin (dLast + 1), renameL (c k) * renameR (MvPolynomial.X 0 ^ (k : ℕ))
        = ∑ k : Fin (dLast + 1), ∑ i : Fin r,
            renameL (φ i) * renameR (MvPolynomial.C (coord k i) * MvPolynomial.X 0 ^ (k : ℕ)) := by
          apply Finset.sum_congr rfl; intro k _
          rw [hc_eq k, map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          rw [map_smul, map_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
            show renameR (MvPolynomial.C (coord k i)) = MvPolynomial.C (coord k i) from MvPolynomial.rename_C _ _]
          ring
      _ = ∑ i : Fin r, ∑ k : Fin (dLast + 1),
            renameL (φ i) * renameR (MvPolynomial.C (coord k i) * MvPolynomial.X 0 ^ (k : ℕ)) :=
          Finset.sum_comm
      _ = ∑ i : Fin r, renameL (φ i) * renameR (ψ i) := by
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.mul_sum, ← map_sum]
  exact ⟨r, hr_pos, hr_le, φ, ψ, hφ_lin, hψ_lin, hdecomp⟩

private lemma rothOmega_succ_le_left {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    rothOmega (n + 1) σ ≤ σ ^ 2 / 32 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [rothOmega]; exact min_le_left _ _

private lemma rothOmega_succ_le_right {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    rothOmega (n + 1) σ ≤ rothOmega n (σ ^ 2 / 8) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [rothOmega]; exact min_le_right _ _

/-- Inductive step of 1D Roth's Lemma from `n` to `n + 1` variables (`1 ≤ n`). -/
private lemma roth_lemma_step (n : ℕ) (hn : 1 ≤ n)
    (ih_roth : ∀ (σ' : ℝ), 0 < σ' → σ' ≤ 1 / 2 →
      ∀ (P' : MvPolynomial (Fin n) ℤ), P' ≠ 0 →
      ∀ (d' : Fin n → ℕ), (∀ j, 1 ≤ d' j) → (∀ j, P'.degreeOf j ≤ d' j) →
      ∀ (x' : Fin n → ℚ), (∀ j, 2 ≤ max (x' j).num.natAbs (x' j).den) →
      (∀ j : Fin n, (h : j.1 + 1 < n) → (d' ⟨j.1 + 1, h⟩ : ℝ) / (d' j : ℝ) ≤ rothOmega n σ') →
      (∀ j : Fin n, ((8 : ℝ) ^ (n * ∑ i : Fin n, d' i)) * (supNormZ P' : ℝ) ≤
        ((max (x' j).num.natAbs (x' j).den : ℕ) : ℝ) ^ (rothOmega n σ' * (d' j : ℝ))) →
      ¬ HasIndexAtLeast P' x' d' σ')
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (P : MvPolynomial (Fin (n + 1)) ℤ) (hP : P ≠ 0)
    (d : Fin (n + 1) → ℕ) (hd : ∀ j, 1 ≤ d j) (hdeg : ∀ j, P.degreeOf j ≤ d j)
    (x : Fin (n + 1) → ℚ) (hH2 : ∀ j, 2 ≤ max (x j).num.natAbs (x j).den)
    (hratio : ∀ j : Fin (n + 1), (h : j.1 + 1 < n + 1) →
      (d ⟨j.1 + 1, h⟩ : ℝ) / (d j : ℝ) ≤ rothOmega (n + 1) σ)
    (hheight : ∀ j : Fin (n + 1),
      ((8 : ℝ) ^ ((n + 1) * ∑ i : Fin (n + 1), d i)) * (supNormZ P : ℝ) ≤
        ((max (x j).num.natAbs (x j).den : ℕ) : ℝ) ^ (rothOmega (n + 1) σ * (d j : ℝ)))
    (hidx : HasIndexAtLeast P x d σ) : False := by
  let PQ : MvPolynomial (Fin (n + 1)) ℚ := MvPolynomial.map (Int.castRingHom ℚ) P
  have hPQ : PQ ≠ 0 := by
    intro h0; apply hP; ext a
    have ha := congr_arg (fun f : MvPolynomial (Fin (n + 1)) ℚ => f.coeff a) h0
    dsimp only [PQ] at ha
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at ha
    exact Int.cast_eq_zero.mp ha
  have hPQ_deg : PQ.degreeOf (Fin.last n) ≤ d (Fin.last n) :=
    le_trans (degreeOf_map_le _ _ _) (hdeg (Fin.last n))
  obtain ⟨r, hr1, hr_le, φ, ψ, hφ_lin, hψ_lin, hdecomp⟩ :=
    minimal_rank_decomp PQ hPQ (d (Fin.last n)) hPQ_deg
  haveI : NeZero r := ⟨by omega⟩
  -- Build generalized Wronskians for `φ` (in `Fin n`) and `ψ` (in `Fin 1`).
  obtain ⟨D, hD_ord, hU_det⟩ := exists_generalized_wronskian φ hφ_lin
  obtain ⟨E, hE_ord, hV_det⟩ := exists_generalized_wronskian ψ hψ_lin
  -- Construct the `r × r` integer Wronskian matrix `Wmat a b = hasseDeriv (D a, E b) P`.
  let pairExp : Fin r → Fin r → (Fin (n + 1) →₀ ℕ) := fun a b =>
    (D a).mapDomain Fin.castSucc + (E b).mapDomain (fun _ : Fin 1 => Fin.last n)
  let Wmat : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (n + 1)) ℤ) :=
    Matrix.of fun a b => hasseDeriv (pairExp a b) P
  let W : MvPolynomial (Fin (n + 1)) ℤ := Wmat.det
  -- Over `ℚ`, `map W = renameL U_Q * renameR V_Q ≠ 0`!
  let UQ : MvPolynomial (Fin n) ℚ := (Matrix.of fun a c : Fin r => hasseDeriv (D a) (φ c)).det
  let VQ : MvPolynomial (Fin 1) ℚ := (Matrix.of fun c b : Fin r => hasseDeriv (E b) (ψ c)).det
  have hWQ_eq : MvPolynomial.map (Int.castRingHom ℚ) W = renameL UQ * renameR VQ := by
    change MvPolynomial.map (Int.castRingHom ℚ) Wmat.det = _; rw [RingHom.map_det]
    let A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (n + 1)) ℚ) :=
      Matrix.of fun a c => renameL (hasseDeriv (D a) (φ c))
    let B : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (n + 1)) ℚ) :=
      Matrix.of fun c b => renameR (hasseDeriv (E b) (ψ c))
    have hmat_eq : (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix Wmat = A * B := by
      apply Matrix.ext; intro a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Wmat, Matrix.of_apply,
        Matrix.mul_apply, A, B]
      rw [hasseDeriv_map, show MvPolynomial.map (Int.castRingHom ℚ) P = PQ from rfl,
        hdecomp, hasseDeriv_sum]
      apply Finset.sum_congr rfl; intro c _
      exact hasseDeriv_mul_split (D a) (E b) (φ c) (ψ c)
    rw [hmat_eq, Matrix.det_mul]
    congr 1
    · change (renameL.toRingHom.mapMatrix (Matrix.of fun a c => hasseDeriv (D a) (φ c))).det = renameL UQ
      rw [← RingHom.map_det]; rfl
    · have hB_eq : B = renameR.toRingHom.mapMatrix (Matrix.of fun c b => hasseDeriv (E b) (ψ c)) := by
        ext c b; rfl
      rw [hB_eq, ← RingHom.map_det]; rfl
  have hVQ_ne : VQ ≠ 0 := by
    have : VQ = (Matrix.of fun b c : Fin r => hasseDeriv (E b) (ψ c)).transpose.det := rfl
    rw [this, Matrix.det_transpose]; exact hV_det
  have hW_ne : W ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hWQ_eq
    rcases mul_eq_zero.mp hWQ_eq.symm with hL | hR
    · exact hU_det (MvPolynomial.rename_injective _ (Fin.castSucc_injective n) (by rwa [map_zero]))
    · have hinj : Function.Injective (fun _ : Fin 1 => Fin.last n) := fun a b _ => Subsingleton.elim a b
      exact hVQ_ne (MvPolynomial.rename_injective _ hinj (by rwa [map_zero]))
  -- Clear denominators of `UQ` and `VQ` and apply `ufd_split_factor` to factor `W = renameL U * renameR V` in `ℤ`!
  have hclear : ∀ {s : ℕ} (F : MvPolynomial (Fin s) ℚ),
      ∃ (c : ℤ) (FZ : MvPolynomial (Fin s) ℤ), c ≠ 0 ∧
        MvPolynomial.map (Int.castRingHom ℚ) FZ = MvPolynomial.C (c : ℚ) * F := by
    intro s F
    let c : ℤ := ∏ e ∈ F.support, ((F.coeff e).den : ℤ)
    have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => by exact_mod_cast (F.coeff e).pos.ne'
    let FZ : MvPolynomial (Fin s) ℤ :=
      ∑ e ∈ F.support, MvPolynomial.monomial e
        ((F.coeff e).num * ∏ e' ∈ F.support.erase e, ((F.coeff e').den : ℤ))
    refine ⟨c, FZ, hc, ?_⟩
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [FZ, MvPolynomial.coeff_sum]
    have hterm : ∑ x ∈ F.support, (MvPolynomial.monomial x
        ((F.coeff x).num * ∏ x' ∈ F.support.erase x, ((F.coeff x').den : ℤ))).coeff e =
        if e ∈ F.support then (F.coeff e).num * ∏ e' ∈ F.support.erase e, ((F.coeff e').den : ℤ) else 0 := by
      simp [MvPolynomial.coeff_monomial]
    rw [hterm]
    split_ifs with he
    · have hc_eq : (c : ℚ) = ((F.coeff e).den : ℚ) * (∏ e' ∈ F.support.erase e, ((F.coeff e').den : ℚ)) := by
        simp only [c, Int.cast_prod, Int.cast_natCast]
        exact (Finset.mul_prod_erase F.support (fun x => ((F.coeff x).den : ℚ)) he).symm
      have hden_ne : ((F.coeff e).den : ℚ) ≠ 0 := by exact_mod_cast (F.coeff e).pos.ne'
      have hfe : ((F.coeff e).den : ℚ) * F.coeff e = ((F.coeff e).num : ℚ) := by
        calc ((F.coeff e).den : ℚ) * F.coeff e
            = ((F.coeff e).den : ℚ) * (((F.coeff e).num : ℚ) / ((F.coeff e).den : ℚ)) := by rw [Rat.num_div_den]
          _ = ((F.coeff e).num : ℚ) := mul_div_cancel₀ _ hden_ne
      simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hc_eq]
      rw [mul_assoc, mul_comm (∏ e' ∈ F.support.erase e, ((F.coeff e').den : ℚ)), ← mul_assoc, hfe]
    · rw [MvPolynomial.not_mem_support_iff.mp he, mul_zero, map_zero]
  obtain ⟨cU, UZ, hcU, hUZ⟩ := hclear UQ
  obtain ⟨cV, VZ, hcV, hVZ⟩ := hclear VQ
  have hsplitZ : MvPolynomial.C (cU * cV) * W = renameL UZ * renameR VZ := by
    have hmap_eq : MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.C (cU * cV) * W) =
        MvPolynomial.map (Int.castRingHom ℚ) (renameL UZ * renameR VZ) := by
      simp only [map_mul, MvPolynomial.map_C, hWQ_eq, renameL, renameR, MvPolynomial.map_rename,
        hUZ, hVZ, MvPolynomial.rename_C, Int.coe_castRingHom, Int.cast_mul, MvPolynomial.algebraMap_eq]
      ring
    ext a
    have ha := congr_arg (fun f : MvPolynomial (Fin (n + 1)) ℚ => f.coeff a) hmap_eq
    dsimp only at ha
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at ha
    exact Int.cast_injective ha
  -- Transfer `hsplitZ` to `Fin n ⊕ Fin 1` via `(splitEquiv n).symm` and apply `ufd_split_factor`!
  let W_sum : MvPolynomial (Fin n ⊕ Fin 1) ℤ := MvPolynomial.rename (splitEquiv n).symm W
  have hW_id : MvPolynomial.rename (splitEquiv n) W_sum = W := by
    dsimp only [W_sum]
    rw [MvPolynomial.rename_rename]
    have hcomp : ((splitEquiv n : Fin n ⊕ Fin 1 → Fin (n + 1)) ∘ (splitEquiv n).symm) = id :=
      funext (splitEquiv n).apply_symm_apply
    rw [hcomp, MvPolynomial.rename_id]
  have hsplit_sum : MvPolynomial.C (cU * cV) * W_sum =
      MvPolynomial.rename Sum.inl UZ * MvPolynomial.rename Sum.inr VZ := by
    apply MvPolynomial.rename_injective (splitEquiv n) (splitEquiv n).injective
    rw [map_mul (MvPolynomial.rename (splitEquiv n)), map_mul (MvPolynomial.rename (splitEquiv n)),
      MvPolynomial.rename_C, hW_id, ← renameL_eq UZ, ← renameR_eq VZ, hsplitZ]
  obtain ⟨U, V, hUV_sum⟩ := ufd_split_factor (mul_ne_zero hcU hcV) hsplit_sum
  have hW_eq : W = renameL U * renameR V := by
    have h1 := congr_arg (MvPolynomial.rename (splitEquiv n)) hUV_sum
    rw [hW_id, map_mul, ← renameL_eq U, ← renameR_eq V] at h1
    exact h1
  have hU_ne : U ≠ 0 := fun h => hW_ne (by rw [hW_eq, h, map_zero, zero_mul])
  have hV_ne : V ≠ 0 := fun h => hW_ne (by rw [hW_eq, h, map_zero, mul_zero])
  -- Degree bounds on `W`, hence on `U` and `V`.
  have hW_deg : ∀ j : Fin (n + 1), W.degreeOf j ≤ r * d j := by
    intro j
    change Wmat.det.degreeOf j ≤ r * d j
    rw [Matrix.det_apply]
    refine le_trans (degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_le_iff]; intro π _
    rw [Units.smul_def, zsmul_eq_mul]
    refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    have hC0 : ((↑(Equiv.Perm.sign π) : ℤ) : MvPolynomial (Fin (n + 1)) ℤ).degreeOf j = 0 := by
      have hEq : ((↑(Equiv.Perm.sign π) : ℤ) : MvPolynomial (Fin (n + 1)) ℤ) =
          MvPolynomial.C (↑(Equiv.Perm.sign π) : ℤ) := by simp
      rw [hEq, MvPolynomial.degreeOf_C]
    rw [hC0, zero_add]
    have hprod_deg : ∀ (s : Finset (Fin r)),
        (∏ a ∈ s, Wmat (π a) a).degreeOf j ≤ s.card * d j := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.card_empty, zero_mul]
        exact le_of_eq (by rw [← map_one MvPolynomial.C, MvPolynomial.degreeOf_C])
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_not_mem ha, Nat.succ_mul]
        refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
        have h1 : (Wmat (π a) a).degreeOf j ≤ d j :=
          le_trans (degreeOf_hasseDeriv_le _ P j) (hdeg j)
        omega
    simpa using hprod_deg Finset.univ
  have hU_deg : ∀ j : Fin n, U.degreeOf j ≤ r * d j.castSucc := fun j => by
    rw [← degreeOf_mul_split_castSucc hV_ne j, ← hW_eq]; exact hW_deg j.castSucc
  have hV_deg : V.degreeOf 0 ≤ r * d (Fin.last n) := by
    rw [← degreeOf_mul_split_last hU_ne, ← hW_eq]; exact hW_deg (Fin.last n)
  -- Sup-norm bound on `W`, hence on `U` and `V`: `supNormZ W ≤ (8^(∑ d) * supNormZ P)^r`.
  have hW_sup : supNormZ W ≤ (8 ^ (∑ j : Fin (n + 1), d j) * supNormZ P) ^ r := by
    change supNormZ Wmat.det ≤ _
    rw [Matrix.det_apply]
    refine le_trans (supNormZ_sum_le _ _) ?_
    have hterm_bd : ∀ π : Equiv.Perm (Fin r),
        supNormZ (Equiv.Perm.sign π • ∏ a : Fin r, Wmat (π a) a) ≤
        (4 ^ (∑ j : Fin (n + 1), d j) * supNormZ P) ^ r := by
      intro π
      have hsign : supNormZ (Equiv.Perm.sign π • ∏ a : Fin r, Wmat (π a) a) =
          supNormZ (∏ a : Fin r, Wmat (π a) a) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
        · simp
        · simp [supNormZ_neg]
      rw [hsign]
      have h1 := supNormZ_prod_le Finset.univ (fun a : Fin r => Wmat (π a) a) d
        (2 ^ (∑ j : Fin (n + 1), d j) * supNormZ P)
        (fun a _ j => le_trans (degreeOf_hasseDeriv_le _ P j) (hdeg j))
        (fun a _ => supNormZ_hasseDeriv_le _ P d hdeg)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      refine le_trans h1 (Nat.pow_le_pow_left ?_ r)
      have : 2 ^ (∑ j : Fin (n + 1), d j) * (2 ^ (∑ j : Fin (n + 1), d j) * supNormZ P) =
          4 ^ (∑ j : Fin (n + 1), d j) * supNormZ P := by
        rw [← mul_assoc, ← Nat.mul_pow]
      rw [this]
    calc ∑ π : Equiv.Perm (Fin r), supNormZ (Equiv.Perm.sign π • ∏ a : Fin r, Wmat (π a) a)
        ≤ ∑ _π : Equiv.Perm (Fin r), (4 ^ (∑ j : Fin (n + 1), d j) * supNormZ P) ^ r :=
          Finset.sum_le_sum fun π _ => hterm_bd π
      _ = Nat.factorial r * (4 ^ (∑ j : Fin (n + 1), d j) * supNormZ P) ^ r := by
          simp [Finset.sum_const, Fintype.card_perm]
      _ ≤ (2 ^ (∑ j : Fin (n + 1), d j)) ^ r * (4 ^ (∑ j : Fin (n + 1), d j) * supNormZ P) ^ r := by
          apply Nat.mul_le_mul_right
          have hfact : Nat.factorial r ≤ r ^ r := Nat.factorial_le_pow r
          have hr_pow : r ≤ 2 ^ (∑ j : Fin (n + 1), d j) := by
            calc r ≤ d (Fin.last n) + 1 := hr_le
              _ ≤ 2 ^ (d (Fin.last n)) := Nat.lt_two_pow_self
              _ ≤ 2 ^ (∑ j : Fin (n + 1), d j) :=
                  Nat.pow_le_pow_right (by norm_num)
                    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
          exact le_trans hfact (Nat.pow_le_pow_left hr_pow r)
      _ = (8 ^ (∑ j : Fin (n + 1), d j) * supNormZ P) ^ r := by
          rw [← Nat.mul_pow]; congr 1
          rw [← mul_assoc, ← Nat.mul_pow]
  have hU_sup : supNormZ U ≤ (8 ^ (∑ j : Fin (n + 1), d j) * supNormZ P) ^ r := by
    have hposV : 1 ≤ supNormZ V := supNormZ_pos_of_ne_zero hV_ne
    calc supNormZ U = supNormZ U * 1 := (mul_one _).symm
      _ ≤ supNormZ U * supNormZ V := Nat.mul_le_mul_left _ hposV
      _ = supNormZ W := by rw [hW_eq, supNormZ_mul_split]
      _ ≤ _ := hW_sup
  have hV_sup : supNormZ V ≤ (8 ^ (∑ j : Fin (n + 1), d j) * supNormZ P) ^ r := by
    have hposU : 1 ≤ supNormZ U := supNormZ_pos_of_ne_zero hU_ne
    calc supNormZ V = 1 * supNormZ V := (one_mul _).symm
      _ ≤ supNormZ U * supNormZ V := Nat.mul_le_mul_right _ hposU
      _ = supNormZ W := by rw [hW_eq, supNormZ_mul_split]
      _ ≤ _ := hW_sup
  -- Index lower bound on `W`: `HasIndexAtLeast W x (fun j => r * d j) (σ^2 / 4 - η)`!
  -- Notice `d` is decreasing!
  have hd_decr : ∀ i j : Fin (n + 1), i ≤ j → (d j : ℝ) ≤ (d i : ℝ) := by
    intro i j hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i.1 ≤ j.1 from hij)
    induction k generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ k ih =>
      let jprev : Fin (n + 1) := ⟨i.1 + k, by omega⟩
      have hjprev_val : jprev.1 = i.1 + k := rfl
      have h1 : (d j : ℝ) ≤ (d jprev : ℝ) := by
        have hrat := hratio jprev (by omega)
        have hω : rothOmega (n + 1) σ ≤ 1 := rothOmega_le_one (n + 1) hσ0 hσ1
        have hdiv : (d ⟨jprev.1 + 1, by omega⟩ : ℝ) / (d jprev : ℝ) ≤ 1 := le_trans hrat hω
        have hpos : (0 : ℝ) < (d jprev : ℝ) := by exact_mod_cast hd jprev
        have hjeq : (⟨jprev.1 + 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp [hjprev_val]; omega)
        rw [hjeq, div_le_one hpos] at hdiv
        exact hdiv
      exact le_trans h1 (ih jprev (show i.1 ≤ jprev.1 by simp [jprev]) (by simp [jprev]))
  let lastPrev : Fin (n + 1) := ⟨n - 1, by omega⟩
  let η : ℝ := 2 * (d (Fin.last n) : ℝ) / (d lastPrev : ℝ)
  have hη_le : η ≤ σ ^ 2 / 16 := by
    have hrat := hratio lastPrev (by simp [lastPrev]; omega)
    have hω : rothOmega (n + 1) σ ≤ σ ^ 2 / 32 := rothOmega_succ_le_left hn σ
    have hlast_eq : (⟨lastPrev.1 + 1, by simp [lastPrev]; omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp [lastPrev]; omega)
    rw [hlast_eq] at hrat
    have : (d (Fin.last n) : ℝ) / (d lastPrev : ℝ) ≤ σ ^ 2 / 32 := le_trans hrat hω
    simp only [η]; rw [mul_div_assoc]; linarith
  have hW_idx : HasIndexAtLeast W x d ((r : ℝ) * (σ ^ 2 / 4 - η)) := by
    change HasIndexAtLeast Wmat.det x d _
    rw [Matrix.det_apply]
    apply hasIndexAtLeast_sum; intro π _
    have hsign_idx : ∀ Q θ, HasIndexAtLeast Q x d θ →
        HasIndexAtLeast (Equiv.Perm.sign π • Q) x d θ := by
      intro Q θ hQ
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
      · simpa using hQ
      · simpa using hasIndexAtLeast_neg hQ
    apply hsign_idx
    have hprod_idx := hasIndexAtLeast_prod Finset.univ (fun a : Fin r => Wmat (π a) a) x d
      (fun a => max (0 : ℝ) (σ - ((a : ℕ) : ℝ) / (d (Fin.last n) : ℝ)) - η)
      (fun a _ => by
        have h1 := hasIndexAtLeast_hasseDeriv (pairExp (π a) a) hidx
        -- Bound `∑ j, pairExp (π a) a j / d j ≤ η + a / d_last`!
        have hpair_bd : ∑ j : Fin (n + 1), (pairExp (π a) a j : ℝ) / (d j : ℝ) ≤
            η + ((a : ℕ) : ℝ) / (d (Fin.last n) : ℝ) := by
          rw [Fin.sum_univ_castSucc]
          have hL_bd : ∑ j : Fin n, (pairExp (π a) a j.castSucc : ℝ) / (d j.castSucc : ℝ) ≤ η := by
            have hle_j : ∀ j : Fin n, (pairExp (π a) a j.castSucc : ℝ) / (d j.castSucc : ℝ) ≤
                ((D (π a) j : ℕ) : ℝ) / (d lastPrev : ℝ) := by
              intro j
              have hpe : pairExp (π a) a j.castSucc = D (π a) j := by
                simp only [pairExp, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective n)]
                rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨_, h⟩ => (Fin.castSucc_lt_last j).ne h.symm), add_zero]
              rw [hpe]
              have hpos : (0 : ℝ) < (d lastPrev : ℝ) := by exact_mod_cast hd lastPrev
              have hdj_ge : (d lastPrev : ℝ) ≤ (d j.castSucc : ℝ) :=
                hd_decr j.castSucc lastPrev (by show j.1 ≤ n - 1; omega)
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hdj_ge
            calc ∑ j : Fin n, (pairExp (π a) a j.castSucc : ℝ) / (d j.castSucc : ℝ)
                ≤ ∑ j : Fin n, ((D (π a) j : ℕ) : ℝ) / (d lastPrev : ℝ) :=
                  Finset.sum_le_sum fun j _ => hle_j j
              _ = ((∑ j : Fin n, D (π a) j : ℕ) : ℝ) / (d lastPrev : ℝ) := by
                  rw [← Finset.sum_div]; push_cast; rfl
              _ ≤ (r : ℝ) / (d lastPrev : ℝ) := by
                  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
                  have hsum_ord : ∑ j : Fin n, D (π a) j = (D (π a)).sum (fun _ v => v) :=
                    (Finsupp.sum_fintype (D (π a)) (fun _ v => v) (fun _ => rfl)).symm
                  have hle_r : ∑ j : Fin n, D (π a) j ≤ r := by
                    rw [hsum_ord]; exact le_trans (hD_ord (π a)) (Nat.le_of_lt (π a).2)
                  exact_mod_cast hle_r
              _ ≤ η := by
                  have h2d : (r : ℝ) ≤ 2 * (d (Fin.last n) : ℝ) := by
                    have : r ≤ 2 * d (Fin.last n) := by have := hd (Fin.last n); omega
                    exact_mod_cast this
                  simp only [η]
                  exact div_le_div_of_nonneg_right h2d (Nat.cast_nonneg _)
          have hR_bd : (pairExp (π a) a (Fin.last n) : ℝ) / (d (Fin.last n) : ℝ) ≤
              ((a : ℕ) : ℝ) / (d (Fin.last n) : ℝ) := by
            have hpe : pairExp (π a) a (Fin.last n) = E a 0 := by
              simp only [pairExp, Finsupp.add_apply]
              rw [Finsupp.mapDomain_notin_range _ _ (fun ⟨i, h⟩ => (Fin.castSucc_lt_last i).ne h), zero_add]
              have hinj : Function.Injective (fun _ : Fin 1 => Fin.last n) := fun u v _ => Subsingleton.elim u v
              exact Finsupp.mapDomain_apply hinj (E a) 0
            rw [hpe]
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            have hE_le : E a 0 ≤ a.1 := by
              have hsum : (E a).sum (fun _ v => v) = E a 0 := by
                rw [Finsupp.sum_fintype (E a) (fun _ v => v) (fun _ => rfl), Fin.sum_univ_one]
              rw [← hsum]; exact hE_ord a
            exact_mod_cast hE_le
          linarith
        by_cases hpos : 0 ≤ σ - ((a : ℕ) : ℝ) / (d (Fin.last n) : ℝ)
        · simp only [max_eq_right hpos]
          exact hasIndexAtLeast_mono (by linarith) h1
        · push_neg at hpos
          simp only [max_eq_left hpos.le]
          have hη0 : 0 ≤ η := by simp only [η]; positivity
          exact hasIndexAtLeast_of_nonpos _ _ _ (by linarith))
    apply hasIndexAtLeast_mono _ hprod_idx
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_ge := wronskian_index_sum_ge r (d (Fin.last n)) (hd (Fin.last n)) hr1 hr_le σ hσ0.le (by linarith)
    linarith
  -- Scale to degrees `r * d` and split `W = renameL U * renameR V`!
  have hW_idx_scaled : HasIndexAtLeast (renameL U * renameR V) x (fun j => r * d j) (σ ^ 2 / 4 - η) := by
    rw [← hW_eq]
    have h1 := hasIndexAtLeast_scale_deg hr1 hW_idx
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hsimp : (r : ℝ) * (σ ^ 2 / 4 - η) / (r : ℝ) = σ ^ 2 / 4 - η := mul_div_cancel_left₀ _ hr_ne
    rwa [hsimp] at h1
  obtain ⟨θU, θV, hidxU, hidxV, hθ_sum⟩ :=
    hasIndexAtLeast_split_disjoint hU_ne hV_ne x (fun j => r * d j) hU_deg hV_deg hW_idx_scaled
  -- Bound `θV ≤ σ^2 / 32` using `roth_lemma_base`!
  have hθV_le : θV ≤ σ ^ 2 / 32 := by
    obtain ⟨tV, htV_ge, htV_le⟩ := roth_lemma_base V hV_ne (r * d (Fin.last n))
      (Nat.mul_pos hr1 (hd (Fin.last n))) hV_deg (x (Fin.last n)) θV hidxV
    set Hlast := max (x (Fin.last n)).num.natAbs (x (Fin.last n)).den
    have hHlast_gt1 : (1 : ℝ) < (Hlast : ℝ) := by
      exact_mod_cast (by have := hH2 (Fin.last n); omega : 1 < Hlast)
    have hH_pos : (0 : ℝ) < (Hlast : ℝ) := lt_trans zero_lt_one hHlast_gt1
    have hsupV_le : (supNormZ V : ℝ) ≤
        (Hlast : ℝ) ^ (rothOmega (n + 1) σ * ((r * d (Fin.last n) : ℕ) : ℝ)) := by
      have h1 := hheight (Fin.last n)
      have h8_le : (8 : ℝ) ^ (∑ i : Fin (n + 1), d i) * (supNormZ P : ℝ) ≤
          (8 : ℝ) ^ ((n + 1) * ∑ i : Fin (n + 1), d i) * (supNormZ P : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
      have hbase : (8 : ℝ) ^ (∑ i : Fin (n + 1), d i) * (supNormZ P : ℝ) ≤
          (Hlast : ℝ) ^ (rothOmega (n + 1) σ * (d (Fin.last n) : ℝ)) := le_trans h8_le h1
      calc (supNormZ V : ℝ)
          ≤ ((8 : ℝ) ^ (∑ i : Fin (n + 1), d i) * (supNormZ P : ℝ)) ^ r := by exact_mod_cast hV_sup
        _ ≤ ((Hlast : ℝ) ^ (rothOmega (n + 1) σ * (d (Fin.last n) : ℝ))) ^ r :=
            pow_le_pow_left₀ (by positivity) hbase r
        _ = (Hlast : ℝ) ^ (rothOmega (n + 1) σ * ((r * d (Fin.last n) : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
            congr 1; push_cast; ring
    have htV_pow : (Hlast : ℝ) ^ (tV : ℝ) ≤
        (Hlast : ℝ) ^ (rothOmega (n + 1) σ * ((r * d (Fin.last n) : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
      exact le_trans (by exact_mod_cast htV_le) hsupV_le
    have htV_le_exp : (tV : ℝ) ≤ rothOmega (n + 1) σ * ((r * d (Fin.last n) : ℕ) : ℝ) :=
      (Real.rpow_le_rpow_left_iff hHlast_gt1).mp htV_pow
    have hrd_pos : (0 : ℝ) < ((r * d (Fin.last n) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hr1 (hd (Fin.last n))
    have hω_le : rothOmega (n + 1) σ ≤ σ ^ 2 / 32 := rothOmega_succ_le_left hn σ
    have h1 : θV * ((r * d (Fin.last n) : ℕ) : ℝ) ≤ (σ ^ 2 / 32) * ((r * d (Fin.last n) : ℕ) : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right hω_le hrd_pos.le
      linarith only [htV_ge, htV_le_exp, h2]
    exact le_of_mul_le_mul_right h1 hrd_pos
  -- Therefore `θU ≥ σ^2 / 8`! Apply the inductive hypothesis to `U` with `σ' = σ^2 / 8`!
  let σ' : ℝ := σ ^ 2 / 8
  have hσ'0 : 0 < σ' := by positivity
  have hσ'1 : σ' ≤ 1 / 2 := by
    have hsq : σ ^ 2 ≤ 1 / 4 := by nlinarith only [hσ0, hσ1]
    simp only [σ']; linarith only [hsq]
  have hθU_ge : σ' ≤ θU := by
    have hsq0 : 0 ≤ σ ^ 2 := sq_nonneg σ
    simp only [σ']; linarith only [hθ_sum, hη_le, hθV_le, hsq0]
  have hidxU' : HasIndexAtLeast U (fun j => x j.castSucc) (fun j => r * d j.castSucc) σ' :=
    hasIndexAtLeast_mono hθU_ge hidxU
  -- Verify the inductive hypotheses for `U`!
  have hU_ratio : ∀ j : Fin n, (h : j.1 + 1 < n) →
      ((r * d (⟨j.1 + 1, h⟩ : Fin n).castSucc : ℕ) : ℝ) / ((r * d j.castSucc : ℕ) : ℝ) ≤
      rothOmega n σ' := by
    intro j h
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hlt1 : j.castSucc.1 + 1 < n + 1 := show j.1 + 1 < n + 1 by omega
    have hcancel : ((r * d (⟨j.1 + 1, h⟩ : Fin n).castSucc : ℕ) : ℝ) / ((r * d j.castSucc : ℕ) : ℝ) =
        (d ⟨j.castSucc.1 + 1, hlt1⟩ : ℝ) / (d j.castSucc : ℝ) := by
      push_cast; rw [mul_div_mul_left _ _ hr_ne]
      congr 2
    rw [hcancel]
    exact le_trans (hratio j.castSucc hlt1) (rothOmega_succ_le_right hn σ)
  have hU_height : ∀ j : Fin n,
      ((8 : ℝ) ^ (n * ∑ i : Fin n, r * d i.castSucc)) * (supNormZ U : ℝ) ≤
      ((max (x j.castSucc).num.natAbs (x j.castSucc).den : ℕ) : ℝ) ^
        (rothOmega n σ' * ((r * d j.castSucc : ℕ) : ℝ)) := by
    intro j
    set Hj := max (x j.castSucc).num.natAbs (x j.castSucc).den
    have hHj_gt1 : (1 : ℝ) < (Hj : ℝ) := by exact_mod_cast (by have := hH2 j.castSucc; omega : 1 < Hj)
    have hHj_pos : (0 : ℝ) < (Hj : ℝ) := lt_trans zero_lt_one hHj_gt1
    have hsum_le : ∑ i : Fin n, d i.castSucc ≤ ∑ i : Fin (n + 1), d i := by
      rw [Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
    have hexp : n * ∑ i : Fin n, r * d i.castSucc ≤ (n * ∑ i : Fin (n + 1), d i) * r := by
      rw [← Finset.mul_sum]
      calc n * (r * ∑ i : Fin n, d i.castSucc)
          = (n * ∑ i : Fin n, d i.castSucc) * r := by ring
        _ ≤ (n * ∑ i : Fin (n + 1), d i) * r :=
            Nat.mul_le_mul_right r (Nat.mul_le_mul_left n hsum_le)
    calc ((8 : ℝ) ^ (n * ∑ i : Fin n, r * d i.castSucc)) * (supNormZ U : ℝ)
        ≤ ((8 : ℝ) ^ ((n * ∑ i : Fin (n + 1), d i) * r)) *
            ((8 : ℝ) ^ (∑ i : Fin (n + 1), d i) * (supNormZ P : ℝ)) ^ r := by
          apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hexp)
            (by exact_mod_cast hU_sup) (Nat.cast_nonneg _) (by positivity)
      _ = ((8 : ℝ) ^ ((n + 1) * ∑ i : Fin (n + 1), d i) * (supNormZ P : ℝ)) ^ r := by
          rw [pow_mul, ← mul_pow, ← mul_assoc, ← pow_add]
          congr 2; congr 1; ring
      _ ≤ ((Hj : ℝ) ^ (rothOmega (n + 1) σ * (d j.castSucc : ℝ))) ^ r :=
          pow_le_pow_left₀ (by positivity) (hheight j.castSucc) r
      _ = (Hj : ℝ) ^ (rothOmega (n + 1) σ * ((r * d j.castSucc : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hHj_pos.le]
          congr 1; push_cast; ring
      _ ≤ (Hj : ℝ) ^ (rothOmega n σ' * ((r * d j.castSucc : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hHj_gt1.le
          exact mul_le_mul_of_nonneg_right (rothOmega_succ_le_right hn σ) (Nat.cast_nonneg _)
  exact ih_roth σ' hσ'0 hσ'1 U hU_ne (fun j => r * d j.castSucc)
    (fun j => Nat.mul_pos hr1 (hd j.castSucc)) hU_deg (fun j => x j.castSucc)
    (fun j => hH2 j.castSucc) hU_ratio hU_height hidxU'


/-- **1D Roth's Lemma (`m` variables, 1955)**:
If `P ∈ ℤ[X_0, ..., X_{m-1}] \ {0}` has degrees `≤ d j` with rapidly decreasing `d j` and
large rational heights `H j = max |p_j| q_j ≥ 2`, then `¬ HasIndexAtLeast P x d σ`. -/
theorem roth_lemma_1d (m : ℕ) : 1 ≤ m →
    ∀ (σ : ℝ), 0 < σ → σ ≤ 1 / 2 →
    ∀ (P : MvPolynomial (Fin m) ℤ), P ≠ 0 →
    ∀ (d : Fin m → ℕ), (∀ j, 1 ≤ d j) → (∀ j, P.degreeOf j ≤ d j) →
    ∀ (x : Fin m → ℚ), (∀ j, 2 ≤ max (x j).num.natAbs (x j).den) →
    (∀ j : Fin m, (h : j.1 + 1 < m) →
      (d ⟨j.1 + 1, h⟩ : ℝ) / (d j : ℝ) ≤ rothOmega m σ) →
    (∀ j : Fin m,
      ((8 : ℝ) ^ (m * ∑ i : Fin m, d i)) * (supNormZ P : ℝ) ≤
        ((max (x j).num.natAbs (x j).den : ℕ) : ℝ) ^ (rothOmega m σ * (d j : ℝ))) →
    ¬ HasIndexAtLeast P x d σ := by
  induction m with
  | zero => intro hm; omega
  | succ m_prev ih_roth =>
    cases m_prev with
    | zero =>
      intro _ σ hσ0 _ P hP d hd hdeg x hH2 _ hheight hidx
      have hidx' : HasIndexAtLeast P (fun _ => x 0) (fun _ => d 0) σ := by
        intro k hk
        have hx : (fun _ : Fin 1 => x 0) = x := by ext j; fin_cases j; rfl
        have hd' : (fun _ : Fin 1 => d 0) = d := by ext j; fin_cases j; rfl
        rw [hx]
        apply hidx k
        rwa [hd'] at hk
      obtain ⟨t, ht_ge, ht_le⟩ := roth_lemma_base P hP (d 0) (hd 0) (hdeg 0) (x 0) σ hidx'
      set H0 := max (x 0).num.natAbs (x 0).den
      have hH0_gt1 : (1 : ℝ) < (H0 : ℝ) := by exact_mod_cast (by have := hH2 0; omega : 1 < H0)
      have h1 : (8 : ℝ) ^ (d 0) * (supNormZ P : ℝ) ≤ (H0 : ℝ) ^ ((σ / 2) * (d 0 : ℝ)) := by
        have h1' := hheight 0
        have hsum1 : ∑ i : Fin (0 + 1), d i = d 0 := Fin.sum_univ_one d
        rw [hsum1] at h1'
        simpa only [Nat.zero_add, one_mul, rothOmega, H0] using h1'
      have hsup_pos : (0 : ℝ) < (supNormZ P : ℝ) := by exact_mod_cast supNormZ_pos_of_ne_zero hP
      have h8_gt1 : (1 : ℝ) < (8 : ℝ) ^ (d 0) :=
        one_lt_pow₀ (by norm_num) (by have := hd 0; omega)
      have hsup_lt : (supNormZ P : ℝ) < (H0 : ℝ) ^ ((σ / 2) * (d 0 : ℝ)) := by
        have : (supNormZ P : ℝ) < (8 : ℝ) ^ (d 0) * (supNormZ P : ℝ) := lt_mul_of_one_lt_left hsup_pos h8_gt1
        linarith
      have hH_pow_le : (H0 : ℝ) ^ ((σ / 2) * (d 0 : ℝ)) ≤ (H0 : ℝ) ^ (t : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hH0_gt1.le
        have hd0_pos : (0 : ℝ) < (d 0 : ℝ) := by exact_mod_cast hd 0
        nlinarith
      have ht_leR : (H0 : ℝ) ^ (t : ℝ) ≤ (supNormZ P : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast ht_le
      linarith
    | succ m =>
      intro _ σ hσ0 hσ1 P hP d hd hdeg x hH2 hratio hheight hidx
      exact roth_lemma_step (m + 1) (by omega) (ih_roth (by omega))
        σ hσ0 hσ1 P hP d hd hdeg x hH2 hratio hheight hidx

end RothLemma

section TaylorAndRothTheorem

/-- **Multivariate Taylor Expansion** around `(α, ..., α)` for `Q : MvPolynomial (Fin m) ℝ`. -/
lemma mv_taylor_expand {m : ℕ} (Q : MvPolynomial (Fin m) ℝ) (d : Fin m → ℕ)
    (hdeg : ∀ j, Q.degreeOf j ≤ d j) (α : ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval x Q =
      ∑ k : (∀ j : Fin m, Fin (d j + 1)),
        MvPolynomial.eval (fun _ => α) (hasseDeriv (Finsupp.equivFunOnFinite.symm fun j => (k j : ℕ)) Q) *
        ∏ j : Fin m, (x j - α) ^ (k j : ℕ) := by
  classical
  let toExp : (∀ j : Fin m, Fin (d j + 1)) → (Fin m →₀ ℕ) :=
    fun k => Finsupp.equivFunOnFinite.symm fun j => (k j : ℕ)
  -- Express `Q` as a sum over its support, and prove term-by-term for each monomial `e ∈ Q.support`!
  rw [MvPolynomial.as_sum Q]
  simp only [map_sum, hasseDeriv_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e he
  have he_le : ∀ j : Fin m, e j ≤ d j := fun j =>
    le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun n => n j) he) (hdeg j)
  rw [MvPolynomial.eval_monomial]
  have hprod_x : e.prod (fun j n => x j ^ n) =
      ∏ j : Fin m, ∑ k : Fin (d j + 1),
        (if (k : ℕ) ≤ e j then ((e j).choose (k : ℕ) : ℝ) * α ^ (e j - (k : ℕ)) * (x j - α) ^ (k : ℕ) else 0) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    apply Finset.prod_congr rfl; intro j _
    rw [show x j = (x j - α) + α by ring, add_pow]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun k => (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range, Nat.lt_succ_iff]; exact (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hk
      have := he_le j
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp [hk]
    · intro k _; ring
  rw [hprod_x, Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [hasseDeriv_monomial]
  have hiff : toExp k ≤ e ↔ ∀ j : Fin m, (k j : ℕ) ≤ e j := by
    simp [Finsupp.le_def, toExp]
  by_cases hle : ∀ j : Fin m, (k j : ℕ) ≤ e j
  · rw [if_pos (hiff.mpr hle), MvPolynomial.eval_monomial]
    have hprod_if : ∏ j : Fin m,
        (if (k j : ℕ) ≤ e j then ((e j).choose (k j : ℕ) : ℝ) * α ^ (e j - (k j : ℕ)) * (x j - α) ^ (k j : ℕ) else 0) =
        (∏ j : Fin m, ((e j).choose (k j : ℕ) : ℝ)) *
        (∏ j : Fin m, α ^ (e j - (k j : ℕ))) *
        (∏ j : Fin m, (x j - α) ^ (k j : ℕ)) := by
      simp_rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _; rw [if_pos (hle j)]
    rw [hprod_if]
    have hch : ((∏ j ∈ (toExp k).support, (e j).choose (toExp k j) : ℕ) : ℝ) =
        ∏ j : Fin m, ((e j).choose (k j : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).trans
        (Finset.prod_congr rfl fun j _ => by simp [toExp])
      have h0 : toExp k j = 0 := Finsupp.not_mem_support_iff.mp hj
      simp [h0]
    have hpow : (e - toExp k).prod (fun _ n => α ^ n) = ∏ j : Fin m, α ^ (e j - (k j : ℕ)) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      apply Finset.prod_congr rfl; intro j _; simp [toExp]
    rw [hch, hpow]; ring
  · rw [if_neg (fun h => hle (hiff.mp h)), map_zero, zero_mul]
    push_neg at hle
    rcases hle with ⟨j₀, hj₀⟩
    have h0 : ∏ j : Fin m,
        (if (k j : ℕ) ≤ e j then ((e j).choose (k j : ℕ) : ℝ) * α ^ (e j - (k j : ℕ)) * (x j - α) ^ (k j : ℕ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [if_neg (by omega)])
    rw [h0, mul_zero]

/-- Finiteness of rationals with bounded height `max |num| den ≤ B`. -/
lemma finite_rat_height_le (B : ℕ) :
    {r : ℚ | max r.num.natAbs r.den ≤ B}.Finite := by
  have hsub : {r : ℚ | max r.num.natAbs r.den ≤ B} ⊆
      (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) ''
        ((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.range (B + 1)) : Set (ℤ × ℕ)) := by
    intro r hr
    refine ⟨(r.num, r.den), ?_, Rat.num_div_den r⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, Finset.mem_range]
    have h1 : r.num.natAbs ≤ B := le_trans (le_max_left _ _) hr
    have h2 : r.den ≤ B := le_trans (le_max_right _ _) hr
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hfin : ((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.range (B + 1)) : Set (ℤ × ℕ)).Finite :=
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet.prod (Finset.range (B + 1)).finite_toSet
  exact (hfin.image _).subset hsub

/-- Core contradiction step for `roth_theorem_alg_int`, with opaque parameters to avoid `isDefEq` unfolding. -/
private lemma roth_alg_int_exists_Pk0
    (α : ℝ) (g : Polynomial ℤ) (hg_monic : g.Monic) (hr : 1 ≤ g.natDegree)
    (hroot : Polynomial.aeval α g = 0)
    (m : ℕ) (hm1 : 1 ≤ m) (hm_pos : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100)
    (hmδ : (g.natDegree : ℝ) ≤ 2 * (m : ℝ) * δ ^ 2)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (ω : ℝ) (hω0 : 0 < ω) (hω_eq : ω = rothOmega m σ)
    (Cα : ℕ) (hCα_eq : Cα = 1 + ∑ s ∈ Finset.range g.natDegree, (g.coeff s).natAbs) (hCα1 : 1 ≤ Cα)
    (B_log : ℝ) (hB_pos : 0 < B_log)
    (hB_ge : (2 * (m : ℝ) / ω) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ))) ≤ B_log)
    (x' : Fin m → ℚ)
    (H : Fin m → ℕ) (hH_eq : ∀ j, H j = max (x' j).num.natAbs (x' j).den)
    (hH_ge2 : ∀ j : Fin m, 2 ≤ H j)
    (hH_gt1 : ∀ j : Fin m, (1 : ℝ) < (H j : ℝ))
    (hlogH_pos : ∀ j : Fin m, 0 < Real.log (H j : ℝ))
    (hlogH_grow : ∀ j : Fin m, (h : j.1 + 1 < m) →
      (2 / ω) * Real.log (H j : ℝ) ≤ Real.log (H ⟨j.1 + 1, h⟩ : ℝ))
    (hlogH_ge_B : ∀ j : Fin m, B_log ≤ Real.log (H j : ℝ))
    (D : ℝ) (hD_pos : 0 < D)
    (d : Fin m → ℕ) (hd1 : ∀ j : Fin m, 1 ≤ d j)
    (hd_log_le : ∀ j : Fin m, (d j : ℝ) * Real.log (H j : ℝ) ≤ D)
    (hd_log_ge : ∀ j : Fin m, (1 - δ) * D ≤ (d j : ℝ) * Real.log (H j : ℝ)) :
    ∃ (P : MvPolynomial (Fin m) ℤ) (k₀ : Fin m →₀ ℕ),
      (∀ j, P.degreeOf j ≤ d j) ∧
      supNormZ P ≤ (4 * Cα) ^ (∑ j : Fin m, d j) ∧
      (∀ k : Fin m →₀ ℕ, ∑ j : Fin m, (k j : ℝ) / (d j : ℝ) ≤ (m : ℝ) * (1 / 2 - δ) →
        MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv k P)) = 0) ∧
      ∑ j : Fin m, (k₀ j : ℝ) / (d j : ℝ) < σ ∧
      MvPolynomial.eval x' (MvPolynomial.map (Int.castRingHom ℚ) (hasseDeriv k₀ P)) ≠ 0 := by
  classical
  -- Auxiliary polynomial `P` from `exists_aux_poly`!
  obtain ⟨P, hP_ne, hP_deg, hP_sup, hP_van⟩ :=
    exists_aux_poly α g hg_monic hr hroot hm_pos d hd1 δ hδ0 hmδ
  -- Verify Roth's Lemma hypotheses for `P` at `x'`!
  have hsum_d_le : ((∑ i : Fin m, d i : ℕ) : ℝ) ≤ (m : ℝ) * D / B_log := by
    push_cast
    calc ∑ i : Fin m, (d i : ℝ)
        ≤ ∑ _i : Fin m, (D / B_log) := by
          apply Finset.sum_le_sum; intro i _
          have h1 : (d i : ℝ) * B_log ≤ D := by
            have := hlogH_ge_B i
            have := hd_log_le i
            nlinarith
          exact (le_div_iff₀ hB_pos).mpr h1
      _ = (m : ℝ) * D / B_log := by simp [Finset.sum_const, mul_div_assoc]
  have hratio : ∀ j : Fin m, (h : j.1 + 1 < m) →
      (d ⟨j.1 + 1, h⟩ : ℝ) / (d j : ℝ) ≤ ω := by
    intro j h
    have hdj_pos : (0 : ℝ) < (d j : ℝ) := by exact_mod_cast hd1 j
    rw [div_le_iff₀ hdj_pos]
    have h1 : (d ⟨j.1 + 1, h⟩ : ℝ) ≤ D / Real.log (H ⟨j.1 + 1, h⟩ : ℝ) :=
      (le_div_iff₀ (hlogH_pos _)).mpr (hd_log_le _)
    have h2 : (1 / 2) * D ≤ (d j : ℝ) * Real.log (H j : ℝ) := by
      have := hd_log_ge j; nlinarith
    have h3 := hlogH_grow j h
    have hpos1 := hlogH_pos j
    have hpos2 := hlogH_pos ⟨j.1 + 1, h⟩
    have hmul : (D / Real.log (H ⟨j.1 + 1, h⟩ : ℝ)) ≤ ω * (d j : ℝ) := by
      rw [div_le_iff₀ hpos2]
      have h4 : (2 / ω) * (Real.log (H j : ℝ) * (ω * (d j : ℝ))) ≤
          Real.log (H ⟨j.1 + 1, h⟩ : ℝ) * (ω * (d j : ℝ)) := by
        have h1' := mul_le_mul_of_nonneg_right h3 (mul_pos hω0 hdj_pos).le
        linarith
      have h5 : (2 / ω) * (Real.log (H j : ℝ) * (ω * (d j : ℝ))) = 2 * ((d j : ℝ) * Real.log (H j : ℝ)) := by
        field_simp [hω0.ne']; ring
      linarith
    exact le_trans h1 hmul
  have hheight : ∀ j : Fin m,
      ((8 : ℝ) ^ (m * ∑ i : Fin m, d i)) * (supNormZ P : ℝ) ≤
      (H j : ℝ) ^ (ω * (d j : ℝ)) := by
    intro j
    have hCα_pos : (0 : ℝ) < (Cα : ℝ) := by exact_mod_cast hCα1
    have hbase_pos : (0 : ℝ) < (8 : ℝ) ^ m * (4 * (Cα : ℝ)) := by positivity
    have hLHS_le : ((8 : ℝ) ^ (m * ∑ i : Fin m, d i)) * (supNormZ P : ℝ) ≤
        ((8 : ℝ) ^ m * (4 * (Cα : ℝ))) ^ (∑ i : Fin m, d i) := by
      have hsupR : (supNormZ P : ℝ) ≤ (4 * (Cα : ℝ)) ^ (∑ i : Fin m, d i) := by
        rw [hCα_eq]; exact_mod_cast hP_sup
      calc ((8 : ℝ) ^ (m * ∑ i : Fin m, d i)) * (supNormZ P : ℝ)
          ≤ ((8 : ℝ) ^ (m * ∑ i : Fin m, d i)) * (4 * (Cα : ℝ)) ^ (∑ i : Fin m, d i) :=
            mul_le_mul_of_nonneg_left hsupR (by positivity)
        _ = ((8 : ℝ) ^ m * (4 * (Cα : ℝ))) ^ (∑ i : Fin m, d i) := by
            rw [pow_mul, ← mul_pow]
    refine le_trans hLHS_le ?_
    rw [← Real.exp_log (pow_pos hbase_pos _), Real.log_pow,
      Real.rpow_def_of_pos (lt_trans zero_lt_one (hH_gt1 j))]
    apply Real.exp_le_exp.mpr
    have hlog_base_nn : 0 ≤ Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ))) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have h2 : (4 : ℝ) ≤ 4 * (Cα : ℝ) := by
        have : (1 : ℝ) ≤ (Cα : ℝ) := by exact_mod_cast hCα1
        linarith
      nlinarith
    have h1 : ((∑ i : Fin m, d i : ℕ) : ℝ) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ))) ≤ (ω / 2) * D := by
      calc ((∑ i : Fin m, d i : ℕ) : ℝ) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ)))
          ≤ ((m : ℝ) * D / B_log) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ))) :=
            mul_le_mul_of_nonneg_right hsum_d_le hlog_base_nn
        _ ≤ (ω / 2) * D := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
            have hmul : (m : ℝ) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ))) ≤ (ω / 2) * B_log := by
              have hle' := mul_le_mul_of_nonneg_left hB_ge (show 0 ≤ ω / 2 by positivity)
              have hcoef : (ω / 2) * (2 * (m : ℝ) / ω) = (m : ℝ) := by
                calc (ω / 2) * (2 * (m : ℝ) / ω) = (ω * ω⁻¹) * (m : ℝ) := by ring
                  _ = (m : ℝ) := by rw [mul_inv_cancel₀ hω0.ne', one_mul]
              have hsimp : (ω / 2) * ((2 * (m : ℝ) / ω) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ)))) =
                  (m : ℝ) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ))) := by
                rw [← mul_assoc, hcoef]
              linarith only [hle', hsimp]
            have hmulD := mul_le_mul_of_nonneg_left hmul hD_pos.le
            calc (m : ℝ) * D * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ)))
                = D * ((m : ℝ) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ)))) := by ring
              _ ≤ D * ((ω / 2) * B_log) := hmulD
              _ = (ω / 2) * D * B_log := by ring
    have h2 : (1 / 2) * D ≤ (d j : ℝ) * Real.log (H j : ℝ) := by
      have hge := hd_log_ge j
      have h12 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith only [hδ_le]
      have hmul := mul_le_mul_of_nonneg_right h12 hD_pos.le
      exact le_trans hmul hge
    have h3 : (ω / 2) * D ≤ Real.log (H j : ℝ) * (ω * (d j : ℝ)) := by
      calc (ω / 2) * D = ω * ((1 / 2) * D) := by ring
        _ ≤ ω * ((d j : ℝ) * Real.log (H j : ℝ)) := mul_le_mul_of_nonneg_left h2 hω0.le
        _ = Real.log (H j : ℝ) * (ω * (d j : ℝ)) := by ring
    exact le_trans h1 h3
  -- Apply 1D Roth's Lemma: `¬ HasIndexAtLeast P x' d σ`!
  have hnot_idx := roth_lemma_1d m hm1 σ hσ0 hσ1 P hP_ne d hd1 hP_deg x' (fun j => by rw [← hH_eq j]; exact hH_ge2 j) (fun j h => by rw [← hω_eq]; exact hratio j h) (fun j => by rw [← hH_eq j, ← hω_eq]; exact hheight j)
  unfold HasIndexAtLeast at hnot_idx
  push_neg at hnot_idx
  obtain ⟨k₀, hk₀_lt, hk₀_ne⟩ := hnot_idx
  exact ⟨P, k₀, hP_deg, by rwa [hCα_eq], hP_van, hk₀_lt, hk₀_ne⟩

private lemma roth_alg_int_lower
    (m : ℕ) (x' : Fin m → ℚ) (H : Fin m → ℕ)
    (hH_eq : ∀ j, H j = max (x' j).num.natAbs (x' j).den)
    (hH_gt1 : ∀ j : Fin m, (1 : ℝ) < (H j : ℝ))
    (D : ℝ) (d : Fin m → ℕ)
    (hd_log_le : ∀ j : Fin m, (d j : ℝ) * Real.log (H j : ℝ) ≤ D)
    (Q : MvPolynomial (Fin m) ℤ)
    (hQ_deg : ∀ j : Fin m, Q.degreeOf j ≤ d j)
    (hk₀_ne : MvPolynomial.eval x' (MvPolynomial.map (Int.castRingHom ℚ) Q) ≠ 0) :
    Real.exp (-(m : ℝ) * D) ≤
      |MvPolynomial.eval (fun j => (x' j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q)| := by
  classical
  -- Express `Q(x') * ∏ j, (x' j).den ^ d j` as a nonzero integer!
  let denProd : ℤ := ∏ j : Fin m, ((x' j).den : ℤ) ^ (d j)
  have hdenProd_pos : (0 : ℝ) < (denProd : ℝ) := by
    simp only [denProd, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
    exact Finset.prod_pos fun j _ => pow_pos (by exact_mod_cast (x' j).pos) _
  have hint_eq : ∃ z : ℤ,
      MvPolynomial.eval x' (MvPolynomial.map (Int.castRingHom ℚ) Q) * (denProd : ℚ) = (z : ℚ) := by
    -- Multiply each monomial `c * ∏ j, (p_j / q_j)^{e_j}` by `∏ j, q_j^{d_j}`!
    refine ⟨∑ e ∈ Q.support, Q.coeff e *
      ∏ j : Fin m, (x' j).num ^ (e j) * ((x' j).den : ℤ) ^ (d j - e j), ?_⟩
    conv_lhs => rw [MvPolynomial.as_sum Q]
    rw [map_sum, map_sum, Finset.sum_mul, Int.cast_sum]
    apply Finset.sum_congr rfl; intro e he
    have he_le : ∀ j : Fin m, e j ≤ d j := fun j =>
      le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun n => n j) he) (hQ_deg j)
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Int.coe_castRingHom,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [denProd, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl; intro j _
    have hq_ne : ((x' j).den : ℚ) ≠ 0 := by exact_mod_cast (x' j).pos.ne'
    have hxj : (x' j : ℚ) = ((x' j).num : ℚ) / ((x' j).den : ℚ) := (Rat.num_div_den (x' j)).symm
    conv_lhs => arg 1; rw [hxj]
    rw [div_pow]
    have hsplit : ((x' j).den : ℚ) ^ (d j) = ((x' j).den : ℚ) ^ (e j) * ((x' j).den : ℚ) ^ (d j - e j) := by
      rw [← pow_add, Nat.add_sub_of_le (he_le j)]
    rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hq_ne)]
  obtain ⟨z, hz⟩ := hint_eq
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz
    have hdenQ : (denProd : ℚ) ≠ 0 := by
      have : (0 : ℝ) < (denProd : ℝ) := hdenProd_pos
      exact_mod_cast (show (denProd : ℤ) ≠ 0 by
        intro h; rw [h, Int.cast_zero] at this; linarith)
    exact hk₀_ne ((mul_eq_zero.mp hz).resolve_right hdenQ)
  have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℕ) ≤ z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz_ne)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast this
  have heval_cast : MvPolynomial.eval (fun j => (x' j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q) =
      ((MvPolynomial.eval x' (MvPolynomial.map (Int.castRingHom ℚ) Q) : ℚ) : ℝ) := by
    clear hQ_deg hk₀_ne hz hz_ne hz_ge1
    induction Q using MvPolynomial.induction_on with
    | h_C c => simp
    | h_add p q hp hq => simp [hp, hq]
    | h_X p i hp => simp [hp]
  have hmul_eq : |MvPolynomial.eval (fun j => (x' j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q)| * (denProd : ℝ) =
      |(z : ℝ)| := by
    rw [heval_cast, ← abs_of_pos hdenProd_pos, ← abs_mul]
    have hcast : ((MvPolynomial.eval x' (MvPolynomial.map (Int.castRingHom ℚ) Q) : ℚ) : ℝ) * (denProd : ℝ) =
        (z : ℝ) := by
      have := congr_arg (Rat.cast : ℚ → ℝ) hz
      simpa using this
    rw [hcast]
  have hden_le_exp : (denProd : ℝ) ≤ Real.exp ((m : ℝ) * D) := by
    have h1 : (denProd : ℝ) ≤ ∏ j : Fin m, (H j : ℝ) ^ (d j) := by
      simp only [denProd, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by rw [hH_eq j]; exact_mod_cast le_max_right (x' j).num.natAbs (x' j).den) _
    refine le_trans h1 ?_
    have hprod_pos : (0 : ℝ) < ∏ j : Fin m, (H j : ℝ) ^ (d j) :=
      Finset.prod_pos fun j _ => pow_pos (lt_trans zero_lt_one (hH_gt1 j)) _
    have hlog_p : Real.log (∏ j : Fin m, (H j : ℝ) ^ (d j)) =
        ∑ j : Fin m, Real.log ((H j : ℝ) ^ (d j)) :=
      Real.log_prod Finset.univ (fun j : Fin m => (H j : ℝ) ^ (d j))
        (fun j _ => pow_ne_zero _ (lt_trans zero_lt_one (hH_gt1 j)).ne')
    rw [← Real.exp_log hprod_pos, hlog_p]
    apply Real.exp_le_exp.mpr
    calc ∑ j : Fin m, Real.log ((H j : ℝ) ^ (d j))
        = ∑ j : Fin m, (d j : ℝ) * Real.log (H j : ℝ) := by
          apply Finset.sum_congr rfl; intro j _; rw [Real.log_pow]
      _ ≤ ∑ _j : Fin m, D := Finset.sum_le_sum fun j _ => hd_log_le j
      _ = (m : ℝ) * D := by simp [Finset.sum_const]
  have h1 : (1 : ℝ) ≤ |MvPolynomial.eval (fun j => (x' j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q)| *
      Real.exp ((m : ℝ) * D) := by
    calc (1 : ℝ) ≤ |(z : ℝ)| := hz_ge1
      _ = |MvPolynomial.eval (fun j => (x' j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q)| * (denProd : ℝ) :=
          hmul_eq.symm
      _ ≤ |MvPolynomial.eval (fun j => (x' j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q)| * Real.exp ((m : ℝ) * D) :=
          mul_le_mul_of_nonneg_left hden_le_exp (abs_nonneg _)
  have hmul_neg := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(m : ℝ) * D)).le
  have hexp_cancel : Real.exp ((m : ℝ) * D) * Real.exp (-(m : ℝ) * D) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linarith [show |MvPolynomial.eval (fun j => (x' j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q)| *
      Real.exp ((m : ℝ) * D) * Real.exp (-(m : ℝ) * D) =
      |MvPolynomial.eval (fun j => (x' j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q)| by
    rw [mul_assoc, hexp_cancel, mul_one]]

private lemma roth_alg_int_term_bd
    (α ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (m : ℕ) (hm1 : 1 ≤ m) (hm_pos : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) (hδ_eq : δ = ε / 100)
    (σ : ℝ) (hσ_eq : σ = δ)
    (Cα : ℕ) (hCα1 : 1 ≤ Cα)
    (C1 : ℝ) (hC1_eq : C1 = 64 * (Cα : ℝ) * (|α| + 2)) (hC1_gt1 : 1 < C1)
    (x' : Fin m → ℚ) (H : Fin m → ℕ)
    (hH_gt1 : ∀ j : Fin m, (1 : ℝ) < (H j : ℝ))
    (D : ℝ) (hD_pos : 0 < D)
    (d : Fin m → ℕ) (hd1 : ∀ j : Fin m, 1 ≤ d j)
    (hd_log_ge : ∀ j : Fin m, (1 - δ) * D ≤ (d j : ℝ) * Real.log (H j : ℝ))
    (P : MvPolynomial (Fin m) ℤ) (k₀ : Fin m →₀ ℕ)
    (hP_deg : ∀ j, P.degreeOf j ≤ d j)
    (hP_sup : supNormZ P ≤ (4 * Cα) ^ (∑ j : Fin m, d j))
    (hP_van : ∀ k : Fin m →₀ ℕ, ∑ j : Fin m, (k j : ℝ) / (d j : ℝ) ≤ (m : ℝ) * (1 / 2 - δ) →
      MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv k P)) = 0)
    (hk₀_lt : ∑ j : Fin m, (k₀ j : ℝ) / (d j : ℝ) < σ)
    (happrox_H : ∀ j : Fin m, |(x' j : ℝ) - α| ≤ (H j : ℝ) ^ (-(2 + ε / 2)))
    (k : ∀ j : Fin m, Fin (d j + 1)) :
    |MvPolynomial.eval (fun _ => α)
        (hasseDeriv (Finsupp.equivFunOnFinite.symm fun j => (k j : ℕ))
          (MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv k₀ P))) *
      ∏ j : Fin m, ((x' j : ℝ) - α) ^ (k j : ℕ)| ≤
    (C1 / 2) ^ (∑ j : Fin m, d j) * Real.exp (-(1 + ε / 8) * (m : ℝ) * D) := by
  classical
  let Q : MvPolynomial (Fin m) ℤ := hasseDeriv k₀ P
  have hQ_deg : ∀ j : Fin m, Q.degreeOf j ≤ d j := fun j =>
    le_trans (degreeOf_hasseDeriv_le k₀ P j) (hP_deg j)
  let QR : MvPolynomial (Fin m) ℝ := MvPolynomial.map (Int.castRingHom ℝ) Q
  let toExp : (∀ j : Fin m, Fin (d j + 1)) → (Fin m →₀ ℕ) :=
    fun k => Finsupp.equivFunOnFinite.symm fun j => (k j : ℕ)
  change |MvPolynomial.eval (fun _ => α) (hasseDeriv (toExp k) QR) *
    ∏ j : Fin m, ((x' j : ℝ) - α) ^ (k j : ℕ)| ≤ _
  by_cases hlow : ∑ j : Fin m, ((k j : ℕ) : ℝ) / (d j : ℝ) < (m : ℝ) * (1 / 2 - 2 * δ)
  · have hvan : MvPolynomial.eval (fun _ => α) (hasseDeriv (toExp k) QR) = 0 := by
      have hmap : hasseDeriv (toExp k) QR =
          MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv (toExp k) Q) :=
        (hasseDeriv_map (Int.castRingHom ℝ) (toExp k) Q).symm
      rw [hmap, show hasseDeriv (toExp k) Q = hasseDeriv (toExp k) (hasseDeriv k₀ P) from rfl,
        hasseDeriv_comp, map_mul, map_mul]
      have hidx_sum : ∑ j : Fin m, ((toExp k + k₀) j : ℝ) / (d j : ℝ) ≤ (m : ℝ) * (1 / 2 - δ) := by
        have hsplit : ∑ j : Fin m, ((toExp k + k₀) j : ℝ) / (d j : ℝ) =
            (∑ j : Fin m, ((k j : ℕ) : ℝ) / (d j : ℝ)) + ∑ j : Fin m, (k₀ j : ℝ) / (d j : ℝ) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          simp only [toExp, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_toFun,
            Nat.cast_add, add_div]
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hk₀_δ : ∑ j : Fin m, (k₀ j : ℝ) / (d j : ℝ) < δ := by rwa [← hσ_eq]
        rw [hsplit]
        nlinarith only [hlow, hk₀_δ, hmR, hδ0]
      rw [hP_van (toExp k + k₀) hidx_sum, mul_zero]
    rw [hvan, zero_mul, abs_zero]
    have hC1_pos : 0 < C1 := lt_trans zero_lt_one hC1_gt1
    positivity
  · push_neg at hlow
    rw [abs_mul, Finset.abs_prod]
    have hderiv_bd : |MvPolynomial.eval (fun _ => α) (hasseDeriv (toExp k) QR)| ≤
        (C1 / 2) ^ (∑ j : Fin m, d j) := by
      have hmap : hasseDeriv (toExp k) QR =
          MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv (toExp k) Q) :=
        (hasseDeriv_map (Int.castRingHom ℝ) (toExp k) Q).symm
      rw [hmap]
      let R_poly : MvPolynomial (Fin m) ℤ := hasseDeriv (toExp k) Q
      have hR_deg : ∀ j : Fin m, R_poly.degreeOf j ≤ d j := fun j =>
        le_trans (degreeOf_hasseDeriv_le _ Q j) (hQ_deg j)
      have hR_sup : supNormZ R_poly ≤ 4 ^ (∑ j : Fin m, d j) * supNormZ P := by
        calc supNormZ R_poly ≤ 2 ^ (∑ j : Fin m, d j) * supNormZ Q :=
              supNormZ_hasseDeriv_le _ Q d hQ_deg
          _ ≤ 2 ^ (∑ j : Fin m, d j) * (2 ^ (∑ j : Fin m, d j) * supNormZ P) :=
              Nat.mul_le_mul_left _ (supNormZ_hasseDeriv_le _ P d hP_deg)
          _ = 4 ^ (∑ j : Fin m, d j) * supNormZ P := by
              rw [← mul_assoc, ← Nat.mul_pow]
      have hR_sup2 : (supNormZ R_poly : ℝ) ≤ (16 * (Cα : ℝ)) ^ (∑ j : Fin m, d j) := by
        have h1 : supNormZ R_poly ≤ (16 * Cα) ^ (∑ j : Fin m, d j) := by
          calc supNormZ R_poly ≤ 4 ^ (∑ j : Fin m, d j) * (4 * Cα) ^ (∑ j : Fin m, d j) :=
                le_trans hR_sup (Nat.mul_le_mul_left _ hP_sup)
            _ = (16 * Cα) ^ (∑ j : Fin m, d j) := by rw [← Nat.mul_pow]; ring_nf
        exact_mod_cast h1
      change |MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ) R_poly)| ≤ _
      rw [MvPolynomial.as_sum R_poly, map_sum, map_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hcard : (R_poly.support.card : ℝ) ≤ 2 ^ (∑ j : Fin m, d j) := by
        let box : Finset (Fin m →₀ ℕ) :=
          (Fintype.piFinset fun j : Fin m => Finset.range (d j + 1)).image
            (fun f => Finsupp.equivFunOnFinite.symm f)
        have hsub : R_poly.support ⊆ box := by
          intro e he
          rw [Finset.mem_image]
          refine ⟨fun j => e j, ?_, by ext j; simp⟩
          rw [Fintype.mem_piFinset]; intro j
          rw [Finset.mem_range, Nat.lt_succ_iff]
          exact le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun n => n j) he) (hR_deg j)
        have hnat : R_poly.support.card ≤ 2 ^ (∑ j : Fin m, d j) := by
          calc R_poly.support.card ≤ box.card := Finset.card_le_card hsub
            _ ≤ (Fintype.piFinset fun j : Fin m => Finset.range (d j + 1)).card := Finset.card_image_le
            _ = ∏ j : Fin m, (d j + 1) := by simp
            _ ≤ ∏ j : Fin m, 2 ^ (d j) := Finset.prod_le_prod' fun j _ => Nat.lt_two_pow_self
            _ = 2 ^ (∑ j : Fin m, d j) := by rw [Finset.prod_pow_eq_pow_sum]
        exact_mod_cast hnat
      calc ∑ e ∈ R_poly.support,
            |MvPolynomial.eval (fun _ : Fin m => α)
              (MvPolynomial.map (Int.castRingHom ℝ) (MvPolynomial.monomial e (R_poly.coeff e)))|
          ≤ ∑ _e ∈ R_poly.support, ((16 * (Cα : ℝ)) ^ (∑ j : Fin m, d j) * (|α| + 1) ^ (∑ j : Fin m, d j)) := by
            apply Finset.sum_le_sum; intro e he
            rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Int.coe_castRingHom, abs_mul]
            have hcoeff : |((R_poly.coeff e : ℤ) : ℝ)| ≤ (16 * (Cα : ℝ)) ^ (∑ j : Fin m, d j) := by
              have h1 : |((R_poly.coeff e : ℤ) : ℝ)| ≤ (supNormZ R_poly : ℝ) := by
                have hnat : (R_poly.coeff e).natAbs ≤ supNormZ R_poly := natAbs_coeff_le_supNormZ R_poly e
                rw [← Int.cast_abs, ← Int.natCast_natAbs]
                exact_mod_cast hnat
              exact le_trans h1 hR_sup2
            have hpow : |e.prod fun _ n => α ^ n| ≤ (|α| + 1) ^ (∑ j : Fin m, d j) := by
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Finset.abs_prod]
              calc ∏ j : Fin m, |α ^ (e j)|
                  = ∏ j : Fin m, |α| ^ (e j) := by
                    apply Finset.prod_congr rfl; intro j _; rw [abs_pow]
                _ ≤ ∏ j : Fin m, (|α| + 1) ^ (e j) :=
                    Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
                      pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
                _ ≤ ∏ j : Fin m, (|α| + 1) ^ (d j) :=
                    Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
                      pow_le_pow_right₀ (by linarith [abs_nonneg α])
                        (le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun n => n j) he) (hR_deg j))
                _ = (|α| + 1) ^ (∑ j : Fin m, d j) := by rw [Finset.prod_pow_eq_pow_sum]
            exact mul_le_mul hcoeff hpow (abs_nonneg _) (by positivity)
        _ = (R_poly.support.card : ℝ) * ((16 * (Cα : ℝ)) ^ (∑ j : Fin m, d j) * (|α| + 1) ^ (∑ j : Fin m, d j)) := by
            simp [Finset.sum_const]
        _ ≤ 2 ^ (∑ j : Fin m, d j) * ((16 * (Cα : ℝ)) ^ (∑ j : Fin m, d j) * (|α| + 1) ^ (∑ j : Fin m, d j)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ (C1 / 2) ^ (∑ j : Fin m, d j) := by
            rw [← mul_pow, ← mul_pow]
            apply pow_le_pow_left₀ (by positivity)
            have hCαR : (1 : ℝ) ≤ (Cα : ℝ) := by exact_mod_cast hCα1
            rw [hC1_eq]; nlinarith only [abs_nonneg α, hCαR]
    have hprod_bd : ∏ j : Fin m, |((x' j : ℝ) - α) ^ (k j : ℕ)| ≤
        Real.exp (-(1 + ε / 8) * (m : ℝ) * D) := by
      calc ∏ j : Fin m, |((x' j : ℝ) - α) ^ (k j : ℕ)|
          = ∏ j : Fin m, |(x' j : ℝ) - α| ^ (k j : ℕ) := by
            apply Finset.prod_congr rfl; intro j _; rw [abs_pow]
        _ ≤ ∏ j : Fin m, ((H j : ℝ) ^ (-(2 + ε / 2))) ^ (k j : ℕ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
              pow_le_pow_left₀ (abs_nonneg _) (happrox_H j) _
        _ = ∏ j : Fin m, Real.exp (-(2 + ε / 2) * ((k j : ℕ) : ℝ) * Real.log (H j : ℝ)) := by
            apply Finset.prod_congr rfl; intro j _
            rw [← Real.rpow_natCast, ← Real.rpow_mul (lt_trans zero_lt_one (hH_gt1 j)).le,
              Real.rpow_def_of_pos (lt_trans zero_lt_one (hH_gt1 j))]
            congr 1; ring
        _ = Real.exp (∑ j : Fin m, (-(2 + ε / 2) * ((k j : ℕ) : ℝ) * Real.log (H j : ℝ))) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (-(1 + ε / 8) * (m : ℝ) * D) := by
            apply Real.exp_le_exp.mpr
            have hsum_k : (1 - δ) * D * ((m : ℝ) * (1 / 2 - 2 * δ)) ≤
                ∑ j : Fin m, ((k j : ℕ) : ℝ) * Real.log (H j : ℝ) := by
              have h1δD : 0 ≤ (1 - δ) * D := mul_nonneg (by linarith only [hδ_le]) hD_pos.le
              calc (1 - δ) * D * ((m : ℝ) * (1 / 2 - 2 * δ))
                  ≤ (1 - δ) * D * (∑ j : Fin m, ((k j : ℕ) : ℝ) / (d j : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlow h1δD
                _ = ∑ j : Fin m, ((k j : ℕ) : ℝ) / (d j : ℝ) * ((1 - δ) * D) := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
                _ ≤ ∑ j : Fin m, ((k j : ℕ) : ℝ) / (d j : ℝ) * ((d j : ℝ) * Real.log (H j : ℝ)) :=
                    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd_log_ge j) (by positivity)
                _ = ∑ j : Fin m, ((k j : ℕ) : ℝ) * Real.log (H j : ℝ) := by
                    apply Finset.sum_congr rfl; intro j _
                    have hdj_ne : (d j : ℝ) ≠ 0 := by exact_mod_cast (show d j ≠ 0 by have := hd1 j; omega)
                    calc ((k j : ℕ) : ℝ) / (d j : ℝ) * ((d j : ℝ) * Real.log (H j : ℝ))
                        = ((k j : ℕ) : ℝ) * ((d j : ℝ)⁻¹ * (d j : ℝ)) * Real.log (H j : ℝ) := by ring
                      _ = ((k j : ℕ) : ℝ) * Real.log (H j : ℝ) := by rw [inv_mul_cancel₀ hdj_ne, mul_one]
            have hfactor : ∑ j : Fin m, (-(2 + ε / 2) * ((k j : ℕ) : ℝ) * Real.log (H j : ℝ)) =
                -(2 + ε / 2) * ∑ j : Fin m, ((k j : ℕ) : ℝ) * Real.log (H j : ℝ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            rw [hfactor]
            have hcoeff_ineq : 1 + ε / 8 ≤ (2 + ε / 2) * (1 - δ) * (1 / 2 - 2 * δ) := by
              rw [hδ_eq]
              have hsq : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
              have hcu : 0 ≤ ε ^ 3 := by positivity
              have hexp : (2 + ε / 2) * (1 - ε / 100) * (1 / 2 - 2 * (ε / 100)) =
                  1 + (1 / 5 : ℝ) * ε - (121 / 10000 : ℝ) * ε ^ 2 + (1 / 10000 : ℝ) * ε ^ 3 := by ring
              rw [hexp]; linarith only [hε0, hsq, hcu]
            have hmD_pos : 0 < (m : ℝ) * D := mul_pos (by exact_mod_cast hm_pos) hD_pos
            have hstep1 := mul_le_mul_of_nonneg_left hsum_k (show 0 ≤ 2 + ε / 2 by positivity)
            have hstep2 := mul_le_mul_of_nonneg_right hcoeff_ineq hmD_pos.le
            linarith only [hstep1, hstep2]
    exact mul_le_mul hderiv_bd hprod_bd (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)

private lemma roth_alg_int_upper
    (α : ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (m : ℕ) (hm1 : 1 ≤ m) (hm_pos : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) (hδ_eq : δ = ε / 100)
    (σ : ℝ) (hσ_eq : σ = δ)
    (Cα : ℕ) (hCα1 : 1 ≤ Cα)
    (C1 : ℝ) (hC1_eq : C1 = 64 * (Cα : ℝ) * (|α| + 2)) (hC1_gt1 : 1 < C1)
    (B_log : ℝ) (hB_pos : 0 < B_log)
    (hB_C1 : 32 * Real.log C1 / ε ≤ B_log)
    (hB3 : (8 / ε) * Real.log (|α| + 2) + Real.log (|α| + 2) + 2 ≤ B_log)
    (x' : Fin m → ℚ)
    (hxS : ∀ j : Fin m, |((x' j : ℝ) - α)| < ((x' j).den : ℝ) ^ (-(2 + ε)) ∧ 2 ≤ (x' j).den)
    (H : Fin m → ℕ) (hH_eq : ∀ j, H j = max (x' j).num.natAbs (x' j).den)
    (hH_gt1 : ∀ j : Fin m, (1 : ℝ) < (H j : ℝ))
    (hlogH_ge_B : ∀ j : Fin m, B_log ≤ Real.log (H j : ℝ))
    (D : ℝ) (hD_pos : 0 < D)
    (d : Fin m → ℕ) (hd1 : ∀ j : Fin m, 1 ≤ d j)
    (hd_log_le : ∀ j : Fin m, (d j : ℝ) * Real.log (H j : ℝ) ≤ D)
    (hd_log_ge : ∀ j : Fin m, (1 - δ) * D ≤ (d j : ℝ) * Real.log (H j : ℝ))
    (P : MvPolynomial (Fin m) ℤ) (k₀ : Fin m →₀ ℕ)
    (hP_deg : ∀ j, P.degreeOf j ≤ d j)
    (hP_sup : supNormZ P ≤ (4 * Cα) ^ (∑ j : Fin m, d j))
    (hP_van : ∀ k : Fin m →₀ ℕ, ∑ j : Fin m, (k j : ℝ) / (d j : ℝ) ≤ (m : ℝ) * (1 / 2 - δ) →
      MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv k P)) = 0)
    (hk₀_lt : ∑ j : Fin m, (k₀ j : ℝ) / (d j : ℝ) < σ) :
    |MvPolynomial.eval (fun j => (x' j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) (hasseDeriv k₀ P))| <
      Real.exp (-(m : ℝ) * D) := by
  classical
  have hsum_d_le : ((∑ i : Fin m, d i : ℕ) : ℝ) ≤ (m : ℝ) * D / B_log := by
    push_cast
    calc ∑ i : Fin m, (d i : ℝ)
        ≤ ∑ _i : Fin m, (D / B_log) := by
          apply Finset.sum_le_sum; intro i _
          have h1 : (d i : ℝ) * B_log ≤ D :=
            le_trans (mul_le_mul_of_nonneg_left (hlogH_ge_B i) (Nat.cast_nonneg _)) (hd_log_le i)
          exact (le_div_iff₀ hB_pos).mpr h1
      _ = (m : ℝ) * D / B_log := by simp [Finset.sum_const, mul_div_assoc]
  let Q : MvPolynomial (Fin m) ℤ := hasseDeriv k₀ P
  have hQ_deg : ∀ j : Fin m, Q.degreeOf j ≤ d j := fun j =>
    le_trans (degreeOf_hasseDeriv_le k₀ P j) (hP_deg j)
  let QR : MvPolynomial (Fin m) ℝ := MvPolynomial.map (Int.castRingHom ℝ) Q
  have hQR_deg : ∀ j : Fin m, QR.degreeOf j ≤ d j := fun j =>
    le_trans (degreeOf_map_le _ _ _) (hQ_deg j)
  rw [mv_taylor_expand QR d hQR_deg α (fun j => (x' j : ℝ))]
  -- Each rational `x' j ∈ S` satisfies `|x' j - α| ≤ (H j)^{-(2 + ε/2)}`!
  have happrox_H : ∀ j : Fin m, |(x' j : ℝ) - α| ≤ (H j : ℝ) ^ (-(2 + ε / 2)) := by
    intro j
    have hxS_j : |(x' j : ℝ) - α| < ((x' j).den : ℝ) ^ (-(2 + ε)) := (hxS j).1
    have hq_pos : (0 : ℝ) < ((x' j).den : ℝ) := by exact_mod_cast (x' j).pos
    have hq_ge2 : (2 : ℝ) ≤ ((x' j).den : ℝ) := by exact_mod_cast (hxS j).2
    have hH_le_q : (H j : ℝ) ≤ (|α| + 2) * ((x' j).den : ℝ) := by
      have hlt1 : |(x' j : ℝ) - α| < 1 := by
        refine lt_of_lt_of_le hxS_j ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hnum_le : ((x' j).num.natAbs : ℝ) ≤ (|α| + 1) * ((x' j).den : ℝ) := by
        have hr : (x' j : ℝ) = ((x' j).num : ℝ) / ((x' j).den : ℝ) := Rat.cast_def (x' j)
        have h1 : |(x' j : ℝ)| ≤ |α| + 1 := by
          have := abs_sub_abs_le_abs_sub (x' j : ℝ) α; linarith
        rw [hr, abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at h1
        rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h1
      have hmax : (H j : ℝ) = max ((x' j).num.natAbs : ℝ) ((x' j).den : ℝ) := by
        rw [hH_eq j]; simp [Nat.cast_max]
      rw [hmax]
      exact max_le (by nlinarith) (by nlinarith [abs_nonneg α])
    -- From `log H j ≥ B_log ≥ (8/ε) log(|α|+2) + log(|α|+2)`, we get `log q_j ≥ (8/ε) log(|α|+2)`,
    -- hence `H j ≤ q_j^{1 + ε/8}`!
    have hlog_q : (8 / ε) * Real.log (|α| + 2) ≤ Real.log ((x' j).den : ℝ) := by
      have h1 : Real.log (H j : ℝ) ≤ Real.log (|α| + 2) + Real.log ((x' j).den : ℝ) := by
        rw [← Real.log_mul (by positivity) hq_pos.ne']
        exact Real.log_le_log (lt_trans zero_lt_one (hH_gt1 j)) hH_le_q
      have h2 : (8 / ε) * Real.log (|α| + 2) + Real.log (|α| + 2) ≤ Real.log (H j : ℝ) := by
        have := hlogH_ge_B j
        linarith only [this, hB3]
      linarith only [h1, h2]
    have hlogH_le_q : Real.log (H j : ℝ) ≤ (1 + ε / 8) * Real.log ((x' j).den : ℝ) := by
      have h1 : Real.log (H j : ℝ) ≤ Real.log (|α| + 2) + Real.log ((x' j).den : ℝ) := by
        rw [← Real.log_mul (by positivity) hq_pos.ne']
        exact Real.log_le_log (lt_trans zero_lt_one (hH_gt1 j)) hH_le_q
      have h2 : Real.log (|α| + 2) ≤ (ε / 8) * Real.log ((x' j).den : ℝ) := by
        have hle' := mul_le_mul_of_nonneg_left hlog_q (show 0 ≤ ε / 8 by positivity)
        have hcoef : (ε / 8) * (8 / ε) = 1 := by
          calc (ε / 8) * (8 / ε) = ε * ε⁻¹ := by ring
            _ = 1 := mul_inv_cancel₀ hε0.ne'
        have hsimp : (ε / 8) * ((8 / ε) * Real.log (|α| + 2)) = Real.log (|α| + 2) := by
          rw [← mul_assoc, hcoef, one_mul]
        linarith only [hle', hsimp]
      linarith only [h1, h2]
    refine le_trans hxS_j.le ?_
    rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos (lt_trans zero_lt_one (hH_gt1 j))]
    apply Real.exp_le_exp.mpr
    have hcoef : (2 + ε / 2) * (1 + ε / 8) ≤ 2 + ε := by nlinarith only [hε0, hε1]
    have hlogq_pos : 0 ≤ Real.log ((x' j).den : ℝ) := Real.log_nonneg (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hlogH_le_q (show 0 ≤ 2 + ε / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcoef hlogq_pos
    linarith only [h1, h2]
  -- Now bound every term of the Taylor sum!
  let toExp : (∀ j : Fin m, Fin (d j + 1)) → (Fin m →₀ ℕ) :=
    fun k => Finsupp.equivFunOnFinite.symm fun j => (k j : ℕ)
  have hterm_bd : ∀ k : (∀ j : Fin m, Fin (d j + 1)),
      |MvPolynomial.eval (fun _ => α) (hasseDeriv (toExp k) QR) *
        ∏ j : Fin m, ((x' j : ℝ) - α) ^ (k j : ℕ)| ≤
      (C1 / 2) ^ (∑ j : Fin m, d j) * Real.exp (-(1 + ε / 8) * (m : ℝ) * D) :=
    fun k => roth_alg_int_term_bd α ε hε0 hε1 m hm1 hm_pos δ hδ0 hδ_le hδ_eq σ hσ_eq
      Cα hCα1 C1 hC1_eq hC1_gt1 x' H hH_gt1 D hD_pos d hd1 hd_log_ge P k₀ hP_deg hP_sup
      hP_van hk₀_lt happrox_H k
  have hbox_card : ((Finset.univ : Finset (∀ j : Fin m, Fin (d j + 1))).card : ℝ) ≤
      2 ^ (∑ j : Fin m, d j) := by
    have hnat : (Finset.univ : Finset (∀ j : Fin m, Fin (d j + 1))).card ≤ 2 ^ (∑ j : Fin m, d j) := by
      simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
      calc ∏ j : Fin m, (d j + 1) ≤ ∏ j : Fin m, 2 ^ (d j) :=
            Finset.prod_le_prod' fun j _ => Nat.lt_two_pow_self
        _ = 2 ^ (∑ j : Fin m, d j) := by rw [Finset.prod_pow_eq_pow_sum]
    exact_mod_cast hnat
  have hsum_bd : |∑ k : (∀ j : Fin m, Fin (d j + 1)),
        MvPolynomial.eval (fun _ => α) (hasseDeriv (toExp k) QR) *
          ∏ j : Fin m, ((x' j : ℝ) - α) ^ (k j : ℕ)| ≤
      C1 ^ (∑ j : Fin m, d j) * Real.exp (-(1 + ε / 8) * (m : ℝ) * D) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ k : (∀ j : Fin m, Fin (d j + 1)),
          |MvPolynomial.eval (fun _ => α) (hasseDeriv (toExp k) QR) *
            ∏ j : Fin m, ((x' j : ℝ) - α) ^ (k j : ℕ)|
        ≤ ∑ _k : (∀ j : Fin m, Fin (d j + 1)),
            ((C1 / 2) ^ (∑ j : Fin m, d j) * Real.exp (-(1 + ε / 8) * (m : ℝ) * D)) :=
          Finset.sum_le_sum fun k _ => hterm_bd k
      _ = ((Finset.univ : Finset (∀ j : Fin m, Fin (d j + 1))).card : ℝ) *
            ((C1 / 2) ^ (∑ j : Fin m, d j) * Real.exp (-(1 + ε / 8) * (m : ℝ) * D)) := by
          simp [Finset.sum_const]
      _ ≤ 2 ^ (∑ j : Fin m, d j) *
            ((C1 / 2) ^ (∑ j : Fin m, d j) * Real.exp (-(1 + ε / 8) * (m : ℝ) * D)) :=
          mul_le_mul_of_nonneg_right hbox_card (by positivity)
      _ = C1 ^ (∑ j : Fin m, d j) * Real.exp (-(1 + ε / 8) * (m : ℝ) * D) := by
          rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num)]
  refine lt_of_le_of_lt hsum_bd ?_
  have hC1_pos : 0 < C1 := lt_trans zero_lt_one hC1_gt1
  rw [← Real.exp_log (pow_pos hC1_pos _), Real.log_pow, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  have hlogC1_pos : 0 < Real.log C1 := Real.log_pos hC1_gt1
  have hmD_pos : 0 < (m : ℝ) * D := mul_pos (by exact_mod_cast hm_pos) hD_pos
  have h1 : ((∑ j : Fin m, d j : ℕ) : ℝ) * Real.log C1 ≤ (ε / 32) * ((m : ℝ) * D) := by
    calc ((∑ j : Fin m, d j : ℕ) : ℝ) * Real.log C1
        ≤ ((m : ℝ) * D / B_log) * Real.log C1 := mul_le_mul_of_nonneg_right hsum_d_le hlogC1_pos.le
      _ ≤ (ε / 32) * ((m : ℝ) * D) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
          have h2 : Real.log C1 ≤ (ε / 32) * B_log := by
            have hle' := mul_le_mul_of_nonneg_left hB_C1 (show 0 ≤ ε / 32 by positivity)
            have hc : (ε / 32) * (32 / ε) = 1 := by
              calc (ε / 32) * (32 / ε) = ε * ε⁻¹ := by ring
                _ = 1 := mul_inv_cancel₀ hε0.ne'
            have hsimp : (ε / 32) * (32 * Real.log C1 / ε) = Real.log C1 := by
              calc (ε / 32) * (32 * Real.log C1 / ε) = ((ε / 32) * (32 / ε)) * Real.log C1 := by ring
                _ = Real.log C1 := by rw [hc, one_mul]
            linarith only [hle', hsimp]
          have h3 := mul_le_mul_of_nonneg_left h2 hmD_pos.le
          calc (m : ℝ) * D * Real.log C1 ≤ (m : ℝ) * D * ((ε / 32) * B_log) := h3
            _ = (ε / 32) * ((m : ℝ) * D) * B_log := by ring
  have h4 : (ε / 32) * ((m : ℝ) * D) + -(1 + ε / 8) * (m : ℝ) * D < -(m : ℝ) * D := by
    nlinarith only [hε0, hmD_pos]
  linarith only [h1, h4]

private lemma roth_alg_int_contradiction
    (α : ℝ) (g : Polynomial ℤ) (hg_monic : g.Monic) (hr : 1 ≤ g.natDegree)
    (hroot : Polynomial.aeval α g = 0)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (m : ℕ) (hm1 : 1 ≤ m) (hm_pos : 0 < m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) (hδ_eq : δ = ε / 100)
    (hmδ : (g.natDegree : ℝ) ≤ 2 * (m : ℝ) * δ ^ 2)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hσ_eq : σ = δ)
    (ω : ℝ) (hω0 : 0 < ω) (hω_eq : ω = rothOmega m σ)
    (Cα : ℕ) (hCα_eq : Cα = 1 + ∑ s ∈ Finset.range g.natDegree, (g.coeff s).natAbs) (hCα1 : 1 ≤ Cα)
    (C1 : ℝ) (hC1_eq : C1 = 64 * (Cα : ℝ) * (|α| + 2)) (hC1_gt1 : 1 < C1)
    (B_log : ℝ) (hB_pos : 0 < B_log)
    (hB_C1 : 32 * Real.log C1 / ε ≤ B_log)
    (hB_ge : (2 * (m : ℝ) / ω) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ))) ≤ B_log)
    (hB3 : (8 / ε) * Real.log (|α| + 2) + Real.log (|α| + 2) + 2 ≤ B_log)
    (x' : Fin m → ℚ)
    (hxS : ∀ j : Fin m, |((x' j : ℝ) - α)| < ((x' j).den : ℝ) ^ (-(2 + ε)) ∧ 2 ≤ (x' j).den)
    (H : Fin m → ℕ) (hH_eq : ∀ j, H j = max (x' j).num.natAbs (x' j).den)
    (hH_ge2 : ∀ j : Fin m, 2 ≤ H j)
    (hH_gt1 : ∀ j : Fin m, (1 : ℝ) < (H j : ℝ))
    (hlogH_pos : ∀ j : Fin m, 0 < Real.log (H j : ℝ))
    (hlogH_grow : ∀ j : Fin m, (h : j.1 + 1 < m) →
      (2 / ω) * Real.log (H j : ℝ) ≤ Real.log (H ⟨j.1 + 1, h⟩ : ℝ))
    (hlogH_ge_B : ∀ j : Fin m, B_log ≤ Real.log (H j : ℝ))
    (D : ℝ) (hD_pos : 0 < D)
    (d : Fin m → ℕ) (hd1 : ∀ j : Fin m, 1 ≤ d j)
    (hd_log_le : ∀ j : Fin m, (d j : ℝ) * Real.log (H j : ℝ) ≤ D)
    (hd_log_ge : ∀ j : Fin m, (1 - δ) * D ≤ (d j : ℝ) * Real.log (H j : ℝ)) :
    False := by
  classical
  obtain ⟨P, k₀, hP_deg, hP_sup, hP_van, hk₀_lt, hk₀_ne⟩ :=
    roth_alg_int_exists_Pk0 α g hg_monic hr hroot m hm1 hm_pos δ hδ0 hδ_le hmδ
      σ hσ0 hσ1 ω hω0 hω_eq Cα hCα_eq hCα1 B_log hB_pos hB_ge x' H hH_eq hH_ge2 hH_gt1
      hlogH_pos hlogH_grow hlogH_ge_B D hD_pos d hd1 hd_log_le hd_log_ge
  have hQ_lower := roth_alg_int_lower m x' H hH_eq hH_gt1 D d hd_log_le (hasseDeriv k₀ P)
    (fun j => le_trans (degreeOf_hasseDeriv_le k₀ P j) (hP_deg j)) hk₀_ne
  have hQ_upper := roth_alg_int_upper α ε hε0 hε1 m hm1 hm_pos δ hδ0 hδ_le hδ_eq σ hσ_eq
    Cα hCα1 C1 hC1_eq hC1_gt1 B_log hB_pos hB_C1 hB3 x' hxS H hH_eq hH_gt1 hlogH_ge_B
    D hD_pos d hd1 hd_log_le hd_log_ge P k₀ hP_deg hP_sup hP_van hk₀_lt
  linarith only [hQ_lower, hQ_upper]

private theorem roth_theorem_alg_int (α : ℝ) (g : Polynomial ℤ) (hg_monic : g.Monic)
    (hr : 1 ≤ g.natDegree) (hroot : Polynomial.aeval α g = 0)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    {r : ℚ | |((r : ℝ) - α)| < ((r.den : ℕ) : ℝ) ^ (-(2 + ε))}.Finite := by
  classical
  set S : Set ℚ := {r : ℚ | |((r : ℝ) - α)| < ((r.den : ℕ) : ℝ) ^ (-(2 + ε))}
  by_contra hinf
  have hS_inf : S.Infinite := hinf
  -- Fix parameters `δ`, `m`, `σ`, `ω`.
  let δ : ℝ := ε / 100
  have hδ0 : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 100 := by simp only [δ]; linarith
  have hm_ex : ∃ m : ℕ, 1 ≤ m ∧ (g.natDegree : ℝ) ≤ 2 * (m : ℝ) * δ ^ 2 := by
    refine ⟨Nat.ceil ((g.natDegree : ℝ) / (2 * δ ^ 2)) + 1, by omega, ?_⟩
    have h1 : (g.natDegree : ℝ) / (2 * δ ^ 2) ≤ ((Nat.ceil ((g.natDegree : ℝ) / (2 * δ ^ 2)) + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil ((g.natDegree : ℝ) / (2 * δ ^ 2))
      push_cast; linarith
    have hpos : 0 < 2 * δ ^ 2 := by positivity
    have := (div_le_iff₀ hpos).mp h1
    linarith
  obtain ⟨m, hm1, hmδ⟩ := hm_ex
  have hm_pos : 0 < m := by omega
  let σ : ℝ := δ
  have hσ0 : 0 < σ := hδ0
  have hσ1 : σ ≤ 1 / 2 := by simp only [σ]; linarith
  let ω : ℝ := rothOmega m σ
  have hω0 : 0 < ω := rothOmega_pos m hσ0
  set Cα : ℕ := 1 + ∑ s ∈ Finset.range g.natDegree, (g.coeff s).natAbs
  have hCα1 : 1 ≤ Cα := Nat.le_add_right 1 _
  -- Combined Taylor prefactor base `C1`:
  let C1 : ℝ := 64 * (Cα : ℝ) * (|α| + 2)
  have hC1_gt1 : 1 < C1 := by
    have : (1 : ℝ) ≤ (Cα : ℝ) := by exact_mod_cast hCα1
    have : (0 : ℝ) ≤ |α| := abs_nonneg α
    simp only [C1]; nlinarith
  -- Choose a huge threshold `B0 : ℝ` for `H(x_0)`!
  let B_log : ℝ :=
    max (max 4 (32 * Real.log C1 / ε))
      (max ((2 * (m : ℝ) / ω) * Real.log ((8 : ℝ) ^ m * (4 * (Cα : ℝ))))
        ((8 / ε) * Real.log (|α| + 2) + Real.log (|α| + 2) + 2))
  -- Helper: given any `B : ℝ`, there exists `r ∈ S` with `2 ≤ r.den` and `B ≤ log H(r)`.
  have hex_big : ∀ B : ℝ, ∃ r ∈ S, 2 ≤ r.den ∧ B ≤ Real.log ((max r.num.natAbs r.den : ℕ) : ℝ) := by
    intro B
    let N : ℕ := max (Nat.ceil (Real.exp (max B 2))) (Nat.ceil (|α| + 2)) + 2
    have hdiff : (S \ {r : ℚ | max r.num.natAbs r.den ≤ N}).Nonempty :=
      (hS_inf.diff (finite_rat_height_le N)).nonempty
    obtain ⟨r, hrS, hr_big⟩ := hdiff
    simp only [Set.mem_setOf_eq, not_le] at hr_big
    have hden_ge2 : 2 ≤ r.den := by
      by_contra hlt
      have hden1 : r.den = 1 := by have := r.pos; omega
      have hlt1 : |(r : ℝ) - α| < 1 := by
        have h1 : |(r : ℝ) - α| < ((r.den : ℕ) : ℝ) ^ (-(2 + ε)) := hrS
        simpa [hden1] using h1
      have hnum_bd : (r.num.natAbs : ℝ) ≤ |α| + 1 := by
        have hr_eq : (r : ℝ) = (r.num : ℝ) := by
          rw [← Rat.num_div_den r, hden1]; simp
        rw [hr_eq] at hlt1
        have h1 : |(r.num : ℝ)| ≤ |α| + 1 := by
          have := abs_sub_abs_le_abs_sub (r.num : ℝ) α; linarith
        simpa [← Int.cast_abs, ← Int.natCast_natAbs] using h1
      have hN_ge : |α| + 2 ≤ (N : ℝ) := by
        have h1 : |α| + 2 ≤ (Nat.ceil (|α| + 2) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil (|α| + 2) ≤ N := by omega
        linarith [show (Nat.ceil (|α| + 2) : ℝ) ≤ (N : ℝ) by exact_mod_cast h2]
      have hlt_num : (N : ℝ) < (r.num.natAbs : ℝ) := by
        have : N < r.num.natAbs := by
          have : N < max r.num.natAbs r.den := hr_big
          rw [hden1] at this; omega
        exact_mod_cast this
      linarith
    have hlog_ge : B ≤ Real.log ((max r.num.natAbs r.den : ℕ) : ℝ) := by
      have hexp_le : Real.exp B ≤ ((max r.num.natAbs r.den : ℕ) : ℝ) := by
        have h1 : Real.exp B ≤ Real.exp (max B 2) := Real.exp_le_exp.mpr (le_max_left _ _)
        have h2 : Real.exp (max B 2) ≤ (Nat.ceil (Real.exp (max B 2)) : ℝ) := Nat.le_ceil _
        have h3 : Nat.ceil (Real.exp (max B 2)) ≤ max r.num.natAbs r.den := by omega
        linarith [show (Nat.ceil (Real.exp (max B 2)) : ℝ) ≤ ((max r.num.natAbs r.den : ℕ) : ℝ) by
          exact_mod_cast h3]
      calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
        _ ≤ Real.log ((max r.num.natAbs r.den : ℕ) : ℝ) :=
            Real.log_le_log (Real.exp_pos B) hexp_le
    exact ⟨r, hrS, hden_ge2, hlog_ge⟩
  -- Construct a sequence `x : Fin m → ℚ` with rapidly growing heights `H j = max |x j.num| (x j.den)`.
  have hex_seq : ∀ k : ℕ, ∃ y : Fin (k + 1) → ℚ,
      (∀ j, y j ∈ S ∧ 2 ≤ (y j).den) ∧
      B_log ≤ Real.log ((max (y 0).num.natAbs (y 0).den : ℕ) : ℝ) ∧
      (∀ j : Fin (k + 1), (h : j.1 + 1 < k + 1) →
        (2 / ω) * Real.log ((max (y j).num.natAbs (y j).den : ℕ) : ℝ) ≤
        Real.log ((max (y ⟨j.1 + 1, h⟩).num.natAbs (y ⟨j.1 + 1, h⟩).den : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨r, hrS, hden, hlog⟩ := hex_big B_log
      exact ⟨fun _ => r, fun _ => ⟨hrS, hden⟩, hlog, fun j h => by omega⟩
    | succ k ih =>
      obtain ⟨y, hyS, hy0, hy_grow⟩ := ih
      let Bnext : ℝ := max B_log ((2 / ω) * Real.log ((max (y (Fin.last k)).num.natAbs (y (Fin.last k)).den : ℕ) : ℝ))
      obtain ⟨r, hrS, hden, hlog⟩ := hex_big Bnext
      let y' : Fin (k + 2) → ℚ := fun j => if h : j.1 < k + 1 then y ⟨j.1, h⟩ else r
      refine ⟨y', ?_, ?_, ?_⟩
      · intro j
        dsimp only [y']
        split_ifs with h
        · exact hyS ⟨j.1, h⟩
        · exact ⟨hrS, hden⟩
      · have h0 : y' 0 = y 0 := by
          simp only [y', Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]; rfl
        rwa [h0]
      · intro j hj
        by_cases hlast : j.1 = k
        · have h1 : y' j = y (Fin.last k) := by
            dsimp only [y']
            rw [dif_pos (by omega)]
            congr 1; exact Fin.ext hlast
          have h2 : y' ⟨j.1 + 1, hj⟩ = r := by
            dsimp only [y']
            rw [dif_neg (by omega)]
          rw [h1, h2]
          exact le_trans (le_max_right _ _) hlog
        · have hj_lt : j.1 < k := by omega
          have h1 : y' j = y ⟨j.1, by omega⟩ := by
            dsimp only [y']; rw [dif_pos (by omega)]
          have h2 : y' ⟨j.1 + 1, hj⟩ = y ⟨j.1 + 1, by omega⟩ := by
            dsimp only [y']; rw [dif_pos (by omega)]
          rw [h1, h2]
          exact hy_grow ⟨j.1, by omega⟩ (by show j.1 + 1 < k + 1; omega)
  obtain ⟨x, hxS, hx0_log, hx_grow⟩ := hex_seq (m - 1)
  have hm_eq : m - 1 + 1 = m := by omega
  let x' : Fin m → ℚ := fun j => x (j.cast hm_eq.symm)
  let H : Fin m → ℕ := fun j => max (x' j).num.natAbs (x' j).den
  have hH_ge2 : ∀ j : Fin m, 2 ≤ H j := fun j => le_trans (hxS _).2 (le_max_right _ _)
  have hH_gt1 : ∀ j : Fin m, (1 : ℝ) < (H j : ℝ) := fun j => by
    exact_mod_cast (by have := hH_ge2 j; omega : 1 < H j)
  have hlogH_pos : ∀ j : Fin m, 0 < Real.log (H j : ℝ) := fun j => Real.log_pos (hH_gt1 j)
  have hlogH_grow : ∀ j : Fin m, (h : j.1 + 1 < m) →
      (2 / ω) * Real.log (H j : ℝ) ≤ Real.log (H ⟨j.1 + 1, h⟩ : ℝ) := by
    intro j h
    have hlt : (j.cast hm_eq.symm).1 + 1 < m - 1 + 1 := by simp; omega
    simpa [H, x'] using hx_grow (j.cast hm_eq.symm) hlt
  have hω_le1 : ω ≤ 1 := rothOmega_le_one m hσ0 hσ1
  have hlogH_mono : ∀ i j : Fin m, i ≤ j → Real.log (H i : ℝ) ≤ Real.log (H j : ℝ) := by
    intro i j hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i.1 ≤ j.1 from hij)
    induction k generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ k ih =>
      let jprev : Fin m := ⟨i.1 + k, by omega⟩
      have hjprev_val : jprev.1 = i.1 + k := rfl
      have h1 := hlogH_grow jprev (by omega)
      have hjeq : (⟨jprev.1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by simp [hjprev_val]; omega)
      rw [hjeq] at h1
      have h2 : (1 : ℝ) ≤ 2 / ω := by rw [le_div_iff₀ hω0]; linarith
      have h3 : Real.log (H jprev : ℝ) ≤ Real.log (H j : ℝ) := by
        have := hlogH_pos jprev; nlinarith
      exact le_trans (ih jprev (show i.1 ≤ jprev.1 by simp [jprev]) (by simp [jprev])) h3
  have hlogH0 : B_log ≤ Real.log (H ⟨0, hm_pos⟩ : ℝ) := by
    have h0 : H ⟨0, hm_pos⟩ = max (x 0).num.natAbs (x 0).den := by
      simp only [H, x']
      congr 2
    rw [h0]; exact hx0_log
  have hlogH_ge_B : ∀ j : Fin m, B_log ≤ Real.log (H j : ℝ) := fun j =>
    le_trans hlogH0 (hlogH_mono ⟨0, hm_pos⟩ j (Nat.zero_le _))
  -- Choose `D := (2 / δ) * log H_{last}` and degrees `d j := ⌊D / log H j⌋`!
  let jLast : Fin m := ⟨m - 1, by omega⟩
  let D : ℝ := (2 / δ) * Real.log (H jLast : ℝ)
  have hD_pos : 0 < D := mul_pos (by positivity) (hlogH_pos jLast)
  let d : Fin m → ℕ := fun j => Nat.floor (D / Real.log (H j : ℝ))
  have hd_ge_invδ : ∀ j : Fin m, 1 / δ ≤ (d j : ℝ) := by
    intro j
    have h1 : 2 / δ ≤ D / Real.log (H j : ℝ) := by
      rw [div_le_div_iff₀ hδ0 (hlogH_pos j)]
      simp only [D]
      have hle : Real.log (H j : ℝ) ≤ Real.log (H jLast : ℝ) :=
        hlogH_mono j jLast (by show j.1 ≤ m - 1; omega)
      have hpos : (0 : ℝ) < 2 / δ := by positivity
      have : (2 / δ) * Real.log (H j : ℝ) ≤ (2 / δ) * Real.log (H jLast : ℝ) :=
        mul_le_mul_of_nonneg_left hle hpos.le
      field_simp [hδ0.ne'] at this ⊢; linarith
    have hfl : D / Real.log (H j : ℝ) - 1 < (d j : ℝ) := by
      linarith [Nat.lt_floor_add_one (D / Real.log (H j : ℝ))]
    have hinv : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have h2δ : 2 / δ = 1 / δ + 1 / δ := by ring
    linarith
  have hd1 : ∀ j : Fin m, 1 ≤ d j := fun j => by
    have h1 := hd_ge_invδ j
    have hinv : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have : (1 : ℝ) ≤ (d j : ℝ) := le_trans hinv h1
    exact_mod_cast this
  have hd_log_le : ∀ j : Fin m, (d j : ℝ) * Real.log (H j : ℝ) ≤ D := fun j => by
    have h1 : (d j : ℝ) ≤ D / Real.log (H j : ℝ) := Nat.floor_le (by positivity)
    exact (le_div_iff₀ (hlogH_pos j)).mp h1
  have hd_log_ge : ∀ j : Fin m, (1 - δ) * D ≤ (d j : ℝ) * Real.log (H j : ℝ) := fun j => by
    have hfl : D / Real.log (H j : ℝ) - 1 ≤ (d j : ℝ) := by
      linarith [Nat.lt_floor_add_one (D / Real.log (H j : ℝ))]
    have hmul : D - Real.log (H j : ℝ) ≤ (d j : ℝ) * Real.log (H j : ℝ) := by
      have := mul_le_mul_of_nonneg_right hfl (hlogH_pos j).le
      rwa [sub_mul, div_mul_cancel₀ _ (hlogH_pos j).ne', one_mul] at this
    have hlog_le : Real.log (H j : ℝ) ≤ δ * D := by
      have h1 : Real.log (H j : ℝ) ≤ Real.log (H jLast : ℝ) :=
        hlogH_mono j jLast (by show j.1 ≤ m - 1; omega)
      simp only [D]
      have : δ * ((2 / δ) * Real.log (H jLast : ℝ)) = 2 * Real.log (H jLast : ℝ) := by
        field_simp [hδ0.ne']
      rw [this]; linarith [hlogH_pos jLast]
    linarith
  exact roth_alg_int_contradiction α g hg_monic hr hroot ε hε0 hε1 m hm1 hm_pos δ hδ0 hδ_le rfl hmδ
    σ hσ0 hσ1 rfl ω hω0 rfl Cα rfl hCα1 C1 rfl hC1_gt1 B_log
    (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 4 _) (le_max_left _ _)))
    (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
    x' (fun j => hxS (j.cast hm_eq.symm)) H (fun _ => rfl) hH_ge2 hH_gt1 hlogH_pos hlogH_grow
    hlogH_ge_B D hD_pos d hd1 hd_log_le hd_log_ge

/-- **Roth's Theorem (1955) for any real algebraic number `α ∈ ℝ`** (irrational or rational!).
For any `α : ℝ` with `IsAlgebraic ℚ α` and any `ε > 0`, the set of rationals `r : ℚ` with
`0 < |r - α| < (r.den : ℝ)^(-(2 + ε))` is FINITE! -/
theorem roth_theorem_real (α : ℝ) (halg : IsAlgebraic ℚ α) (ε : ℝ) (hε : 0 < ε) :
    {r : ℚ | 0 < |((r : ℝ) - α)| ∧ |((r : ℝ) - α)| < ((r.den : ℕ) : ℝ) ^ (-(2 + ε))}.Finite := by
  classical
  -- Step 1: Reduce `ε` to `ε' := min ε 1`.
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  refine Set.Finite.subset (s := {r : ℚ | 0 < |((r : ℝ) - α)| ∧ |((r : ℝ) - α)| < ((r.den : ℕ) : ℝ) ^ (-(2 + ε'))}) ?_ ?_
  · -- Step 2: Obtain nonzero `p₀ ∈ ℤ[X]` with `aeval α p₀ = 0` and `p₀.natDegree ≥ 1`.
    rcases halg with ⟨p, hp_ne, hp_root⟩
    -- Clear denominators of `p : Polynomial ℚ` to get an opaque `p₀ : Polynomial ℤ`!
    have hex_p0 : ∃ p₀ : Polynomial ℤ, p₀ ≠ 0 ∧ Polynomial.aeval α p₀ = 0 ∧ 1 ≤ p₀.natDegree := by
      let denomP : ℤ := ∏ i ∈ p.support, ((p.coeff i).den : ℤ)
      have hdenomP_ne : denomP ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (p.coeff i).pos.ne'
      let p₀ : Polynomial ℤ :=
        ∑ i ∈ p.support, Polynomial.monomial i
          ((p.coeff i).num * ∏ j ∈ p.support.erase i, ((p.coeff j).den : ℤ))
      have hp₀_map : p₀.map (Int.castRingHom ℚ) = Polynomial.C (denomP : ℚ) * p := by
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
        simp only [p₀, Polynomial.finset_sum_coeff]
        have hterm : ∑ k ∈ p.support, (Polynomial.monomial k
            ((p.coeff k).num * ∏ j ∈ p.support.erase k, ((p.coeff j).den : ℤ))).coeff i =
            if i ∈ p.support then (p.coeff i).num * ∏ j ∈ p.support.erase i, ((p.coeff j).den : ℤ) else 0 := by
          simp [Polynomial.coeff_monomial]
        rw [hterm]
        split_ifs with hi
        · have hden_eq : (denomP : ℚ) = ((p.coeff i).den : ℚ) * ∏ j ∈ p.support.erase i, ((p.coeff j).den : ℚ) := by
            simp only [denomP, Int.cast_prod, Int.cast_natCast]
            exact (Finset.mul_prod_erase p.support (fun k => ((p.coeff k).den : ℚ)) hi).symm
          have hqi : ((p.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (p.coeff i).pos.ne'
          have hmul : ((p.coeff i).den : ℚ) * p.coeff i = ((p.coeff i).num : ℚ) := by
            calc ((p.coeff i).den : ℚ) * p.coeff i
                = ((p.coeff i).den : ℚ) * (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ)) := by rw [Rat.num_div_den]
              _ = ((p.coeff i).num : ℚ) := mul_div_cancel₀ _ hqi
          simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hden_eq]
          rw [mul_assoc, mul_comm (∏ j ∈ p.support.erase i, ((p.coeff j).den : ℚ)), ← mul_assoc, hmul]
        · rw [Polynomial.not_mem_support_iff.mp hi, mul_zero, map_zero]
      have hp₀_ne : p₀ ≠ 0 := by
        intro h0
        rw [h0, Polynomial.map_zero] at hp₀_map
        have hC_ne : Polynomial.C (denomP : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by exact_mod_cast hdenomP_ne)
        exact hp_ne ((mul_eq_zero.mp hp₀_map.symm).resolve_left hC_ne)
      have hp₀_root : Polynomial.aeval α p₀ = 0 := by
        have h1 : Polynomial.aeval α (p₀.map (Int.castRingHom ℚ)) = Polynomial.aeval α p₀ := by
          change Polynomial.aeval α (p₀.map (algebraMap ℤ ℚ)) = Polynomial.aeval α p₀
          rw [Polynomial.aeval_map_algebraMap]
        rw [← h1, hp₀_map, map_mul, hp_root, mul_zero]
      have hp₀_deg : 1 ≤ p₀.natDegree := by
        by_contra hlt
        have h0 : p₀.natDegree = 0 := by omega
        have hc0 : p₀.coeff 0 = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hp₀_root
          simpa [Polynomial.aeval_C] using hp₀_root
        exact hp₀_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero])
      exact ⟨p₀, hp₀_ne, hp₀_root, hp₀_deg⟩
    obtain ⟨p₀, hp₀_ne, hp₀_root, hp₀_deg⟩ := hex_p0
    -- Scale `α` by `c₀ := p₀.leadingCoeff ≠ 0` so `α' := c₀ * α` is an algebraic integer!
    let c₀ : ℤ := p₀.leadingCoeff
    have hc₀_ne : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne
    let d₀ : ℕ := p₀.natDegree
    let g : Polynomial ℤ :=
      Polynomial.X ^ d₀ + ∑ i ∈ Finset.range d₀, Polynomial.C (p₀.coeff i * c₀ ^ (d₀ - 1 - i)) * Polynomial.X ^ i
    have hsum_natDeg : (∑ i ∈ Finset.range d₀, Polynomial.C (p₀.coeff i * c₀ ^ (d₀ - 1 - i)) * Polynomial.X ^ i).natDegree < d₀ := by
      have hle : (∑ i ∈ Finset.range d₀, Polynomial.C (p₀.coeff i * c₀ ^ (d₀ - 1 - i)) * Polynomial.X ^ i).natDegree ≤ d₀ - 1 := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i hi => ?_⟩
        exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (p₀.coeff i * c₀ ^ (d₀ - 1 - i)) i)
          (by have := Finset.mem_range.mp hi; omega)
      omega
    have hg_monic : g.Monic := by
      have hsum_deg : (∑ i ∈ Finset.range d₀, Polynomial.C (p₀.coeff i * c₀ ^ (d₀ - 1 - i)) * Polynomial.X ^ i).degree <
          (Polynomial.X ^ d₀ : Polynomial ℤ).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hsum_natDeg)
      exact (Polynomial.monic_X_pow d₀).add_of_left hsum_deg
    have hg_deg : g.natDegree = d₀ := by
      have hX_deg : (Polynomial.X ^ d₀ : Polynomial ℤ).natDegree = d₀ := Polynomial.natDegree_X_pow d₀
      change (Polynomial.X ^ d₀ + ∑ i ∈ Finset.range d₀, Polynomial.C (p₀.coeff i * c₀ ^ (d₀ - 1 - i)) * Polynomial.X ^ i).natDegree = d₀
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hX_deg]
    have hg_root : Polynomial.aeval ((c₀ : ℝ) * α) g = 0 := by
      have h1 : Polynomial.aeval ((c₀ : ℝ) * α) g = (c₀ : ℝ) ^ (d₀ - 1) * Polynomial.aeval α p₀ := by
        have hLHS : Polynomial.aeval ((c₀ : ℝ) * α) g =
            ((c₀ : ℝ) * α) ^ d₀ + ∑ i ∈ Finset.range d₀, ((p₀.coeff i : ℝ) * (c₀ : ℝ) ^ (d₀ - 1 - i)) * ((c₀ : ℝ) * α) ^ i := by
          simp only [g, map_add, map_pow, Polynomial.aeval_X, map_sum]
          congr 1; apply Finset.sum_congr rfl; intro i _
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, eq_intCast, Int.cast_mul, Int.cast_pow]
        have hRHS : (c₀ : ℝ) ^ (d₀ - 1) * Polynomial.aeval α p₀ =
            (c₀ : ℝ) ^ (d₀ - 1) * ((p₀.coeff d₀ : ℝ) * α ^ d₀) +
            ∑ i ∈ Finset.range d₀, (c₀ : ℝ) ^ (d₀ - 1) * ((p₀.coeff i : ℝ) * α ^ i) := by
          rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum, add_comm]
          congr 1
          · rw [Algebra.smul_def, eq_intCast]
          · apply Finset.sum_congr rfl; intro i _; rw [Algebra.smul_def, eq_intCast]
        rw [hLHS, hRHS]
        congr 1
        · have hlc : p₀.coeff d₀ = c₀ := rfl
          rw [hlc, mul_pow]
          have hpow : (c₀ : ℝ) ^ (d₀ - 1) * (c₀ : ℝ) = (c₀ : ℝ) ^ d₀ := by
            rw [← pow_succ]; congr 1; omega
          calc (c₀ : ℝ) ^ d₀ * α ^ d₀ = ((c₀ : ℝ) ^ (d₀ - 1) * (c₀ : ℝ)) * α ^ d₀ := by rw [hpow]
            _ = (c₀ : ℝ) ^ (d₀ - 1) * ((c₀ : ℝ) * α ^ d₀) := by ring
        · apply Finset.sum_congr rfl; intro i hi
          have hi_lt : i < d₀ := Finset.mem_range.mp hi
          rw [mul_pow]
          have hpow : (c₀ : ℝ) ^ (d₀ - 1 - i) * (c₀ : ℝ) ^ i = (c₀ : ℝ) ^ (d₀ - 1) := by
            rw [← pow_add]; congr 1; omega
          calc ((p₀.coeff i : ℝ) * (c₀ : ℝ) ^ (d₀ - 1 - i)) * ((c₀ : ℝ) ^ i * α ^ i)
              = (p₀.coeff i : ℝ) * ((c₀ : ℝ) ^ (d₀ - 1 - i) * (c₀ : ℝ) ^ i) * α ^ i := by ring
            _ = (c₀ : ℝ) ^ (d₀ - 1) * ((p₀.coeff i : ℝ) * α ^ i) := by rw [hpow]; ring
      rw [h1, hp₀_root, mul_zero]
    -- Apply `roth_theorem_alg_int` to `α' := c₀ * α` with exponent `ε' / 2`!
    have hfin' := roth_theorem_alg_int ((c₀ : ℝ) * α) g hg_monic (by omega) hg_root
      (ε' / 2) (by positivity) (by linarith)
    -- Split into small `r.den` (finite!) and large `r.den` (injects into the finite set for `α'`!).
    let B : ℕ := Nat.ceil (|(c₀ : ℝ)| ^ (2 / ε')) + Nat.ceil (|α| + 2) + 2
    let S_large : Set ℚ :=
      (fun r : ℚ => (c₀ : ℚ) * r) ⁻¹'
        {r' : ℚ | |((r' : ℝ) - (c₀ : ℝ) * α)| < ((r'.den : ℕ) : ℝ) ^ (-(2 + ε' / 2))}
    have hfin_large : S_large.Finite :=
      hfin'.preimage (Set.injOn_of_injective (mul_right_injective₀ (by exact_mod_cast hc₀_ne)))
    refine ((finite_rat_height_le (B * (Nat.ceil (|α| + 2) + 2))).union hfin_large).subset ?_
    intro r ⟨_, hr_lt⟩
    by_cases hq_le : r.den ≤ B
    · left
      have hlt1 : |(r : ℝ) - α| < 1 := by
        refine lt_of_lt_of_le hr_lt ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast r.pos) (by linarith)
      have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
      have hnum_le : (r.num.natAbs : ℝ) ≤ (|α| + 1) * (r.den : ℝ) := by
        have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
        have h1 : |(r : ℝ)| ≤ |α| + 1 := by have := abs_sub_abs_le_abs_sub (r : ℝ) α; linarith
        rw [hr_eq, abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at h1
        rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h1
      have h1 : r.num.natAbs ≤ B * (Nat.ceil (|α| + 2) + 2) := by
        have h2 : (r.num.natAbs : ℝ) ≤ (B : ℝ) * ((Nat.ceil (|α| + 2) + 2 : ℕ) : ℝ) := by
          have hqR : (r.den : ℝ) ≤ (B : ℝ) := by exact_mod_cast hq_le
          have hceil : |α| + 1 ≤ ((Nat.ceil (|α| + 2) + 2 : ℕ) : ℝ) := by
            have := Nat.le_ceil (|α| + 2); push_cast; linarith
          nlinarith
        exact_mod_cast h2
      have h2 : r.den ≤ B * (Nat.ceil (|α| + 2) + 2) :=
        le_trans hq_le (Nat.le_mul_of_pos_right B (by omega))
      exact max_le h1 h2
    · right
      push_neg at hq_le
      simp only [S_large, Set.mem_preimage, Set.mem_setOf_eq]
      let r' : ℚ := (c₀ : ℚ) * r
      have hr'_eq : (r' : ℝ) - (c₀ : ℝ) * α = (c₀ : ℝ) * ((r : ℝ) - α) := by
        simp only [r', Rat.cast_mul, Rat.cast_intCast]; ring
      rw [hr'_eq, abs_mul]
      have hc0_pos : (0 : ℝ) < |(c₀ : ℝ)| := abs_pos.mpr (by exact_mod_cast hc₀_ne)
      have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
      have hc0_le_q : |(c₀ : ℝ)| ≤ (r.den : ℝ) ^ (ε' / 2) := by
        have hB1 : |(c₀ : ℝ)| ^ (2 / ε') ≤ (r.den : ℝ) := by
          have h1 : |(c₀ : ℝ)| ^ (2 / ε') ≤ (Nat.ceil (|(c₀ : ℝ)| ^ (2 / ε')) : ℝ) := Nat.le_ceil _
          have h2 : Nat.ceil (|(c₀ : ℝ)| ^ (2 / ε')) ≤ r.den := by omega
          linarith [show (Nat.ceil (|(c₀ : ℝ)| ^ (2 / ε')) : ℝ) ≤ (r.den : ℝ) by exact_mod_cast h2]
        calc |(c₀ : ℝ)| = (|(c₀ : ℝ)| ^ (2 / ε')) ^ (ε' / 2) := by
              rw [← Real.rpow_mul hc0_pos.le, show (2 / ε') * (ε' / 2) = 1 by field_simp [hε'0.ne'],
                Real.rpow_one]
          _ ≤ (r.den : ℝ) ^ (ε' / 2) := Real.rpow_le_rpow (by positivity) hB1 (by positivity)
      -- Show `r'.den ≤ r.den`!
      have hr'_den_le : r'.den ≤ r.den := by
        have h1 : (r' : ℚ) = ((c₀ * r.num : ℤ) : ℚ) / (r.den : ℚ) := by
          calc (r' : ℚ) = (c₀ : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by simp only [r']; rw [Rat.num_div_den]
            _ = ((c₀ * r.num : ℤ) : ℚ) / (r.den : ℚ) := by push_cast; ring
        have h2 : ((c₀ * r.num : ℤ) : ℚ) = r' * (r.den : ℚ) := by
          rw [h1, div_mul_cancel₀ _ (by exact_mod_cast r.pos.ne')]
        have h3 : (r'.den : ℤ) ∣ (r.den : ℤ) := by
          have hmul : (r'.num : ℚ) * (r.den : ℚ) = ((c₀ * r.num : ℤ) : ℚ) * (r'.den : ℚ) := by
            have hq' : (r'.den : ℚ) ≠ 0 := by exact_mod_cast r'.pos.ne'
            rw [← Rat.num_div_den r'] at h2
            field_simp [hq'] at h2 ⊢; linarith
          have hmulZ : r'.num * (r.den : ℤ) = (c₀ * r.num) * (r'.den : ℤ) := by exact_mod_cast hmul
          have hdvd : (r'.den : ℤ) ∣ r'.num * (r.den : ℤ) := ⟨c₀ * r.num, by linarith⟩
          have hcop : IsCoprime (r'.den : ℤ) r'.num :=
            (Int.isCoprime_iff_nat_coprime.mpr r'.reduced).symm
          exact hcop.dvd_of_dvd_mul_left hdvd
        have h4 : r'.den ∣ r.den := Int.ofNat_dvd.mp h3
        exact Nat.le_of_dvd r.pos h4
      have hr'_den_pos : (0 : ℝ) < (r'.den : ℝ) := by exact_mod_cast r'.pos
      calc |(c₀ : ℝ)| * |(r : ℝ) - α|
          < |(c₀ : ℝ)| * (r.den : ℝ) ^ (-(2 + ε')) := mul_lt_mul_of_pos_left hr_lt hc0_pos
        _ ≤ (r.den : ℝ) ^ (ε' / 2) * (r.den : ℝ) ^ (-(2 + ε')) :=
            mul_le_mul_of_nonneg_right hc0_le_q (by positivity)
        _ = (r.den : ℝ) ^ (-(2 + ε' / 2)) := by
            rw [← Real.rpow_add hq_pos]; congr 1; ring
        _ ≤ (r'.den : ℝ) ^ (-(2 + ε' / 2)) :=
            Real.rpow_le_rpow_of_nonpos hr'_den_pos (by exact_mod_cast hr'_den_le) (by linarith)
  · intro r ⟨hpos, hlt⟩
    refine ⟨hpos, lt_of_lt_of_le hlt ?_⟩
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast r.pos) (by simp only [ε']; linarith [min_le_left ε 1])

end TaylorAndRothTheorem

end FX96Mod2

-- ==================== FX96_Mod3_DynamicsAndMain.lean ====================

/-!
# FX96 Module 3: Complex Projective Dynamics, Resultant Height Bounds, and Silverman (1993)

Proves `fate-x::96` (`ratFunc_square_is_poly_of_orbit_contain_infinite_integer`):
1. `homogEval`, `compPair`, `iterPair`: homogenized composition of coprime polynomial pairs.
2. `evalP1`, `multP1`: action and ramification multiplicity on `ℙ¹(ℂ) = Option ℂ`, with
   multiplicativity `multP1 (compPair ...) p = multP1 f (evalP1 g p) * multP1 g p`.
3. Wronskian bound: at most 2 totally ramified points (`multP1 P Q p = d`) for `d ≥ 2`.
4. 3-consecutive lemma: if `f²` is not a polynomial, for `k = 6 * d`, `f^k` is not a polynomial
   and every finite pole `β ∈ ℂ` of `f^k` has multiplicity `4 * e_β < d^k`.
5. Resultant & homogeneous height lower bound: `c₁ * H(r)^d ≤ H(f(r))` and `|Ψ_k(u, v)| ≤ R_k`.
6. Separation of poles + pigeonhole + `roth_theorem_real` ⇒ `∃ g : Polynomial ℚ, g = f.eval C f`.
-/

namespace FX96Mod3

open scoped BigOperators
open Finset Polynomial FX96Mod2

private lemma coeff_mul_add_of_natDegree_le {K : Type*} [CommRing K]
    {P Q : Polynomial K} {d₁ d₂ : ℕ} (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    (P * Q).coeff (d₁ + d₂) = P.coeff d₁ * Q.coeff d₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = d₁ + d₂ := Finset.mem_antidiagonal.mp hab
    have hcases : d₁ < a ∨ d₂ < b := by
      by_contra h; push_neg at h
      exact hne (Prod.ext (by omega) (by omega))
    rcases hcases with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < a), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < b), mul_zero]
  · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

private lemma rootMultiplicity_le_natDegree' {K : Type*} [Field K] (P : Polynomial K) (z : K) :
    P.rootMultiplicity z ≤ P.natDegree := by
  by_cases hP : P = 0
  · simp [hP]
  · have h1 := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd P z) hP
    rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1

private lemma rootMultiplicity_C_mul' {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    {P : Polynomial K} (hP : P ≠ 0) (z : K) :
    (Polynomial.C c * P).rootMultiplicity z = P.rootMultiplicity z := by
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hP),
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd (by simpa [Polynomial.IsRoot] using h) hc), zero_add]

private lemma rootMultiplicity_pow' {K : Type*} [Field K] {P : Polynomial K} (hP : P ≠ 0) (z : K) :
    ∀ n : ℕ, (P ^ n).rootMultiplicity z = n * P.rootMultiplicity z
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hP) hP),
      rootMultiplicity_pow' hP z n]
    ring

private lemma isCoprime_map_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a b : R} (h : IsCoprime a b) : IsCoprime (f a) (f b) := by
  rcases h with ⟨u, v, huv⟩
  exact ⟨f u, f v, by rw [← map_mul, ← map_mul, ← map_add, huv, map_one]⟩

private lemma multiset_prod_map_toFinset_count {α M : Type*} [DecidableEq α] [CommMonoid M]
    (s : Multiset α) (f : α → M) :
    (s.map f).prod = ∏ a ∈ s.toFinset, f a ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases hx : x ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem hx,
        ← Finset.mul_prod_erase s.toFinset (fun a => f a ^ s.count a) hx,
        ← Finset.mul_prod_erase s.toFinset (fun a => f a ^ (x ::ₘ s).count a) hx,
        Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 2
      apply Finset.prod_congr rfl; intro a ha
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase ha)]
    · rw [Finset.prod_insert hx, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa using hx), pow_one]
      congr 1
      apply Finset.prod_congr rfl; intro a ha
      have hne : a ≠ x := fun h => hx (h ▸ ha)
      rw [Multiset.count_cons_of_ne hne]

section HomogComposition

variable {K : Type*} [CommRing K]

/-- Homogenized evaluation `∑_{i=0}^d R.coeff i * P^i * Q^(d - i)` of `R` at `(P, Q)` of degree `d`. -/
noncomputable def homogEval (R P Q : Polynomial K) (d : ℕ) : Polynomial K :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (R.coeff i) * P ^ i * Q ^ (d - i)

lemma homogEval_add (R₁ R₂ P Q : Polynomial K) (d : ℕ) :
    homogEval (R₁ + R₂) P Q d = homogEval R₁ P Q d + homogEval R₂ P Q d := by
  simp only [homogEval, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

lemma homogEval_sub (R₁ R₂ P Q : Polynomial K) (d : ℕ) :
    homogEval (R₁ - R₂) P Q d = homogEval R₁ P Q d - homogEval R₂ P Q d := by
  simp only [homogEval, Polynomial.coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma homogEval_C_mul (c : K) (R P Q : Polynomial K) (d : ℕ) :
    homogEval (Polynomial.C c * R) P Q d = Polynomial.C c * homogEval R P Q d := by
  simp only [homogEval, Polynomial.coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

lemma homogEval_C (c : K) (P Q : Polynomial K) (d : ℕ) :
    homogEval (Polynomial.C c) P Q d = Polynomial.C c * Q ^ d := by
  unfold homogEval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Polynomial.coeff_C, hi]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos d))).elim

lemma homogEval_X_sub_C (w : K) (P Q : Polynomial K) :
    homogEval (Polynomial.X - Polynomial.C w) P Q 1 = P - Polynomial.C w * Q := by
  simp [homogEval, Finset.sum_range_succ]; ring

/-- Degree lifting: if `R.natDegree ≤ d`, `homogEval R P Q (d + e) = Q^e * homogEval R P Q d`. -/
lemma homogEval_add_deg (R P Q : Polynomial K) {d : ℕ} (hR : R.natDegree ≤ d) (e : ℕ) :
    homogEval R P Q (d + e) = Q ^ e * homogEval R P Q d := by
  unfold homogEval
  rw [Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono (show d + 1 ≤ d + e + 1 by omega))]
  · apply Finset.sum_congr rfl; intro i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : Q ^ (d + e - i) = Q ^ e * Q ^ (d - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  · intro i _ hnot
    rw [Finset.mem_range, not_lt] at hnot
    have h0 : R.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]

/-- Key multiplicativity identity:
`homogEval (R₁ * R₂) P Q (d₁ + d₂) = homogEval R₁ P Q d₁ * homogEval R₂ P Q d₂`
whenever `R₁.natDegree ≤ d₁` and `R₂.natDegree ≤ d₂`! -/
lemma homogEval_mul (R₁ R₂ P Q : Polynomial K) {d₁ d₂ : ℕ}
    (h1 : R₁.natDegree ≤ d₁) (h2 : R₂.natDegree ≤ d₂) :
    homogEval (R₁ * R₂) P Q (d₁ + d₂) = homogEval R₁ P Q d₁ * homogEval R₂ P Q d₂ := by
  unfold homogEval
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Expand RHS as double sum over `(i, j) ∈ range(d₁+1) × range(d₂+1)` grouped by `k = i + j`!
  have hrhs : ∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
      Polynomial.C (R₁.coeff i) * P ^ i * Q ^ (d₁ - i) *
      (Polynomial.C (R₂.coeff j) * P ^ j * Q ^ (d₂ - j)) =
      ∑ k ∈ Finset.range (d₁ + d₂ + 1),
        (∑ ij ∈ Finset.antidiagonal k,
          Polynomial.C (R₁.coeff ij.1 * R₂.coeff ij.2)) * P ^ k * Q ^ (d₁ + d₂ - k) := by
    have hterm_eq : ∀ k ∈ Finset.range (d₁ + d₂ + 1),
        (∑ ij ∈ Finset.antidiagonal k, Polynomial.C (R₁.coeff ij.1 * R₂.coeff ij.2)) * P ^ k * Q ^ (d₁ + d₂ - k) =
        ∑ ij ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun p => p.1 + p.2 = k),
          Polynomial.C (R₁.coeff ij.1) * P ^ ij.1 * Q ^ (d₁ - ij.1) *
          (Polynomial.C (R₂.coeff ij.2) * P ^ ij.2 * Q ^ (d₂ - ij.2)) := by
      intro k _
      rw [Finset.sum_mul, Finset.sum_mul]
      have hsub : (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun p => p.1 + p.2 = k) ⊆
          Finset.antidiagonal k := by
        intro p hp; exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hp1 : p.1 ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hmem.1).1)
        have hp2 : p.2 ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hmem.1).2)
        have hpk : p.1 + p.2 = k := hmem.2
        have hPpow : P ^ k = P ^ p.1 * P ^ p.2 := by rw [← hpk, pow_add]
        have hQpow : Q ^ (d₁ + d₂ - k) = Q ^ (d₁ - p.1) * Q ^ (d₂ - p.2) := by
          rw [← pow_add]; congr 1; omega
        rw [map_mul, hPpow, hQpow]; ring
      · intro p hp hnot
        have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
          hpk, and_true, not_and_or, not_le] at hnot
        rcases hnot with hlt1 | hlt2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R₁.natDegree < p.1), zero_mul, map_zero, zero_mul, zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R₂.natDegree < p.2), mul_zero, map_zero, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hterm_eq]
    rw [← Finset.sum_biUnion]
    · have hunion : (Finset.range (d₁ + d₂ + 1)).biUnion
          (fun k => (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun p => p.1 + p.2 = k)) =
          Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1) := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro ⟨hp1, hp2⟩; exact ⟨p.1 + p.2, by omega, ⟨hp1, hp2⟩, rfl⟩
      rw [hunion, Finset.sum_product]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hrhs]
  apply Finset.sum_congr rfl; intro k _
  rw [Polynomial.coeff_mul, map_sum]

lemma homogEval_pow (R P Q : Polynomial K) {d : ℕ} (hR : R.natDegree ≤ d) (e : ℕ) :
    homogEval (R ^ e) P Q (e * d) = (homogEval R P Q d) ^ e := by
  induction e with
  | zero => simp [homogEval]
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul, homogEval_mul _ _ _ _ (le_trans (Polynomial.natDegree_pow_le) (Nat.mul_le_mul_left e hR)) hR,
      ih, pow_succ]

lemma homogEval_map {L : Type*} [CommRing L] (f : K →+* L) (R P Q : Polynomial K) (d : ℕ) :
    (homogEval R P Q d).map f = homogEval (R.map f) (P.map f) (Q.map f) d := by
  simp only [homogEval, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.coeff_map]

lemma homogEval_eval_eq {L : Type*} [Field L] (R P Q : Polynomial L) (d : ℕ)
    (hR : R.natDegree ≤ d) (z : L) (hQ : Q.eval z ≠ 0) :
    (homogEval R P Q d).eval z = (Q.eval z) ^ d * R.eval (P.eval z / Q.eval z) := by
  simp only [homogEval, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [div_pow]
  have hpow : (Q.eval z) ^ d = (Q.eval z) ^ i * (Q.eval z) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  rw [hpow]
  have hqi : (Q.eval z) ^ i ≠ 0 := pow_ne_zero i hQ
  field_simp [hqi]; ring

lemma homogEval_eval_zero_Q {L : Type*} [CommRing L] (R P Q : Polynomial L) (d : ℕ)
    (z : L) (hQ : Q.eval z = 0) :
    (homogEval R P Q d).eval z = R.coeff d * (P.eval z) ^ d := by
  simp only [homogEval, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, hQ]
  rw [Finset.sum_eq_single d]
  · simp
  · intro i hi hne
    have hlt : i < d := by have := Finset.mem_range.mp hi; omega
    rw [zero_pow (by omega), mul_zero]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

lemma homogEval_natDegree_le (R P Q : Polynomial K) (d₁ d₂ : ℕ)
    (hP : P.natDegree ≤ d₂) (hQ : Q.natDegree ≤ d₂) :
    (homogEval R P Q d₁).natDegree ≤ d₁ * d₂ := by
  unfold homogEval
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  have hi_le : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (Polynomial.C (R.coeff i) * P ^ i * Q ^ (d₁ - i)).natDegree
      ≤ (Polynomial.C (R.coeff i) * P ^ i).natDegree + (Q ^ (d₁ - i)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (P ^ i).natDegree + (Q ^ (d₁ - i)).natDegree :=
        Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
    _ ≤ i * d₂ + (d₁ - i) * d₂ :=
        Nat.add_le_add (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left i hP))
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (d₁ - i) hQ))
    _ = d₁ * d₂ := by rw [← Nat.add_mul, Nat.add_sub_of_le hi_le]

/-- Coefficient of `X^(d₁ * d₂)` in `homogEval R P Q d₁` when `deg P, deg Q ≤ d₂`. -/
lemma homogEval_coeff_top (R P Q : Polynomial K) (d₁ d₂ : ℕ)
    (hP : P.natDegree ≤ d₂) (hQ : Q.natDegree ≤ d₂) :
    (homogEval R P Q d₁).coeff (d₁ * d₂) =
      ∑ i ∈ Finset.range (d₁ + 1), R.coeff i * (P.coeff d₂) ^ i * (Q.coeff d₂) ^ (d₁ - i) := by
  simp only [homogEval, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl; intro i hi
  have hi_le : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (Polynomial.C (R.coeff i) * P ^ i).natDegree ≤ i * d₂ :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left i hP))
  have h2 : (Q ^ (d₁ - i)).natDegree ≤ (d₁ - i) * d₂ :=
    le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (d₁ - i) hQ)
  have hsum_deg : i * d₂ + (d₁ - i) * d₂ = d₁ * d₂ := by rw [← Nat.add_mul, Nat.add_sub_of_le hi_le]
  rw [← hsum_deg, coeff_mul_add_of_natDegree_le h1 h2]
  rw [Polynomial.coeff_C_mul]
  have hPpow : (P ^ i).coeff (i * d₂) = (P.coeff d₂) ^ i := by
    clear hi hi_le h1 h2 hsum_deg
    induction i with
    | zero => simp
    | succ i ihi =>
      rw [pow_succ, Nat.succ_mul, coeff_mul_add_of_natDegree_le
        (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left i hP)) hP, ihi, pow_succ]
  have hQpow : (Q ^ (d₁ - i)).coeff ((d₁ - i) * d₂) = (Q.coeff d₂) ^ (d₁ - i) := by
    generalize d₁ - i = k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, Nat.succ_mul, coeff_mul_add_of_natDegree_le
        (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hQ)) hQ, ihk, pow_succ]
  rw [hPpow, hQpow]

/-- Homogenized composition of two pairs `(P₁, Q₁)` and `(P₂, Q₂)`. -/
noncomputable def compPair (P₁ Q₁ P₂ Q₂ : Polynomial K) : Polynomial K × Polynomial K :=
  let d₁ := max P₁.natDegree Q₁.natDegree
  (homogEval P₁ P₂ Q₂ d₁, homogEval Q₁ P₂ Q₂ d₁)

/-- `k`-th iterate of `(P, Q)` via homogenized composition. -/
noncomputable def iterPair (P Q : Polynomial K) : ℕ → Polynomial K × Polynomial K
  | 0 => (Polynomial.X, 1)
  | k + 1 => compPair P Q (iterPair P Q k).1 (iterPair P Q k).2

end HomogComposition

lemma iterPair_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (P Q : Polynomial K) (k : ℕ) :
    ((iterPair P Q k).1.map f, (iterPair P Q k).2.map f) = iterPair (P.map f) (Q.map f) k := by
  induction k with
  | zero => simp [iterPair]
  | succ k ih =>
    simp only [iterPair, compPair, homogEval_map, Polynomial.natDegree_map_eq_of_injective f.injective]
    have h1 := congr_arg Prod.fst ih
    have h2 := congr_arg Prod.snd ih
    simp only at h1 h2
    rw [h1, h2]

section ProjectiveDynamics

/-- Action of a coprime polynomial pair `(P, Q)` on `ℙ¹(ℂ) = Option ℂ` (`none = ∞`, `some z = z`). -/
noncomputable def evalP1 (P Q : Polynomial ℂ) : Option ℂ → Option ℂ
  | some z => if Q.eval z = 0 then none else some (P.eval z / Q.eval z)
  | none =>
      let d := max P.natDegree Q.natDegree
      if Q.natDegree < P.natDegree then none else some (P.coeff d / Q.coeff d)

/-- Ramification multiplicity `e_f(p)` of `(P, Q)` at `p ∈ ℙ¹(ℂ)`. -/
noncomputable def multP1 (P Q : Polynomial ℂ) (p : Option ℂ) : ℕ :=
  let d := max P.natDegree Q.natDegree
  match p, evalP1 P Q p with
  | some z, none => Q.rootMultiplicity z
  | some z, some w => (P - Polynomial.C w * Q).rootMultiplicity z
  | none, none => P.natDegree - Q.natDegree
  | none, some w => d - (P - Polynomial.C w * Q).natDegree

/-- Helper: coprime polynomials over `ℂ` have no common root in `ℂ`. -/
lemma coprime_iff_no_common_root (P Q : Polynomial ℂ) :
    IsCoprime P Q ↔ ∀ z : ℂ, ¬ (P.eval z = 0 ∧ Q.eval z = 0) := by
  constructor
  · rintro ⟨A, B, hAB⟩ z ⟨hP, hQ⟩
    have h1 := congr_arg (Polynomial.eval z) hAB
    simp [hP, hQ] at h1
  · intro hno
    rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnu
    let g := EuclideanDomain.gcd P Q
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hP0 : P = 0 := zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_left P Q)
      have hQ0 : Q = 0 := zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_right P Q)
      exact hno 0 ⟨by simp [hP0], by simp [hQ0]⟩
    have hg_deg : g.degree ≠ 0 := fun hd0 => hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g hg_deg
    have hP0 : P.eval z = 0 := by
      rcases EuclideanDomain.gcd_dvd_left P Q with ⟨u, hu⟩
      rw [hu, Polynomial.eval_mul, hz, zero_mul]
    have hQ0 : Q.eval z = 0 := by
      rcases EuclideanDomain.gcd_dvd_right P Q with ⟨v, hv⟩
      rw [hv, Polynomial.eval_mul, hz, zero_mul]
    exact hno z ⟨hP0, hQ0⟩

lemma pair_coeff_top_ne_zero {P Q : Polynomial ℂ} (hcop : IsCoprime P Q) :
    let d := max P.natDegree Q.natDegree
    P.coeff d ≠ 0 ∨ Q.coeff d ≠ 0 := by
  intro d
  by_cases hP : P = 0
  · right
    have hQ : Q ≠ 0 := by
      intro hQ0; rw [hP, hQ0] at hcop
      rcases hcop with ⟨a, b, hab⟩; simp at hab
    have hd : d = Q.natDegree := by simp [d, hP]
    rw [hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ
  · by_cases hle : Q.natDegree ≤ P.natDegree
    · left
      have hd : d = P.natDegree := max_eq_left hle
      rw [hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hP
    · right
      have hQ : Q ≠ 0 := by intro hQ0; rw [hQ0, Polynomial.natDegree_zero] at hle; omega
      have hd : d = Q.natDegree := max_eq_right (le_of_lt (not_le.mp hle))
      rw [hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ

lemma linear_comb_ne_zero_of_coprime {P Q : Polynomial ℂ} (hcop : IsCoprime P Q)
    (hd : 1 ≤ max P.natDegree Q.natDegree) (w : ℂ) :
    P - Polynomial.C w * Q ≠ 0 := by
  intro h0
  have hPQ : P = Polynomial.C w * Q := sub_eq_zero.mp h0
  have hQunit : IsUnit Q := by
    rcases hcop with ⟨a, b, hab⟩
    rw [hPQ] at hab
    exact isUnit_of_mul_eq_one Q (a * Polynomial.C w + b) (by linear_combination hab)
  have hQdeg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQunit
  have hPdeg : P.natDegree = 0 := by
    rw [hPQ]; exact Nat.eq_zero_of_le_zero (le_trans (Polynomial.natDegree_C_mul_le w Q) (by omega))
  omega

lemma multP1_bounds {P Q : Polynomial ℂ} (hcop : IsCoprime P Q)
    (hd : 1 ≤ max P.natDegree Q.natDegree) (p : Option ℂ) :
    1 ≤ multP1 P Q p ∧ multP1 P Q p ≤ max P.natDegree Q.natDegree := by
  set d := max P.natDegree Q.natDegree
  cases p with
  | some z =>
    unfold multP1 evalP1
    by_cases hQz : Q.eval z = 0
    · simp only [hQz, ↓reduceIte]
      have hQne : Q ≠ 0 := by
        intro hQ0; rw [hQ0] at hcop
        rcases hcop with ⟨a, b, hab⟩; simp at hab
        have hPunit : IsUnit P := isUnit_of_mul_eq_one P a (by linear_combination hab)
        have hPdeg := Polynomial.natDegree_eq_zero_of_isUnit hPunit
        dsimp only [d] at hd
        rw [hQ0, Polynomial.natDegree_zero, hPdeg] at hd; omega
      exact ⟨(Polynomial.rootMultiplicity_pos hQne).mpr hQz,
        le_trans (rootMultiplicity_le_natDegree' Q z) (le_max_right _ _)⟩
    · simp only [hQz, ↓reduceIte]
      set w := P.eval z / Q.eval z
      have hne := linear_comb_ne_zero_of_coprime hcop hd w
      have hroot : (P - Polynomial.C w * Q).eval z = 0 := by
        simp [w, div_mul_cancel₀ _ hQz]
      have hdeg : (P - Polynomial.C w * Q).natDegree ≤ d :=
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (le_max_left _ _) (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_max_right _ _)))
      exact ⟨(Polynomial.rootMultiplicity_pos hne).mpr hroot,
        le_trans (rootMultiplicity_le_natDegree' _ z) hdeg⟩
  | none =>
    unfold multP1 evalP1
    by_cases hlt : Q.natDegree < P.natDegree
    · simp only [hlt, ↓reduceIte]
      have hd_eq : d = P.natDegree := max_eq_left hlt.le
      omega
    · simp only [hlt, ↓reduceIte]
      have hge : P.natDegree ≤ Q.natDegree := not_lt.mp hlt
      have hd_eq : d = Q.natDegree := max_eq_right hge
      have hQne : Q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hd_eq; omega
      have hQd : Q.coeff d ≠ 0 := by rw [hd_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hQne
      set w := P.coeff d / Q.coeff d
      have hne := linear_comb_ne_zero_of_coprime hcop hd w
      have hdeg_le : (P - Polynomial.C w * Q).natDegree ≤ d :=
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (le_max_left _ _) (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_max_right _ _)))
      have htop0 : (P - Polynomial.C w * Q).coeff d = 0 := by
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, w, div_mul_cancel₀ _ hQd, sub_self]
      have hdeg_lt : (P - Polynomial.C w * Q).natDegree < d := by
        by_contra hge'
        have heq : (P - Polynomial.C w * Q).natDegree = d := le_antisymm hdeg_le (not_lt.mp hge')
        rw [← heq] at htop0
        exact Polynomial.leadingCoeff_ne_zero.mpr hne htop0
      omega

/-- Homogenized composition preserves coprimality, multiplies degrees, and composes `evalP1` & `multP1`! -/
theorem compPair_props {P₁ Q₁ P₂ Q₂ : Polynomial ℂ}
    (hcop₁ : IsCoprime P₁ Q₁) (hd₁ : 1 ≤ max P₁.natDegree Q₁.natDegree)
    (hcop₂ : IsCoprime P₂ Q₂) (hd₂ : 1 ≤ max P₂.natDegree Q₂.natDegree) :
    let P₃ := (compPair P₁ Q₁ P₂ Q₂).1
    let Q₃ := (compPair P₁ Q₁ P₂ Q₂).2
    IsCoprime P₃ Q₃ ∧
    max P₃.natDegree Q₃.natDegree = max P₁.natDegree Q₁.natDegree * max P₂.natDegree Q₂.natDegree ∧
    (∀ p : Option ℂ, evalP1 P₃ Q₃ p = evalP1 P₁ Q₁ (evalP1 P₂ Q₂ p)) ∧
    (∀ p : Option ℂ, multP1 P₃ Q₃ p = multP1 P₁ Q₁ (evalP1 P₂ Q₂ p) * multP1 P₂ Q₂ p) := by
  set d₁ := max P₁.natDegree Q₁.natDegree
  set d₂ := max P₂.natDegree Q₂.natDegree
  set P₃ := homogEval P₁ P₂ Q₂ d₁
  set Q₃ := homogEval Q₁ P₂ Q₂ d₁
  have hP₁_le : P₁.natDegree ≤ d₁ := le_max_left _ _
  have hQ₁_le : Q₁.natDegree ≤ d₁ := le_max_right _ _
  have hP₂_le : P₂.natDegree ≤ d₂ := le_max_left _ _
  have hQ₂_le : Q₂.natDegree ≤ d₂ := le_max_right _ _
  -- 1. Coprimality of `(P₃, Q₃)`!
  have hcop₃ : IsCoprime P₃ Q₃ := by
    rw [coprime_iff_no_common_root]
    intro z ⟨hP₃z, hQ₃z⟩
    by_cases hQ₂z : Q₂.eval z = 0
    · have hP₂z : P₂.eval z ≠ 0 := fun h0 => (coprime_iff_no_common_root P₂ Q₂).mp hcop₂ z ⟨h0, hQ₂z⟩
      rw [homogEval_eval_zero_Q P₁ P₂ Q₂ d₁ z hQ₂z] at hP₃z
      rw [homogEval_eval_zero_Q Q₁ P₂ Q₂ d₁ z hQ₂z] at hQ₃z
      have hpow : (P₂.eval z) ^ d₁ ≠ 0 := pow_ne_zero d₁ hP₂z
      have h1 : P₁.coeff d₁ = 0 := (mul_eq_zero.mp hP₃z).resolve_right hpow
      have h2 : Q₁.coeff d₁ = 0 := (mul_eq_zero.mp hQ₃z).resolve_right hpow
      rcases pair_coeff_top_ne_zero hcop₁ with hc | hc <;> exact hc (by assumption)
    · rw [homogEval_eval_eq P₁ P₂ Q₂ d₁ hP₁_le z hQ₂z] at hP₃z
      rw [homogEval_eval_eq Q₁ P₂ Q₂ d₁ hQ₁_le z hQ₂z] at hQ₃z
      have hpow : (Q₂.eval z) ^ d₁ ≠ 0 := pow_ne_zero d₁ hQ₂z
      exact (coprime_iff_no_common_root P₁ Q₁).mp hcop₁ (P₂.eval z / Q₂.eval z)
        ⟨(mul_eq_zero.mp hP₃z).resolve_left hpow, (mul_eq_zero.mp hQ₃z).resolve_left hpow⟩
  -- Helper: top coefficient `(d₁ * d₂)` of `homogEval R P₂ Q₂ d₁`!
  have htop_eval : ∀ (R : Polynomial ℂ) (d : ℕ), R.natDegree ≤ d →
      (homogEval R P₂ Q₂ d).coeff (d * d₂) =
        if Q₂.coeff d₂ = 0 then R.coeff d * (P₂.coeff d₂) ^ d
        else (Q₂.coeff d₂) ^ d * R.eval (P₂.coeff d₂ / Q₂.coeff d₂) := by
    intro R d hR
    rw [homogEval_coeff_top R P₂ Q₂ d d₂ hP₂_le hQ₂_le]
    split_ifs with hQ₂top
    · rw [Finset.sum_eq_single d]
      · simp
      · intro i hi hne
        have hlt : i < d := by have := Finset.mem_range.mp hi; omega
        rw [hQ₂top, zero_pow (by omega), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
    · rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [div_pow]
      have hpow : (Q₂.coeff d₂) ^ d = (Q₂.coeff d₂) ^ i * (Q₂.coeff d₂) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [hpow]
      have hqi : (Q₂.coeff d₂) ^ i ≠ 0 := pow_ne_zero i hQ₂top
      field_simp [hqi]; ring
  -- 2. Degree `max P₃.natDegree Q₃.natDegree = d₁ * d₂`!
  have hdeg₃ : max P₃.natDegree Q₃.natDegree = d₁ * d₂ := by
    have hle : max P₃.natDegree Q₃.natDegree ≤ d₁ * d₂ :=
      max_le (homogEval_natDegree_le P₁ P₂ Q₂ d₁ d₂ hP₂_le hQ₂_le)
        (homogEval_natDegree_le Q₁ P₂ Q₂ d₁ d₂ hP₂_le hQ₂_le)
    have hne : P₃.coeff (d₁ * d₂) ≠ 0 ∨ Q₃.coeff (d₁ * d₂) ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      rcases hboth with ⟨hPtop, hQtop⟩
      rw [htop_eval P₁ d₁ hP₁_le] at hPtop
      rw [htop_eval Q₁ d₁ hQ₁_le] at hQtop
      by_cases hQ₂top : Q₂.coeff d₂ = 0
      · rw [if_pos hQ₂top] at hPtop hQtop
        have hP₂top : P₂.coeff d₂ ≠ 0 := (pair_coeff_top_ne_zero hcop₂).resolve_right (not_not.mpr hQ₂top)
        have hpow : (P₂.coeff d₂) ^ d₁ ≠ 0 := pow_ne_zero d₁ hP₂top
        rcases pair_coeff_top_ne_zero hcop₁ with hc | hc
        · exact hc ((mul_eq_zero.mp hPtop).resolve_right hpow)
        · exact hc ((mul_eq_zero.mp hQtop).resolve_right hpow)
      · rw [if_neg hQ₂top] at hPtop hQtop
        have hpow : (Q₂.coeff d₂) ^ d₁ ≠ 0 := pow_ne_zero d₁ hQ₂top
        exact (coprime_iff_no_common_root P₁ Q₁).mp hcop₁ (P₂.coeff d₂ / Q₂.coeff d₂)
          ⟨(mul_eq_zero.mp hPtop).resolve_left hpow, (mul_eq_zero.mp hQtop).resolve_left hpow⟩
    apply le_antisymm hle
    rcases hne with hPtop | hQtop
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero hPtop) (le_max_left _ _)
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero hQtop) (le_max_right _ _)
  -- 3. Helper: `evalP1 P₃ Q₃ p = evalP1 P₁ Q₁ (evalP1 P₂ Q₂ p)`!
  have heval₃ : ∀ p : Option ℂ, evalP1 P₃ Q₃ p = evalP1 P₁ Q₁ (evalP1 P₂ Q₂ p) := by
    intro p
    cases p with
    | some z =>
      simp only [evalP1]
      by_cases hQ₂z : Q₂.eval z = 0
      · rw [if_pos hQ₂z]
        have hP₂z : P₂.eval z ≠ 0 := fun h0 => (coprime_iff_no_common_root P₂ Q₂).mp hcop₂ z ⟨h0, hQ₂z⟩
        have hpow : (P₂.eval z) ^ d₁ ≠ 0 := pow_ne_zero d₁ hP₂z
        rw [homogEval_eval_zero_Q P₁ P₂ Q₂ d₁ z hQ₂z, homogEval_eval_zero_Q Q₁ P₂ Q₂ d₁ z hQ₂z]
        have hQ₁top_iff : Q₁.coeff d₁ = 0 ↔ Q₁.natDegree < P₁.natDegree := by
          constructor
          · intro h0
            have hP₁top : P₁.coeff d₁ ≠ 0 := (pair_coeff_top_ne_zero hcop₁).resolve_right (not_not.mpr h0)
            by_contra hge
            have hd_eq : d₁ = Q₁.natDegree := max_eq_right (not_lt.mp hge)
            have hQ₁ne : Q₁ ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd_eq; omega
            rw [hd_eq] at h0; exact Polynomial.leadingCoeff_ne_zero.mpr hQ₁ne h0
          · intro hlt
            have hd_eq : d₁ = P₁.natDegree := max_eq_left hlt.le
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        by_cases hlt : Q₁.natDegree < P₁.natDegree
        · rw [if_pos hlt, if_pos (by rw [hQ₁top_iff.mpr hlt, zero_mul])]
        · have hQ₁top : Q₁.coeff d₁ ≠ 0 := fun h0 => hlt (hQ₁top_iff.mp h0)
          rw [if_neg hlt, if_neg (mul_ne_zero hQ₁top hpow)]
          congr 1; exact mul_div_mul_right _ _ hpow
      · rw [if_neg hQ₂z]
        dsimp only
        have hpow : (Q₂.eval z) ^ d₁ ≠ 0 := pow_ne_zero d₁ hQ₂z
        rw [homogEval_eval_eq P₁ P₂ Q₂ d₁ hP₁_le z hQ₂z, homogEval_eval_eq Q₁ P₂ Q₂ d₁ hQ₁_le z hQ₂z]
        by_cases hQ₁w : Q₁.eval (P₂.eval z / Q₂.eval z) = 0
        · rw [if_pos hQ₁w, if_pos (by rw [hQ₁w, mul_zero])]
        · rw [if_neg hQ₁w, if_neg (mul_ne_zero hpow hQ₁w)]
          congr 1; exact mul_div_mul_left _ _ hpow
    | none =>
      simp only [evalP1, hdeg₃]
      have hQ₃top_iff : Q₃.coeff (d₁ * d₂) = 0 ↔ Q₃.natDegree < P₃.natDegree := by
        constructor
        · intro h0
          have hP₃le := homogEval_natDegree_le P₁ P₂ Q₂ d₁ d₂ hP₂_le hQ₂_le
          have hQ₃le := homogEval_natDegree_le Q₁ P₂ Q₂ d₁ d₂ hP₂_le hQ₂_le
          by_contra hge
          have hd_eq : d₁ * d₂ = Q₃.natDegree := by rw [← hdeg₃]; exact max_eq_right (not_lt.mp hge)
          have hQ₃ne : Q₃ ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd_eq; have := Nat.mul_pos hd₁ hd₂; omega
          rw [hd_eq] at h0; exact Polynomial.leadingCoeff_ne_zero.mpr hQ₃ne h0
        · intro hlt
          have hd_eq : d₁ * d₂ = P₃.natDegree := by rw [← hdeg₃]; exact max_eq_left hlt.le
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ₂top_iff : Q₂.coeff d₂ = 0 ↔ Q₂.natDegree < P₂.natDegree := by
        constructor
        · intro h0
          by_contra hge
          have hd_eq : d₂ = Q₂.natDegree := max_eq_right (not_lt.mp hge)
          have hQ₂ne : Q₂ ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd_eq; omega
          rw [hd_eq] at h0; exact Polynomial.leadingCoeff_ne_zero.mpr hQ₂ne h0
        · intro hlt
          have hd_eq : d₂ = P₂.natDegree := max_eq_left hlt.le
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ₁top_iff : Q₁.coeff d₁ = 0 ↔ Q₁.natDegree < P₁.natDegree := by
        constructor
        · intro h0
          by_contra hge
          have hd_eq : d₁ = Q₁.natDegree := max_eq_right (not_lt.mp hge)
          have hQ₁ne : Q₁ ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd_eq; omega
          rw [hd_eq] at h0; exact Polynomial.leadingCoeff_ne_zero.mpr hQ₁ne h0
        · intro hlt
          have hd_eq : d₁ = P₁.natDegree := max_eq_left hlt.le
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      by_cases hlt₂ : Q₂.natDegree < P₂.natDegree
      · rw [if_pos hlt₂]
        have hQ₂top : Q₂.coeff d₂ = 0 := hQ₂top_iff.mpr hlt₂
        have hP₂top : P₂.coeff d₂ ≠ 0 := (pair_coeff_top_ne_zero hcop₂).resolve_right (not_not.mpr hQ₂top)
        have hpow : (P₂.coeff d₂) ^ d₁ ≠ 0 := pow_ne_zero d₁ hP₂top
        have hP₃t : P₃.coeff (d₁ * d₂) = P₁.coeff d₁ * (P₂.coeff d₂) ^ d₁ := by
          rw [htop_eval P₁ d₁ hP₁_le, if_pos hQ₂top]
        have hQ₃t : Q₃.coeff (d₁ * d₂) = Q₁.coeff d₁ * (P₂.coeff d₂) ^ d₁ := by
          rw [htop_eval Q₁ d₁ hQ₁_le, if_pos hQ₂top]
        by_cases hlt₁ : Q₁.natDegree < P₁.natDegree
        · rw [if_pos hlt₁, if_pos (hQ₃top_iff.mp (by rw [hQ₃t, hQ₁top_iff.mpr hlt₁, zero_mul]))]
        · have hQ₁top : Q₁.coeff d₁ ≠ 0 := fun h0 => hlt₁ (hQ₁top_iff.mp h0)
          rw [if_neg hlt₁, if_neg (fun h => mul_ne_zero hQ₁top hpow (by rw [← hQ₃t]; exact hQ₃top_iff.mpr h))]
          rw [hP₃t, hQ₃t]; congr 1; exact mul_div_mul_right _ _ hpow
      · rw [if_neg hlt₂]
        dsimp only
        have hQ₂top : Q₂.coeff d₂ ≠ 0 := fun h0 => hlt₂ (hQ₂top_iff.mp h0)
        have hpow : (Q₂.coeff d₂) ^ d₁ ≠ 0 := pow_ne_zero d₁ hQ₂top
        have hP₃t : P₃.coeff (d₁ * d₂) = (Q₂.coeff d₂) ^ d₁ * P₁.eval (P₂.coeff d₂ / Q₂.coeff d₂) := by
          rw [htop_eval P₁ d₁ hP₁_le, if_neg hQ₂top]
        have hQ₃t : Q₃.coeff (d₁ * d₂) = (Q₂.coeff d₂) ^ d₁ * Q₁.eval (P₂.coeff d₂ / Q₂.coeff d₂) := by
          rw [htop_eval Q₁ d₁ hQ₁_le, if_neg hQ₂top]
        change (if Q₃.natDegree < P₃.natDegree then none else some (P₃.coeff (d₁ * d₂) / Q₃.coeff (d₁ * d₂))) =
          if Q₁.eval (P₂.coeff d₂ / Q₂.coeff d₂) = 0 then none
          else some (P₁.eval (P₂.coeff d₂ / Q₂.coeff d₂) / Q₁.eval (P₂.coeff d₂ / Q₂.coeff d₂))
        by_cases hQ₁w : Q₁.eval (P₂.coeff d₂ / Q₂.coeff d₂) = 0
        · rw [if_pos hQ₁w, if_pos (hQ₃top_iff.mp (by rw [hQ₃t, hQ₁w, mul_zero]))]
        · rw [if_neg hQ₁w, if_neg (fun h => mul_ne_zero hpow hQ₁w (by rw [← hQ₃t]; exact hQ₃top_iff.mpr h))]
          rw [hP₃t, hQ₃t]; congr 1; exact mul_div_mul_left _ _ hpow
  -- 4. Multiplicativity of `multP1` via `homogEval_mul`!
  have hmult₃ : ∀ p : Option ℂ, multP1 P₃ Q₃ p = multP1 P₁ Q₁ (evalP1 P₂ Q₂ p) * multP1 P₂ Q₂ p := by
    intro p
    let q := evalP1 P₂ Q₂ p
    let r := evalP1 P₁ Q₁ q
    have hr_eq : evalP1 P₃ Q₃ p = r := heval₃ p
    let target : Polynomial ℂ → Polynomial ℂ → Option ℂ → Polynomial ℂ :=
      fun A B t => match t with | none => B | some w => A - Polynomial.C w * B
    let F₁ : Polynomial ℂ := target P₁ Q₁ r
    let F₃ : Polynomial ℂ := target P₃ Q₃ r
    have hF₃_eq : F₃ = homogEval F₁ P₂ Q₂ d₁ := by
      have h : ∀ t : Option ℂ, target P₃ Q₃ t = homogEval (target P₁ Q₁ t) P₂ Q₂ d₁ := by
        intro t; cases t with
        | none => rfl
        | some w => simp only [target, P₃, Q₃, homogEval_sub, homogEval_C_mul]
      exact h r
    have hF₁_deg : F₁.natDegree ≤ d₁ := by
      have h : ∀ t : Option ℂ, (target P₁ Q₁ t).natDegree ≤ d₁ := by
        intro t; cases t with
        | none => exact hQ₁_le
        | some w =>
          dsimp only [target]
          exact le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le hP₁_le (le_trans (Polynomial.natDegree_C_mul_le _ _) hQ₁_le))
      exact h r
    have hF₁_ne : F₁ ≠ 0 := by
      have h : ∀ t : Option ℂ, target P₁ Q₁ t ≠ 0 := by
        intro t; cases t with
        | none =>
          dsimp only [target]
          intro hQ₁0; rw [hQ₁0] at hcop₁
          rcases hcop₁ with ⟨a, b, hab⟩; simp at hab
          have hP₁deg := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_mul_eq_one P₁ a (by linear_combination hab))
          dsimp only [d₁] at hd₁
          rw [hQ₁0, Polynomial.natDegree_zero, hP₁deg] at hd₁; omega
        | some w => dsimp only [target]; exact linear_comb_ne_zero_of_coprime hcop₁ hd₁ w
      exact h r
    have hF₃_ne : F₃ ≠ 0 := by
      have hd₃ : 1 ≤ max P₃.natDegree Q₃.natDegree := by rw [hdeg₃]; exact Nat.mul_pos hd₁ hd₂
      have h : ∀ t : Option ℂ, target P₃ Q₃ t ≠ 0 := by
        intro t; cases t with
        | none =>
          dsimp only [target]
          intro hQ₃0; rw [hQ₃0] at hcop₃
          rcases hcop₃ with ⟨a, b, hab⟩; simp at hab
          have hP₃deg := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_mul_eq_one P₃ a (by linear_combination hab))
          rw [hQ₃0, Polynomial.natDegree_zero, hP₃deg] at hd₃; omega
        | some w => dsimp only [target]; exact linear_comb_ne_zero_of_coprime hcop₃ hd₃ w
      exact h r
    -- Helper: `multP1 P Q p` equals rootMultiplicity or `d - natDegree` of target polynomial.
    have hmult_target : ∀ (P Q : Polynomial ℂ) (hcop : IsCoprime P Q)
        (hd : 1 ≤ max P.natDegree Q.natDegree) (p : Option ℂ),
        let d := max P.natDegree Q.natDegree
        let F := match evalP1 P Q p with | none => Q | some w => P - Polynomial.C w * Q
        multP1 P Q p = match p with
          | some z => F.rootMultiplicity z
          | none => d - F.natDegree := by
      intro P Q _ _ p
      cases p with
      | some z =>
        unfold multP1; cases evalP1 P Q (some z) <;> rfl
      | none =>
        unfold multP1
        dsimp only
        generalize hr' : evalP1 P Q none = r'
        cases r' with
        | none =>
          have hlt : Q.natDegree < P.natDegree := by
            unfold evalP1 at hr'; split_ifs at hr' with h; exact h
          simp [max_eq_left hlt.le]
        | some w => rfl
    have hm₃_some : ∀ z, p = some z → multP1 P₃ Q₃ (some z) = F₃.rootMultiplicity z := by
      intro z hz
      have h := hmult_target P₃ Q₃ hcop₃ (by rw [hdeg₃]; exact Nat.mul_pos hd₁ hd₂) p
      dsimp only at h
      rw [hr_eq, hz] at h
      exact h
    have hm₃_none : p = none → multP1 P₃ Q₃ none = d₁ * d₂ - F₃.natDegree := by
      intro hz
      have h := hmult_target P₃ Q₃ hcop₃ (by rw [hdeg₃]; exact Nat.mul_pos hd₁ hd₂) p
      dsimp only at h
      rw [hdeg₃, hr_eq, hz] at h
      exact h
    have hm₁_some : ∀ w, q = some w → multP1 P₁ Q₁ (some w) = F₁.rootMultiplicity w := by
      intro w hw
      have h := hmult_target P₁ Q₁ hcop₁ hd₁ q
      dsimp only at h
      have hr1 : evalP1 P₁ Q₁ q = r := rfl
      rw [hr1, hw] at h
      exact h
    have hm₁_none : q = none → multP1 P₁ Q₁ none = d₁ - F₁.natDegree := by
      intro hw
      have h := hmult_target P₁ Q₁ hcop₁ hd₁ q
      dsimp only at h
      have hr1 : evalP1 P₁ Q₁ q = r := rfl
      rw [hr1, hw] at h
      exact h
    set e₁ := multP1 P₁ Q₁ q
    set e₂ := multP1 P₂ Q₂ p
    have he₁_bounds := multP1_bounds hcop₁ hd₁ q
    have he₂_bounds := multP1_bounds hcop₂ hd₂ p
    cases hq : q with
    | some w =>
      have he₁_eq : e₁ = F₁.rootMultiplicity w := by
        change multP1 P₁ Q₁ q = _; rw [hq]; exact hm₁_some w hq
      have hdvd : (Polynomial.X - Polynomial.C w) ^ e₁ ∣ F₁ := by
        rw [he₁_eq]; exact Polynomial.pow_rootMultiplicity_dvd F₁ w
      rcases hdvd with ⟨S, hS⟩
      have hS_ne : S ≠ 0 := fun h0 => hF₁_ne (by rw [hS, h0, mul_zero])
      have hSw : S.eval w ≠ 0 := by
        intro h0
        rcases Polynomial.dvd_iff_isRoot.mpr h0 with ⟨S', hS'⟩
        have hdvd' : (Polynomial.X - Polynomial.C w) ^ (e₁ + 1) ∣ F₁ :=
          ⟨S', by rw [hS, hS', pow_succ]; ring⟩
        have hle := (Polynomial.le_rootMultiplicity_iff hF₁_ne).mpr hdvd'
        omega
      have hX_monic : ((Polynomial.X - Polynomial.C w) ^ e₁).Monic :=
        (Polynomial.monic_X_sub_C w).pow e₁
      have hF₁_deg_eq : F₁.natDegree = e₁ + S.natDegree := by
        rw [hS, Polynomial.natDegree_mul (hX_monic.ne_zero) hS_ne,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hS_deg : S.natDegree ≤ d₁ - e₁ := by omega
      have hF₃_fact : F₃ = (P₂ - Polynomial.C w * Q₂) ^ e₁ * homogEval S P₂ Q₂ (d₁ - e₁) := by
        rw [hF₃_eq, hS]
        have h1 : d₁ = e₁ * 1 + (d₁ - e₁) := by omega
        conv_lhs => rw [h1]
        rw [homogEval_mul _ _ P₂ Q₂
          (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]) hS_deg,
          homogEval_pow _ P₂ Q₂ (by rw [Polynomial.natDegree_X_sub_C]) e₁,
          homogEval_X_sub_C]
      set G := homogEval S P₂ Q₂ (d₁ - e₁)
      have hL_ne : P₂ - Polynomial.C w * Q₂ ≠ 0 := linear_comb_ne_zero_of_coprime hcop₂ hd₂ w
      have hG_ne : G ≠ 0 := fun h0 => hF₃_ne (by rw [hF₃_fact, h0, mul_zero])
      cases hp : p with
      | some z =>
        rw [hm₃_some z hp]
        have hQz : Q₂.eval z ≠ 0 := by
          have hq' : evalP1 P₂ Q₂ (some z) = some w := by rw [← hp]; exact hq
          unfold evalP1 at hq'; dsimp only at hq'; split_ifs at hq' with h; exact h
        have hPz : P₂.eval z / Q₂.eval z = w := by
          have hq' : evalP1 P₂ Q₂ (some z) = some w := by rw [← hp]; exact hq
          unfold evalP1 at hq'; dsimp only at hq'; rw [if_neg hQz] at hq'; exact Option.some.inj hq'
        have hGz : G.eval z ≠ 0 := by
          rw [homogEval_eval_eq S P₂ Q₂ (d₁ - e₁) hS_deg z hQz, hPz]
          exact mul_ne_zero (pow_ne_zero _ hQz) hSw
        have hGrm : G.rootMultiplicity z = 0 := Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h0 => absurd h0 hGz)
        have he₂_eq : e₂ = (P₂ - Polynomial.C w * Q₂).rootMultiplicity z := by
          change multP1 P₂ Q₂ p = _; rw [hp]; unfold multP1
          have hq' : evalP1 P₂ Q₂ (some z) = some w := by rw [← hp]; exact hq
          rw [hq']
        rw [hF₃_fact, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hL_ne) hG_ne),
          rootMultiplicity_pow' hL_ne, hGrm, add_zero, he₂_eq]
      | none =>
        rw [hm₃_none hp]
        have hQ₂top : Q₂.coeff d₂ ≠ 0 := by
          have hq' : evalP1 P₂ Q₂ none = some w := by rw [← hp]; exact hq
          unfold evalP1 at hq'
          split_ifs at hq' with hlt
          have hd₂_eq : d₂ = Q₂.natDegree := max_eq_right (not_lt.mp hlt)
          have hQ₂ne : Q₂ ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd₂_eq; omega
          rw [hd₂_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ₂ne
        have hP₂w : P₂.coeff d₂ / Q₂.coeff d₂ = w := by
          have hq' : evalP1 P₂ Q₂ none = some w := by rw [← hp]; exact hq
          unfold evalP1 at hq'
          have hnot : ¬ Q₂.natDegree < P₂.natDegree := by
            intro hlt; rw [if_pos hlt] at hq'; cases hq'
          rw [if_neg hnot] at hq'; exact Option.some.inj hq'
        have hGtop : G.coeff ((d₁ - e₁) * d₂) ≠ 0 := by
          rw [htop_eval S (d₁ - e₁) hS_deg, if_neg hQ₂top, hP₂w]
          exact mul_ne_zero (pow_ne_zero _ hQ₂top) hSw
        have hGdeg : G.natDegree = (d₁ - e₁) * d₂ :=
          le_antisymm (homogEval_natDegree_le S P₂ Q₂ (d₁ - e₁) d₂ hP₂_le hQ₂_le)
            (Polynomial.le_natDegree_of_ne_zero hGtop)
        have he₂_eq : e₂ = d₂ - (P₂ - Polynomial.C w * Q₂).natDegree := by
          change multP1 P₂ Q₂ p = _; rw [hp]; unfold multP1
          have hq' : evalP1 P₂ Q₂ none = some w := by rw [← hp]; exact hq
          rw [hq']
        have hLdeg_le : (P₂ - Polynomial.C w * Q₂).natDegree ≤ d₂ :=
          le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le hP₂_le (le_trans (Polynomial.natDegree_C_mul_le _ _) hQ₂_le))
        have hF₃_deg : F₃.natDegree = e₁ * (P₂ - Polynomial.C w * Q₂).natDegree + (d₁ - e₁) * d₂ := by
          rw [hF₃_fact, Polynomial.natDegree_mul (pow_ne_zero _ hL_ne) hG_ne,
            Polynomial.natDegree_pow, hGdeg]
        rw [hF₃_deg]
        have hmul : e₁ * (P₂ - Polynomial.C w * Q₂).natDegree + e₁ * e₂ = e₁ * d₂ := by
          rw [← mul_add, he₂_eq, Nat.add_sub_of_le hLdeg_le]
        have hsum : e₁ * d₂ + (d₁ - e₁) * d₂ = d₁ * d₂ := by
          rw [← Nat.add_mul, Nat.add_sub_of_le he₁_bounds.2]
        omega
    | none =>
      have he₁_eq : e₁ = d₁ - F₁.natDegree := by
        change multP1 P₁ Q₁ q = _; rw [hq]; exact hm₁_none hq
      have hF₁_deg_eq : F₁.natDegree = d₁ - e₁ := by omega
      have hF₃_fact : F₃ = Q₂ ^ e₁ * homogEval F₁ P₂ Q₂ (d₁ - e₁) := by
        rw [hF₃_eq]
        have h1 : d₁ = (d₁ - e₁) + e₁ := by omega
        conv_lhs => rw [h1]
        rw [homogEval_add_deg F₁ P₂ Q₂ (by omega) e₁]
      set G := homogEval F₁ P₂ Q₂ (d₁ - e₁)
      have hQ₂ne : Q₂ ≠ 0 := by
        intro h0; rw [h0] at hcop₂
        rcases hcop₂ with ⟨a, b, hab⟩; simp at hab
        have hP₂deg := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_mul_eq_one P₂ a (by linear_combination hab))
        dsimp only [d₂] at hd₂; rw [h0, Polynomial.natDegree_zero, hP₂deg] at hd₂; omega
      have hG_ne : G ≠ 0 := fun h0 => hF₃_ne (by rw [hF₃_fact, h0, mul_zero])
      have hF₁_lc : F₁.coeff (d₁ - e₁) ≠ 0 := by
        rw [← hF₁_deg_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hF₁_ne
      cases hp : p with
      | some z =>
        rw [hm₃_some z hp]
        have hQz : Q₂.eval z = 0 := by
          have hq' : evalP1 P₂ Q₂ (some z) = none := by rw [← hp]; exact hq
          unfold evalP1 at hq'; dsimp only at hq'; split_ifs at hq' with h; exact h
        have hPz : P₂.eval z ≠ 0 := fun h0 => (coprime_iff_no_common_root P₂ Q₂).mp hcop₂ z ⟨h0, hQz⟩
        have hGz : G.eval z ≠ 0 := by
          rw [homogEval_eval_zero_Q F₁ P₂ Q₂ (d₁ - e₁) z hQz]
          exact mul_ne_zero hF₁_lc (pow_ne_zero _ hPz)
        have hGrm : G.rootMultiplicity z = 0 := Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h0 => absurd h0 hGz)
        have he₂_eq : e₂ = Q₂.rootMultiplicity z := by
          change multP1 P₂ Q₂ p = _; rw [hp]; unfold multP1
          have hq' : evalP1 P₂ Q₂ (some z) = none := by rw [← hp]; exact hq
          rw [hq']
        rw [hF₃_fact, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hQ₂ne) hG_ne),
          rootMultiplicity_pow' hQ₂ne, hGrm, add_zero, he₂_eq]
      | none =>
        rw [hm₃_none hp]
        have hq' : evalP1 P₂ Q₂ none = none := by
          calc evalP1 P₂ Q₂ none = evalP1 P₂ Q₂ p := by rw [hp]
            _ = none := hq
        have hlt₂ : Q₂.natDegree < P₂.natDegree := by
          have hq'' := hq'
          unfold evalP1 at hq''; dsimp only at hq''; split_ifs at hq'' with h; exact h
        have hd₂_eq : d₂ = P₂.natDegree := max_eq_left hlt₂.le
        have hQ₂top : Q₂.coeff d₂ = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hP₂top : P₂.coeff d₂ ≠ 0 := (pair_coeff_top_ne_zero hcop₂).resolve_right (not_not.mpr hQ₂top)
        have hGtop : G.coeff ((d₁ - e₁) * d₂) ≠ 0 := by
          rw [htop_eval F₁ (d₁ - e₁) (by omega), if_pos hQ₂top]
          exact mul_ne_zero hF₁_lc (pow_ne_zero _ hP₂top)
        have hGdeg : G.natDegree = (d₁ - e₁) * d₂ :=
          le_antisymm (homogEval_natDegree_le F₁ P₂ Q₂ (d₁ - e₁) d₂ hP₂_le hQ₂_le)
            (Polynomial.le_natDegree_of_ne_zero hGtop)
        have he₂_eq : e₂ = d₂ - Q₂.natDegree := by
          change multP1 P₂ Q₂ p = _; rw [hp]; unfold multP1
          rw [hq', hd₂_eq]
        have hF₃_deg : F₃.natDegree = e₁ * Q₂.natDegree + (d₁ - e₁) * d₂ := by
          rw [hF₃_fact, Polynomial.natDegree_mul (pow_ne_zero _ hQ₂ne) hG_ne,
            Polynomial.natDegree_pow, hGdeg]
        rw [hF₃_deg]
        have hmul : e₁ * Q₂.natDegree + e₁ * e₂ = e₁ * d₂ := by
          rw [← mul_add, he₂_eq, Nat.add_sub_of_le hQ₂_le]
        have hsum : e₁ * d₂ + (d₁ - e₁) * d₂ = d₁ * d₂ := by
          rw [← Nat.add_mul, Nat.add_sub_of_le he₁_bounds.2]
        omega
  exact ⟨hcop₃, hdeg₃, heval₃, hmult₃⟩

/-- Properties of `k`-th iterate `iterPair P Q k` over `ℂ`. -/
theorem iterPair_props {P Q : Polynomial ℂ} (hcop : IsCoprime P Q)
    (hd : 1 ≤ max P.natDegree Q.natDegree) :
    ∀ k : ℕ,
      IsCoprime (iterPair P Q k).1 (iterPair P Q k).2 ∧
      max (iterPair P Q k).1.natDegree (iterPair P Q k).2.natDegree = (max P.natDegree Q.natDegree) ^ k ∧
      (∀ p : Option ℂ, evalP1 (iterPair P Q k).1 (iterPair P Q k).2 p = (evalP1 P Q)^[k] p) ∧
      (∀ p : Option ℂ, multP1 (iterPair P Q k).1 (iterPair P Q k).2 p =
        ∏ j ∈ Finset.range k, multP1 P Q ((evalP1 P Q)^[j] p)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨isCoprime_one_right, ?_, ?_, ?_⟩
    · simp [iterPair]
    · intro p; cases p <;> simp [iterPair, evalP1]
    · intro p; cases p <;> simp [iterPair, multP1, evalP1, Polynomial.rootMultiplicity_X_sub_C]
  | succ k ih =>
    rcases ih with ⟨hcop_k, hdeg_k, heval_k, hmult_k⟩
    have hdk_pos : 1 ≤ max (iterPair P Q k).1.natDegree (iterPair P Q k).2.natDegree := by
      rw [hdeg_k]; exact Nat.one_le_pow k _ hd
    have hcomp := compPair_props hcop hd hcop_k hdk_pos
    refine ⟨hcomp.1, ?_, ?_, ?_⟩
    · rw [iterPair, hcomp.2.1, hdeg_k, pow_succ']
    · intro p
      rw [iterPair, hcomp.2.2.1, heval_k p, Function.iterate_succ_apply']
    · intro p
      rw [iterPair, hcomp.2.2.2, heval_k p, hmult_k p, Finset.prod_range_succ, mul_comm]

/-- **Wronskian Bound (Elementary Riemann–Hurwitz)**:
A rational map `(P, Q)` of degree `d ≥ 2` over `ℂ` has AT MOST 2 totally ramified points in `ℙ¹(ℂ)`! -/
theorem at_most_two_totally_ramified {P Q : Polynomial ℂ} (hcop : IsCoprime P Q)
    (hd : 2 ≤ max P.natDegree Q.natDegree) (p₁ p₂ p₃ : Option ℂ)
    (h1 : multP1 P Q p₁ = max P.natDegree Q.natDegree)
    (h2 : multP1 P Q p₂ = max P.natDegree Q.natDegree)
    (h3 : multP1 P Q p₃ = max P.natDegree Q.natDegree) :
    p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  set d := max P.natDegree Q.natDegree
  let W : Polynomial ℂ := Polynomial.derivative P * Q - P * Polynomial.derivative Q
  have hW_ne : W ≠ 0 := by
    intro hW0
    have heq : P * Polynomial.derivative Q = Q * Polynomial.derivative P := by
      have := sub_eq_zero.mp hW0; linear_combination -this
    have hQne : Q ≠ 0 := by
      intro hQ0; rw [hQ0] at hcop
      rcases hcop with ⟨a, b, hab⟩; simp at hab
      have hPdeg := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_mul_eq_one P a (by linear_combination hab))
      dsimp only [d] at hd; rw [hQ0, Polynomial.natDegree_zero, hPdeg] at hd; omega
    have hPne : P ≠ 0 := by
      intro hP0; rw [hP0] at hcop
      rcases hcop with ⟨a, b, hab⟩; simp at hab
      have hQdeg := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_mul_eq_one Q b (by linear_combination hab))
      dsimp only [d] at hd; rw [hP0, Polynomial.natDegree_zero, hQdeg] at hd; omega
    obtain ⟨a, b, hb, hrel⟩ := SchmidtMod2b.poly_wronskian_zero_proportional hPne heq
    have hQeq : Q = Polynomial.C (a / b) * P := by
      have h1 := congr_arg (fun f => Polynomial.C b⁻¹ * f) hrel
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul] at h1
      simpa [div_eq_inv_mul] using h1
    rcases hcop with ⟨u, v, huv⟩
    rw [hQeq] at huv
    have hPunit : IsUnit P := isUnit_of_mul_eq_one P (u + v * Polynomial.C (a / b)) (by linear_combination huv)
    have hPdeg := Polynomial.natDegree_eq_zero_of_isUnit hPunit
    have hQdeg : Q.natDegree = 0 := by
      rw [hQeq]; exact Nat.eq_zero_of_le_zero (le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega))
    omega
  have hW_deg : W.natDegree ≤ 2 * d - 2 := by
    have h1 : (Polynomial.derivative P * Q).natDegree ≤ 2 * d - 1 := by
      calc (Polynomial.derivative P * Q).natDegree
          ≤ (Polynomial.derivative P).natDegree + Q.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (d - 1) + d := Nat.add_le_add (le_trans (Polynomial.natDegree_derivative_le P) (by omega)) (le_max_right _ _)
        _ = 2 * d - 1 := by omega
    have h2 : (P * Polynomial.derivative Q).natDegree ≤ 2 * d - 1 := by
      calc (P * Polynomial.derivative Q).natDegree
          ≤ P.natDegree + (Polynomial.derivative Q).natDegree := Polynomial.natDegree_mul_le
        _ ≤ d + (d - 1) := Nat.add_le_add (le_max_left _ _) (le_trans (Polynomial.natDegree_derivative_le Q) (by omega))
        _ = 2 * d - 1 := by omega
    -- Wait: the `(2*d - 1)` coefficient of `P' * Q - P * Q'` cancels!
    have hle : W.natDegree ≤ 2 * d - 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
    have htop0 : W.coeff (2 * d - 1) = 0 := by
      have hP'le : (Polynomial.derivative P).natDegree ≤ d - 1 :=
        le_trans (Polynomial.natDegree_derivative_le P) (by omega)
      have hQ'le : (Polynomial.derivative Q).natDegree ≤ d - 1 :=
        le_trans (Polynomial.natDegree_derivative_le Q) (by omega)
      have hsum1 : d - 1 + d = 2 * d - 1 := by omega
      have hsum2 : d + (d - 1) = 2 * d - 1 := by omega
      simp only [W, Polynomial.coeff_sub]
      rw [← hsum1, coeff_mul_add_of_natDegree_le hP'le (le_max_right _ _)]
      rw [show d - 1 + d = d + (d - 1) by omega,
        coeff_mul_add_of_natDegree_le (le_max_left _ _) hQ'le]
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      have hd1 : d - 1 + 1 = d := by omega
      rw [hd1]; ring
    by_contra hgt
    have heq : W.natDegree = 2 * d - 1 := by omega
    rw [← heq] at htop0
    exact Polynomial.leadingCoeff_ne_zero.mpr hW_ne htop0
  -- If `none` is totally ramified, `W.natDegree ≤ d - 1`!
  have hW_deg_inf : multP1 P Q none = d → W.natDegree ≤ d - 1 := by
    intro hinf
    unfold multP1 at hinf
    dsimp only at hinf
    generalize hr : evalP1 P Q none = r at hinf
    cases r with
    | none =>
      have hP_le : P.natDegree ≤ d := le_max_left _ _
      have hQ0 : Q.natDegree = 0 := by dsimp only [d] at hinf; omega
      have hQ' : Polynomial.derivative Q = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, Polynomial.derivative_C]
      have hW_eq : W = Polynomial.derivative P * Q := by simp [W, hQ']
      rw [hW_eq]
      calc (Polynomial.derivative P * Q).natDegree
          ≤ (Polynomial.derivative P).natDegree + Q.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (d - 1) + 0 := Nat.add_le_add (le_trans (Polynomial.natDegree_derivative_le P) (by omega)) (by omega)
        _ = d - 1 := by omega
    | some w =>
      have hQ_le : Q.natDegree ≤ d := le_max_right _ _
      have hdeg0 : (P - Polynomial.C w * Q).natDegree = 0 := by dsimp only [d] at hinf; omega
      have hderiv0 : Polynomial.derivative (P - Polynomial.C w * Q) = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
      have hW_eq : W = -(P - Polynomial.C w * Q) * Polynomial.derivative Q := by
        have hP' : Polynomial.derivative P = Polynomial.C w * Polynomial.derivative Q := by
          have h1 : Polynomial.derivative P - Polynomial.C w * Polynomial.derivative Q = 0 := by
            simpa [Polynomial.derivative_C_mul] using hderiv0
          exact sub_eq_zero.mp h1
        simp only [W, hP']; ring
      rw [hW_eq]
      calc (-(P - Polynomial.C w * Q) * Polynomial.derivative Q).natDegree
          ≤ (-(P - Polynomial.C w * Q)).natDegree + (Polynomial.derivative Q).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + (d - 1) := Nat.add_le_add (by rw [Polynomial.natDegree_neg]; omega)
            (le_trans (Polynomial.natDegree_derivative_le Q) (by omega))
        _ = d - 1 := by omega
  -- For any finite totally ramified point `some z`, `(X - C z)^(d - 1) ∣ W`!
  have hW_dvd_fin : ∀ z : ℂ, multP1 P Q (some z) = d → (Polynomial.X - Polynomial.C z) ^ (d - 1) ∣ W := by
    intro z hz
    unfold multP1 at hz
    dsimp only at hz
    generalize hr : evalP1 P Q (some z) = r at hz
    cases r with
    | none =>
      have hQ_dvd : (Polynomial.X - Polynomial.C z) ^ d ∣ Q := by
        rw [← hz]; exact Polynomial.pow_rootMultiplicity_dvd Q z
      rcases hQ_dvd with ⟨U, hU⟩
      have hQ' : (Polynomial.X - Polynomial.C z) ^ (d - 1) ∣ Polynomial.derivative Q := by
        rw [hU, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
        refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) ?_
        have hd1 : d = (d - 1) + 1 := by omega
        rw [hd1, pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hQ_dvd' : (Polynomial.X - Polynomial.C z) ^ (d - 1) ∣ Q :=
        dvd_trans (pow_dvd_pow _ (Nat.sub_le d 1)) ⟨U, hU⟩
      exact dvd_sub (dvd_mul_of_dvd_right hQ_dvd' _) (dvd_mul_of_dvd_right hQ' _)
    | some w =>
      let R := P - Polynomial.C w * Q
      have hR_dvd : (Polynomial.X - Polynomial.C z) ^ d ∣ R := by
        rw [← hz]; exact Polynomial.pow_rootMultiplicity_dvd R z
      rcases hR_dvd with ⟨U, hU⟩
      have hR' : (Polynomial.X - Polynomial.C z) ^ (d - 1) ∣ Polynomial.derivative R := by
        rw [hU, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
        refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) ?_
        have hd1 : d = (d - 1) + 1 := by omega
        rw [hd1, pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hR_dvd' : (Polynomial.X - Polynomial.C z) ^ (d - 1) ∣ R :=
        dvd_trans (pow_dvd_pow _ (Nat.sub_le d 1)) ⟨U, hU⟩
      have hW_eq : W = Polynomial.derivative R * Q - R * Polynomial.derivative Q := by
        simp only [W, R, map_sub, Polynomial.derivative_C_mul]; ring
      rw [hW_eq]
      exact dvd_sub (dvd_mul_of_dvd_left hR' _) (dvd_mul_of_dvd_left hR_dvd' _)
  -- Helper: coprimality of `(X - C z₁)^(d-1)` and `(X - C z₂)^(d-1)` for `z₁ ≠ z₂`.
  have hcop_lin : ∀ {z₁ z₂ : ℂ}, z₁ ≠ z₂ →
      IsCoprime ((Polynomial.X - Polynomial.C z₁) ^ (d - 1)) ((Polynomial.X - Polynomial.C z₂) ^ (d - 1)) := by
    intro z₁ z₂ hne
    apply IsCoprime.pow
    refine ⟨Polynomial.C (z₂ - z₁)⁻¹, Polynomial.C (-(z₂ - z₁)⁻¹), ?_⟩
    have hsub : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have : Polynomial.C (z₂ - z₁)⁻¹ * (Polynomial.X - Polynomial.C z₁) +
        Polynomial.C (-(z₂ - z₁)⁻¹) * (Polynomial.X - Polynomial.C z₂) =
        Polynomial.C ((z₂ - z₁)⁻¹ * (z₂ - z₁)) := by
      simp only [map_neg, map_mul, map_sub]; ring
    rw [this, inv_mul_cancel₀ hsub, map_one]
  -- Now case-split on `(p₁, p₂, p₃)` assuming pairwise distinct!
  by_contra hdist
  push_neg at hdist
  rcases hdist with ⟨h12, h13, h23⟩
  have htwo_fin : ∀ {z₁ z₂ : ℂ}, z₁ ≠ z₂ → multP1 P Q (some z₁) = d → multP1 P Q (some z₂) = d →
      multP1 P Q none = d → False := by
    intro z₁ z₂ hne hz₁ hz₂ hinf
    have hdvd : (Polynomial.X - Polynomial.C z₁) ^ (d - 1) * (Polynomial.X - Polynomial.C z₂) ^ (d - 1) ∣ W :=
      (hcop_lin hne).mul_dvd (hW_dvd_fin z₁ hz₁) (hW_dvd_fin z₂ hz₂)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hW_ne
    have hprod_deg : ((Polynomial.X - Polynomial.C z₁) ^ (d - 1) * (Polynomial.X - Polynomial.C z₂) ^ (d - 1)).natDegree =
        2 * (d - 1) := by
      rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C z₁).pow _).ne_zero
        ((Polynomial.monic_X_sub_C z₂).pow _).ne_zero,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]; ring
    have := hW_deg_inf hinf
    omega
  cases p₁ with
  | none =>
    cases p₂ with
    | none => exact h12 rfl
    | some z₂ =>
      cases p₃ with
      | none => exact h13 rfl
      | some z₃ => exact htwo_fin (fun h => h23 (congr_arg some h)) h2 h3 h1
  | some z₁ =>
    cases p₂ with
    | none =>
      cases p₃ with
      | none => exact h23 rfl
      | some z₃ => exact htwo_fin (fun h => h13 (congr_arg some h)) h1 h3 h2
    | some z₂ =>
      cases p₃ with
      | none => exact htwo_fin (fun h => h12 (congr_arg some h)) h1 h2 h3
      | some z₃ =>
        have hz12 : z₁ ≠ z₂ := fun h => h12 (congr_arg some h)
        have hz13 : z₁ ≠ z₃ := fun h => h13 (congr_arg some h)
        have hz23 : z₂ ≠ z₃ := fun h => h23 (congr_arg some h)
        have hdvd12 : (Polynomial.X - Polynomial.C z₁) ^ (d - 1) * (Polynomial.X - Polynomial.C z₂) ^ (d - 1) ∣ W :=
          (hcop_lin hz12).mul_dvd (hW_dvd_fin z₁ h1) (hW_dvd_fin z₂ h2)
        have hdvd123 : ((Polynomial.X - Polynomial.C z₁) ^ (d - 1) * (Polynomial.X - Polynomial.C z₂) ^ (d - 1)) *
            (Polynomial.X - Polynomial.C z₃) ^ (d - 1) ∣ W :=
          ((hcop_lin hz13).mul_left (hcop_lin hz23)).mul_dvd hdvd12 (hW_dvd_fin z₃ h3)
        have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd123 hW_ne
        have hprod_deg : (((Polynomial.X - Polynomial.C z₁) ^ (d - 1) * (Polynomial.X - Polynomial.C z₂) ^ (d - 1)) *
            (Polynomial.X - Polynomial.C z₃) ^ (d - 1)).natDegree = 3 * (d - 1) := by
          have hm1 := ((Polynomial.monic_X_sub_C z₁).pow (d - 1))
          have hm2 := ((Polynomial.monic_X_sub_C z₂).pow (d - 1))
          have hm3 := ((Polynomial.monic_X_sub_C z₃).pow (d - 1))
          rw [Polynomial.natDegree_mul (hm1.mul hm2).ne_zero hm3.ne_zero,
            Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero,
            Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
          ring
        omega

/-- **3-Consecutive & `k = 6 * d` Pole Multiplicity Theorem**:
If `f = P / Q` over `ℂ` has degree `d ≥ 2` and `f²` is NOT a polynomial (`(iterPair P Q 2).2.natDegree ≥ 1`),
then for `k = 6 * d`:
1. `f^k` is NOT a polynomial (`(iterPair P Q k).2.natDegree ≥ 1`), and
2. Every finite pole `z : ℂ` of `f^k` has `4 * (iterPair P Q k).2.rootMultiplicity z < d ^ k`! -/
theorem pole_multiplicity_bound {P Q : Polynomial ℂ} (hcop : IsCoprime P Q)
    (hd : 2 ≤ max P.natDegree Q.natDegree)
    (hnotpoly2 : 1 ≤ (iterPair P Q 2).2.natDegree) :
    let d := max P.natDegree Q.natDegree
    let k := 6 * d
    1 ≤ (iterPair P Q k).2.natDegree ∧
    ∀ z : ℂ, (iterPair P Q k).2.eval z = 0 →
      4 * (iterPair P Q k).2.rootMultiplicity z < d ^ k := by
  set d := max P.natDegree Q.natDegree
  set k := 6 * d
  -- First show `∞` is neither a totally ramified fixed point nor in a totally ramified 2-cycle!
  have hno_fix : ¬ (evalP1 P Q none = none ∧ multP1 P Q none = d) := by
    rintro ⟨he, hm⟩
    have h2 := iterPair_props hcop (by omega) 2
    have he2 : evalP1 (iterPair P Q 2).1 (iterPair P Q 2).2 none = none := by
      rw [h2.2.2.1]; simp [he]
    have hm2 : multP1 (iterPair P Q 2).1 (iterPair P Q 2).2 none = d ^ 2 := by
      rw [h2.2.2.2, Finset.prod_range_succ, Finset.prod_range_one]; simp [he, hm, sq]
    unfold multP1 at hm2; rw [he2] at hm2
    have hP2_le : (iterPair P Q 2).1.natDegree ≤ d ^ 2 := by
      have hmax : max (iterPair P Q 2).1.natDegree (iterPair P Q 2).2.natDegree = d ^ 2 := h2.2.1
      rw [← hmax]; exact le_max_left _ _
    have hsub : (iterPair P Q 2).1.natDegree - (iterPair P Q 2).2.natDegree = d ^ 2 := hm2
    have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
    omega
  have hno_2cyc : ∀ α : ℂ,
      ¬ (evalP1 P Q none = some α ∧ evalP1 P Q (some α) = none ∧
         multP1 P Q none = d ∧ multP1 P Q (some α) = d) := by
    intro α ⟨he1, he2, hm1, hm2⟩
    have h2 := iterPair_props hcop (by omega) 2
    have hinf2 : evalP1 (iterPair P Q 2).1 (iterPair P Q 2).2 none = none := by
      rw [h2.2.2.1]; simp [he1, he2]
    have hminf2 : multP1 (iterPair P Q 2).1 (iterPair P Q 2).2 none = d ^ 2 := by
      rw [h2.2.2.2, Finset.prod_range_succ, Finset.prod_range_one]; simp [he1, hm1, hm2, sq]
    unfold multP1 at hminf2; rw [hinf2] at hminf2
    have hP2_le : (iterPair P Q 2).1.natDegree ≤ d ^ 2 := by
      have hmax : max (iterPair P Q 2).1.natDegree (iterPair P Q 2).2.natDegree = d ^ 2 := h2.2.1
      rw [← hmax]; exact le_max_left _ _
    have hsub : (iterPair P Q 2).1.natDegree - (iterPair P Q 2).2.natDegree = d ^ 2 := hminf2
    have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
    omega
  -- Key lemma: for ANY `p` with `(evalP1 P Q)^[k] p = none`, among ANY 3 consecutive points
  -- `p_j, p_{j+1}, p_{j+2}` (`j + 2 < k`), at least one has `multP1 ≤ d - 1`!
  have hthree : ∀ (p : Option ℂ) (j : ℕ), (evalP1 P Q)^[k] p = none → j + 2 < k →
      multP1 P Q ((evalP1 P Q)^[j] p) ≤ d - 1 ∨
      multP1 P Q ((evalP1 P Q)^[j + 1] p) ≤ d - 1 ∨
      multP1 P Q ((evalP1 P Q)^[j + 2] p) ≤ d - 1 := by
    intro p j hhit hj
    by_contra hall
    push_neg at hall
    rcases hall with ⟨ha, hb, hc⟩
    have hbounds := fun q => multP1_bounds hcop (by omega) q
    have ha_eq : multP1 P Q ((evalP1 P Q)^[j] p) = d := le_antisymm (hbounds _).2 (by omega)
    have hb_eq : multP1 P Q ((evalP1 P Q)^[j + 1] p) = d := le_antisymm (hbounds _).2 (by omega)
    have hc_eq : multP1 P Q ((evalP1 P Q)^[j + 2] p) = d := le_antisymm (hbounds _).2 (by omega)
    set q₀ := (evalP1 P Q)^[j] p
    set q₁ := (evalP1 P Q)^[j + 1] p
    set q₂ := (evalP1 P Q)^[j + 2] p
    have hq₁ : q₁ = evalP1 P Q q₀ := Function.iterate_succ_apply' _ j p
    have hq₂ : q₂ = evalP1 P Q q₁ := Function.iterate_succ_apply' _ (j + 1) p
    have hhit₀ : (evalP1 P Q)^[k - j] q₀ = none := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hhit]
    have hhit₁ : (evalP1 P Q)^[k - (j + 1)] q₁ = none := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hhit]
    -- Helper: if `f q = q`, then `f^[n] q = q` for all `n`.
    have hfix_iter : ∀ (q : Option ℂ) (n : ℕ), evalP1 P Q q = q → (evalP1 P Q)^[n] q = q := by
      intro q n hq; induction n with | zero => rfl | succ n ihn => rw [Function.iterate_succ_apply', ihn, hq]
    -- Helper: if `f q = q'` and `f q' = q`, then `f^[n] q ∈ {q, q'}` for all `n`.
    have h2cyc_iter : ∀ (q q' : Option ℂ) (n : ℕ), evalP1 P Q q = q' → evalP1 P Q q' = q →
        (evalP1 P Q)^[n] q = q ∨ (evalP1 P Q)^[n] q = q' := by
      intro q q' n h1 h2; induction n with
      | zero => left; rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply']
        rcases ihn with h | h
        · right; rw [h, h1]
        · left; rw [h, h2]
    rcases at_most_two_totally_ramified hcop hd q₀ q₁ q₂ ha_eq hb_eq hc_eq with h01 | h02 | h12
    · -- `q₀ = q₁`, so `q₀` is fixed, hence `q₀ = none`!
      have hfix : evalP1 P Q q₀ = q₀ := by rw [← hq₁, ← h01]
      have hq0_none : q₀ = none := by rw [← hfix_iter q₀ (k - j) hfix, hhit₀]
      rw [hq0_none] at hfix ha_eq
      exact hno_fix ⟨hfix, ha_eq⟩
    · -- `q₀ = q₂`, so `{q₀, q₁}` is a 2-cycle (or fixed point if `q₀ = q₁`)!
      have h1 : evalP1 P Q q₀ = q₁ := hq₁.symm
      have h2 : evalP1 P Q q₁ = q₀ := by rw [← hq₂, ← h02]
      rcases h2cyc_iter q₀ q₁ (k - j) h1 h2 with hq0 | hq1
      · have hq0_none : q₀ = none := by rw [← hq0, hhit₀]
        cases hq1c : q₁ with
        | none =>
          rw [hq0_none, hq1c] at h1; rw [hq0_none] at ha_eq
          exact hno_fix ⟨h1, ha_eq⟩
        | some α =>
          rw [hq0_none, hq1c] at h1 h2; rw [hq0_none] at ha_eq; rw [hq1c] at hb_eq
          exact hno_2cyc α ⟨h1, h2, ha_eq, hb_eq⟩
      · have hq1_none : q₁ = none := by rw [← hq1, hhit₀]
        cases hq0c : q₀ with
        | none =>
          rw [hq0c, hq1_none] at h1; rw [hq0c] at ha_eq
          exact hno_fix ⟨h1, ha_eq⟩
        | some α =>
          rw [hq0c, hq1_none] at h1 h2; rw [hq0c] at ha_eq; rw [hq1_none] at hb_eq
          exact hno_2cyc α ⟨h2, h1, hb_eq, ha_eq⟩
    · -- `q₁ = q₂`, so `q₁` is fixed, hence `q₁ = none`!
      have hfix : evalP1 P Q q₁ = q₁ := by rw [← hq₂, ← h12]
      have hq1_none : q₁ = none := by rw [← hfix_iter q₁ (k - (j + 1)) hfix, hhit₁]
      rw [hq1_none] at hfix hb_eq
      exact hno_fix ⟨hfix, hb_eq⟩
  -- For ANY `p` with `(evalP1 P Q)^[k] p = none`, `4 * multP1 (iterPair P Q k) p < d ^ k`!
  have hmult_lt : ∀ p : Option ℂ, (evalP1 P Q)^[k] p = none →
      4 * multP1 (iterPair P Q k).1 (iterPair P Q k).2 p < d ^ k := by
    intro p hhit
    have hk_props := iterPair_props hcop (by omega) k
    rw [hk_props.2.2.2 p]
    -- Group `range (6 * d)` into `2 * d` blocks of 3!
    have hprod_blocks : ∏ j ∈ Finset.range (6 * d), multP1 P Q ((evalP1 P Q)^[j] p) =
        ∏ b ∈ Finset.range (2 * d),
          (multP1 P Q ((evalP1 P Q)^[3 * b] p) *
           multP1 P Q ((evalP1 P Q)^[3 * b + 1] p) *
           multP1 P Q ((evalP1 P Q)^[3 * b + 2] p)) := by
      have hgen : ∀ n : ℕ, ∏ j ∈ Finset.range (3 * n), multP1 P Q ((evalP1 P Q)^[j] p) =
          ∏ b ∈ Finset.range n,
            (multP1 P Q ((evalP1 P Q)^[3 * b] p) *
             multP1 P Q ((evalP1 P Q)^[3 * b + 1] p) *
             multP1 P Q ((evalP1 P Q)^[3 * b + 2] p)) := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega,
            Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
            ihn, Finset.prod_range_succ]; ring
      simpa [show 3 * (2 * d) = 6 * d by ring] using hgen (2 * d)
    have hblock_le : ∀ b ∈ Finset.range (2 * d),
        multP1 P Q ((evalP1 P Q)^[3 * b] p) *
        multP1 P Q ((evalP1 P Q)^[3 * b + 1] p) *
        multP1 P Q ((evalP1 P Q)^[3 * b + 2] p) ≤ d ^ 2 * (d - 1) := by
      intro b hb
      have hb_lt : b < 2 * d := Finset.mem_range.mp hb
      have hbd := fun q => (multP1_bounds hcop (by omega) q).2
      rcases hthree p (3 * b) hhit (by omega) with h | h | h
      · calc _ ≤ (d - 1) * d * d := Nat.mul_le_mul (Nat.mul_le_mul h (hbd _)) (hbd _)
          _ = d ^ 2 * (d - 1) := by ring
      · calc _ ≤ d * (d - 1) * d := Nat.mul_le_mul (Nat.mul_le_mul (hbd _) h) (hbd _)
          _ = d ^ 2 * (d - 1) := by ring
      · calc _ ≤ d * d * (d - 1) := Nat.mul_le_mul (Nat.mul_le_mul (hbd _) (hbd _)) h
          _ = d ^ 2 * (d - 1) := by ring
    have hprod_le : ∏ j ∈ Finset.range (6 * d), multP1 P Q ((evalP1 P Q)^[j] p) ≤
        (d ^ 2 * (d - 1)) ^ (2 * d) := by
      rw [hprod_blocks]
      calc _ ≤ ∏ _b ∈ Finset.range (2 * d), (d ^ 2 * (d - 1)) := Finset.prod_le_prod' hblock_le
        _ = (d ^ 2 * (d - 1)) ^ (2 * d) := by simp
    -- Now prove `4 * (d^2 * (d - 1))^(2 * d) < d^(6 * d)`, i.e., `4 * (d - 1)^(2 * d) < d^(2 * d)`!
    -- By Bernoulli: `d^d = ((d - 1) + 1)^d > 2 * (d - 1)^d` for `d ≥ 2`, so `d^(2 * d) > 4 * (d - 1)^(2 * d)`!
    have hbern : 2 * (d - 1) ^ d < d ^ d := by
      have hgen : ∀ n : ℕ, 1 ≤ n → (d - 1) ^ n + n * (d - 1) ^ (n - 1) ≤ d ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ihn =>
          cases n with
          | zero => simp; omega
          | succ n' =>
            have hstep := ihn (by omega)
            have hd_eq : d = (d - 1) + 1 := by omega
            calc (d - 1) ^ (n' + 2) + (n' + 2) * (d - 1) ^ (n' + 1)
                = ((d - 1) ^ (n' + 1) + (n' + 1) * (d - 1) ^ n') * (d - 1) +
                  (d - 1) ^ (n' + 1) := by ring
              _ ≤ d ^ (n' + 1) * (d - 1) + d ^ (n' + 1) := by
                  refine Nat.add_le_add (Nat.mul_le_mul_right _ hstep) ?_
                  exact Nat.pow_le_pow_left (by omega) _
              _ = d ^ (n' + 1) * ((d - 1) + 1) := by ring
              _ = d ^ (n' + 2) := by rw [← hd_eq]; ring
      have h1 := hgen d (by omega)
      have hstrict : 2 * (d - 1) ^ d < (d - 1) ^ d + d * (d - 1) ^ (d - 1) := by
        have hpos : 0 < (d - 1) ^ (d - 1) := pow_pos (by omega) _
        have hpow : (d - 1) ^ d = (d - 1) * (d - 1) ^ (d - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow]
        have : (d - 1) * (d - 1) ^ (d - 1) < d * (d - 1) ^ (d - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
        omega
      omega
    have hsq : 4 * (d - 1) ^ (2 * d) < d ^ (2 * d) := by
      have h1 : (2 * (d - 1) ^ d) ^ 2 < (d ^ d) ^ 2 := Nat.pow_lt_pow_left hbern (by norm_num)
      calc 4 * (d - 1) ^ (2 * d) = (2 * (d - 1) ^ d) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
        _ < (d ^ d) ^ 2 := h1
        _ = d ^ (2 * d) := by rw [← pow_mul]; ring
    have hfinal : 4 * (d ^ 2 * (d - 1)) ^ (2 * d) < d ^ (6 * d) := by
      have hpos : 0 < d ^ (4 * d) := pow_pos (by omega) _
      calc 4 * (d ^ 2 * (d - 1)) ^ (2 * d)
          = d ^ (4 * d) * (4 * (d - 1) ^ (2 * d)) := by rw [mul_pow, ← pow_mul]; ring
        _ < d ^ (4 * d) * d ^ (2 * d) := Nat.mul_lt_mul_of_pos_left hsq hpos
        _ = d ^ (6 * d) := by rw [← pow_add]; congr 1; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 hprod_le) hfinal
  -- Deduce both conclusions from `hmult_lt`!
  have hk_props := iterPair_props hcop (by omega) k
  constructor
  · -- `1 ≤ (iterPair P Q k).2.natDegree`
    by_contra h0
    have hQ0 : (iterPair P Q k).2.natDegree = 0 := by change ¬ 1 ≤ (iterPair P Q k).2.natDegree at h0; omega
    have hP_deg : (iterPair P Q k).1.natDegree = d ^ k := by
      have hmax : max (iterPair P Q k).1.natDegree (iterPair P Q k).2.natDegree = d ^ k := hk_props.2.1
      rw [hQ0, max_eq_left (Nat.zero_le _)] at hmax
      exact hmax
    have hinf_hit : (evalP1 P Q)^[k] none = none := by
      rw [← hk_props.2.2.1 none]
      unfold evalP1
      rw [if_pos (by rw [hQ0, hP_deg]; exact Nat.one_le_pow k d (by omega))]
    have hlt := hmult_lt none hinf_hit
    have hm_eq : multP1 (iterPair P Q k).1 (iterPair P Q k).2 none = d ^ k := by
      unfold multP1
      have he : evalP1 (iterPair P Q k).1 (iterPair P Q k).2 none = none := by
        rw [hk_props.2.2.1 none]; exact hinf_hit
      rw [he, hP_deg, hQ0, Nat.sub_zero]
    rw [hm_eq] at hlt
    have hdk_pos : 0 < d ^ k := pow_pos (by omega) _
    omega
  · intro z hz
    change (iterPair P Q k).2.eval z = 0 at hz
    have hhit : (evalP1 P Q)^[k] (some z) = none := by
      rw [← hk_props.2.2.1 (some z)]
      simp only [evalP1, hz, ↓reduceIte]
    have hlt := hmult_lt (some z) hhit
    have hm_eq : multP1 (iterPair P Q k).1 (iterPair P Q k).2 (some z) =
        (iterPair P Q k).2.rootMultiplicity z := by
      unfold multP1
      have he : evalP1 (iterPair P Q k).1 (iterPair P Q k).2 (some z) = none := by
        rw [hk_props.2.2.1 (some z)]; exact hhit
      rw [he]
    rwa [hm_eq] at hlt

end ProjectiveDynamics

section ResultantAndHeights

/-- Integer homogenization of `P : Polynomial ℤ` of degree `≤ d` evaluated at `(u, v) : ℤ × ℤ`. -/
def homogEvalZ (P : Polynomial ℤ) (d : ℕ) (u v : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), P.coeff i * u ^ i * v ^ (d - i)

lemma homogEvalZ_cast_rat (P : Polynomial ℤ) (d : ℕ) (hP : P.natDegree ≤ d) (u v : ℤ) (hv : v ≠ 0) :
    (homogEvalZ P d u v : ℚ) = (v : ℚ) ^ d * (P.map (Int.castRingHom ℚ)).eval ((u : ℚ) / (v : ℚ)) := by
  simp only [homogEvalZ, Int.cast_sum, Int.cast_mul, Int.cast_pow]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_trans Polynomial.natDegree_map_le hP)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_map, Int.coe_castRingHom, div_pow]
  have hpow : (v : ℚ) ^ d = (v : ℚ) ^ i * (v : ℚ) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  rw [hpow]
  have hvi : (v : ℚ) ^ i ≠ 0 := pow_ne_zero i (by exact_mod_cast hv)
  field_simp [hvi]; ring

lemma homogEvalZ_cast_complex (P : Polynomial ℤ) (d : ℕ) (hP : P.natDegree ≤ d) (u v : ℤ) (hv : v ≠ 0) :
    (homogEvalZ P d u v : ℂ) = (v : ℂ) ^ d * (P.map (Int.castRingHom ℂ)).eval ((u : ℂ) / (v : ℂ)) := by
  simp only [homogEvalZ, Int.cast_sum, Int.cast_mul, Int.cast_pow]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_trans Polynomial.natDegree_map_le hP)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_map, Int.coe_castRingHom, div_pow]
  have hpow : (v : ℂ) ^ d = (v : ℂ) ^ i * (v : ℂ) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  rw [hpow]
  have hvi : (v : ℂ) ^ i ≠ 0 := pow_ne_zero i (by exact_mod_cast hv)
  field_simp [hvi]; ring

/-- Clear denominators of a pair `(P, Q) : Polynomial ℚ × Polynomial ℚ` into `(P₀, Q₀) : Polynomial ℤ × Polynomial ℤ`
with common positive integer scale `c > 0`. -/
lemma clear_denom_pair (P Q : Polynomial ℚ) :
    ∃ (c : ℤ) (P₀ Q₀ : Polynomial ℤ), 0 < c ∧
      P₀.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * P ∧
      Q₀.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * Q := by
  classical
  let c : ℤ := (∏ i ∈ P.support, ((P.coeff i).den : ℤ)) * (∏ i ∈ Q.support, ((Q.coeff i).den : ℤ))
  have hc : 0 < c := mul_pos
    (Finset.prod_pos fun i _ => by exact_mod_cast (P.coeff i).pos)
    (Finset.prod_pos fun i _ => by exact_mod_cast (Q.coeff i).pos)
  have hscale : ∀ (R : Polynomial ℚ) (m : ℤ),
      (∀ i ∈ R.support, ((R.coeff i).den : ℤ) ∣ m) →
      ∃ R₀ : Polynomial ℤ, R₀.map (Int.castRingHom ℚ) = Polynomial.C (m : ℚ) * R := by
    intro R m hm
    let R₀' : Polynomial ℤ :=
      ∑ i ∈ R.support, Polynomial.monomial i
        (if hi : i ∈ R.support then (R.coeff i).num * (hm i hi).choose else 0)
    refine ⟨R₀', ?_⟩
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [R₀', Polynomial.finset_sum_coeff]
    have hterm : ∑ k ∈ R.support, (Polynomial.monomial k
        (if hk : k ∈ R.support then (R.coeff k).num * (hm k hk).choose else 0)).coeff i =
        if hi : i ∈ R.support then (R.coeff i).num * (hm i hi).choose else 0 := by
      by_cases hi : i ∈ R.support
      · rw [dif_pos hi, Finset.sum_eq_single i]
        · simp [hi]
        · intro k _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro h; exact (h hi).elim
      · rw [dif_neg hi]
        apply Finset.sum_eq_zero; intro k hk
        have hne : k ≠ i := fun h => hi (h ▸ hk)
        simp [Polynomial.coeff_monomial, hne]
    rw [hterm]
    split_ifs with hi
    · have hspec : m = ((R.coeff i).den : ℤ) * (hm i hi).choose := (hm i hi).choose_spec
      have hmQ : (m : ℚ) = ((R.coeff i).den : ℚ) * ((hm i hi).choose : ℚ) := by exact_mod_cast hspec
      have hden_ne : ((R.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (R.coeff i).pos.ne'
      have hmul : ((R.coeff i).den : ℚ) * R.coeff i = ((R.coeff i).num : ℚ) := by
        calc ((R.coeff i).den : ℚ) * R.coeff i
            = ((R.coeff i).den : ℚ) * (((R.coeff i).num : ℚ) / ((R.coeff i).den : ℚ)) := by rw [Rat.num_div_den]
          _ = ((R.coeff i).num : ℚ) := mul_div_cancel₀ _ hden_ne
      simp only [Int.coe_castRingHom, Int.cast_mul, hmQ]
      rw [mul_assoc, mul_comm ((hm i hi).choose : ℚ), ← mul_assoc, hmul]
    · rw [Polynomial.not_mem_support_iff.mp hi, mul_zero, map_zero]
  obtain ⟨P₀, hP₀⟩ := hscale P c (fun i hi =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun k => ((P.coeff k).den : ℤ)) hi) _)
  obtain ⟨Q₀, hQ₀⟩ := hscale Q c (fun i hi =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k => ((Q.coeff k).den : ℤ)) hi) _)
  exact ⟨c, P₀, Q₀, hc, hP₀, hQ₀⟩

/-- **Resultant GCD & Lower-Bound Theorem** for any coprime `(P, Q)` over `ℚ` with `d = max deg ≥ 1`
and integer clearing `(P₀, Q₀)`!
1. There exists `R ≥ 1` such that for all coprime `(u, v) : ℤ × ℤ`,
   `Int.gcd (homogEvalZ P₀ d u v) (homogEvalZ Q₀ d u v) ∣ R`.
2. There exists `c₁ > 0` such that for all `r : ℚ` with `Q.eval r ≠ 0`,
   `c₁ * (max r.num.natAbs r.den : ℝ) ^ d ≤ (max (P.eval r / Q.eval r).num.natAbs (P.eval r / Q.eval r).den : ℝ)`. -/
private lemma resultant_bezout_identities {P Q : Polynomial ℚ} (hcop : IsCoprime P Q)
    (hd : 1 ≤ max P.natDegree Q.natDegree)
    {c : ℤ} {P₀ Q₀ : Polynomial ℤ} (hc : 0 < c)
    (hP₀ : P₀.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * P)
    (hQ₀ : Q₀.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * Q) :
    let d := max P.natDegree Q.natDegree
    ∃ (M₁ M₂ : ℕ) (R₁ R₂ : ℤ) (U₀ V₀ U'₀ V'₀ : Polynomial ℤ),
      d ≤ M₁ ∧ d ≤ M₂ ∧ 0 < R₁ ∧ 0 < R₂ ∧
      (∀ u v : ℤ,
        homogEvalZ U₀ (M₁ - d) u v * homogEvalZ P₀ d u v +
        homogEvalZ V₀ (M₁ - d) u v * homogEvalZ Q₀ d u v = R₁ * v ^ M₁) ∧
      (∀ u v : ℤ,
        homogEvalZ U'₀ (M₂ - d) v u * homogEvalZ P₀ d u v +
        homogEvalZ V'₀ (M₂ - d) v u * homogEvalZ Q₀ d u v = R₂ * u ^ M₂) := by
  set d := max P.natDegree Q.natDegree
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hP₀_deg : P₀.natDegree = P.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective P₀
    rw [hP₀, Polynomial.natDegree_C_mul hcQ] at h1; exact h1.symm
  have hQ₀_deg : Q₀.natDegree = Q.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective Q₀
    rw [hQ₀, Polynomial.natDegree_C_mul hcQ] at h1; exact h1.symm
  have hP₀_le : P₀.natDegree ≤ d := by rw [hP₀_deg]; exact le_max_left _ _
  have hQ₀_le : Q₀.natDegree ≤ d := by rw [hQ₀_deg]; exact le_max_right _ _
  -- Step 1: Bezout for `(P, Q)` ⇒ homogenized integer identity `U_hom * Φ + V_hom * Ψ = R₁ * v^M₁`!
  obtain ⟨U, V, hUV⟩ := id hcop
  obtain ⟨c₁Z, U₀, V₀, hc₁Z, hU₀, hV₀⟩ := clear_denom_pair U V
  let M₁ : ℕ := max (U₀.natDegree + d) (V₀.natDegree + d)
  let R₁ : ℤ := c₁Z * c
  have hR₁_pos : 0 < R₁ := mul_pos hc₁Z hc
  have hbez1 : ∀ u v : ℤ,
      homogEvalZ U₀ (M₁ - d) u v * homogEvalZ P₀ d u v +
      homogEvalZ V₀ (M₁ - d) u v * homogEvalZ Q₀ d u v = R₁ * v ^ M₁ := by
    intro u v
    by_cases hv : v = 0
    · subst hv
      -- Both sides vanish at `v = 0` when `M₁ > d`? Wait: what if `U₀` has degree `M₁ - d`?
      -- Even simpler: prove the identity as a polynomial identity in `ℤ` evaluated at `(u, v)`, or
      -- note for `v = 0` we can check `U₀.coeff (M₁ - d) * P₀.coeff d + V₀.coeff (M₁ - d) * Q₀.coeff d = 0`!
      -- Wait: `U₀ * P₀ + V₀ * Q₀ = C R₁` has degree `0 < M₁` (since `M₁ ≥ d ≥ 1`)!
      have hpolyZ : U₀ * P₀ + V₀ * Q₀ = Polynomial.C R₁ := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
          hU₀, hV₀, hP₀, hQ₀]
        have : Polynomial.C (c₁Z : ℚ) * U * (Polynomial.C (c : ℚ) * P) +
            Polynomial.C (c₁Z : ℚ) * V * (Polynomial.C (c : ℚ) * Q) =
            Polynomial.C ((c₁Z * c : ℤ) : ℚ) * (U * P + V * Q) := by
          simp only [Int.cast_mul, map_mul]; ring
        rw [this, hUV, mul_one]; simp [R₁]
      have hcoeff_top : (U₀ * P₀ + V₀ * Q₀).coeff M₁ = 0 := by
        rw [hpolyZ, Polynomial.coeff_C, if_neg (by omega)]
      have hU_le : U₀.natDegree ≤ M₁ - d := by omega
      have hV_le : V₀.natDegree ≤ M₁ - d := by omega
      have hsum : M₁ - d + d = M₁ := by omega
      have h1 : homogEvalZ U₀ (M₁ - d) u 0 = U₀.coeff (M₁ - d) * u ^ (M₁ - d) := by
        unfold homogEvalZ; rw [Finset.sum_eq_single (M₁ - d)]
        · simp
        · intro i hi hne; have : i < M₁ - d := by have := Finset.mem_range.mp hi; omega
          rw [zero_pow (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      have h2 : homogEvalZ P₀ d u 0 = P₀.coeff d * u ^ d := by
        unfold homogEvalZ; rw [Finset.sum_eq_single d]
        · simp
        · intro i hi hne; have : i < d := by have := Finset.mem_range.mp hi; omega
          rw [zero_pow (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      have h3 : homogEvalZ V₀ (M₁ - d) u 0 = V₀.coeff (M₁ - d) * u ^ (M₁ - d) := by
        unfold homogEvalZ; rw [Finset.sum_eq_single (M₁ - d)]
        · simp
        · intro i hi hne; have : i < M₁ - d := by have := Finset.mem_range.mp hi; omega
          rw [zero_pow (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      have h4 : homogEvalZ Q₀ d u 0 = Q₀.coeff d * u ^ d := by
        unfold homogEvalZ; rw [Finset.sum_eq_single d]
        · simp
        · intro i hi hne; have : i < d := by have := Finset.mem_range.mp hi; omega
          rw [zero_pow (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      rw [h1, h2, h3, h4, zero_pow (by omega), mul_zero]
      have hc0 : U₀.coeff (M₁ - d) * P₀.coeff d + V₀.coeff (M₁ - d) * Q₀.coeff d = 0 := by
        rw [Polynomial.coeff_add, ← hsum,
          coeff_mul_add_of_natDegree_le hU_le hP₀_le,
          coeff_mul_add_of_natDegree_le hV_le hQ₀_le] at hcoeff_top
        exact hcoeff_top
      calc U₀.coeff (M₁ - d) * u ^ (M₁ - d) * (P₀.coeff d * u ^ d) +
            V₀.coeff (M₁ - d) * u ^ (M₁ - d) * (Q₀.coeff d * u ^ d)
          = (U₀.coeff (M₁ - d) * P₀.coeff d + V₀.coeff (M₁ - d) * Q₀.coeff d) * (u ^ (M₁ - d) * u ^ d) := by ring
        _ = 0 := by rw [hc0, zero_mul]
    · apply Int.cast_injective (α := ℚ)
      push_cast
      rw [homogEvalZ_cast_rat U₀ (M₁ - d) (by omega) u v hv,
        homogEvalZ_cast_rat P₀ d hP₀_le u v hv,
        homogEvalZ_cast_rat V₀ (M₁ - d) (by omega) u v hv,
        homogEvalZ_cast_rat Q₀ d hQ₀_le u v hv,
        hU₀, hV₀, hP₀, hQ₀]
      have hpow : (v : ℚ) ^ (M₁ - d) * (v : ℚ) ^ d = (v : ℚ) ^ M₁ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hev := congr_arg (Polynomial.eval ((u : ℚ) / (v : ℚ))) hUV
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hev
      simp only [Polynomial.eval_mul, Polynomial.eval_C, R₁, Int.cast_mul]
      calc (v : ℚ) ^ (M₁ - d) * ((c₁Z : ℚ) * U.eval ((u : ℚ) / (v : ℚ))) *
            ((v : ℚ) ^ d * ((c : ℚ) * P.eval ((u : ℚ) / (v : ℚ)))) +
            (v : ℚ) ^ (M₁ - d) * ((c₁Z : ℚ) * V.eval ((u : ℚ) / (v : ℚ))) *
            ((v : ℚ) ^ d * ((c : ℚ) * Q.eval ((u : ℚ) / (v : ℚ))))
          = ((c₁Z : ℚ) * (c : ℚ)) * ((v : ℚ) ^ (M₁ - d) * (v : ℚ) ^ d) *
            (U.eval ((u : ℚ) / (v : ℚ)) * P.eval ((u : ℚ) / (v : ℚ)) +
             V.eval ((u : ℚ) / (v : ℚ)) * Q.eval ((u : ℚ) / (v : ℚ))) := by ring
        _ = (c₁Z : ℚ) * (c : ℚ) * (v : ℚ) ^ M₁ := by rw [hpow, hev, mul_one]
  -- Step 2: Reversed polynomials `(P*, Q*)` are ALSO coprime over `ℚ` (check over `ℂ`!) ⇒ `U'_hom * Φ + V'_hom * Ψ = R₂ * u^M₂`!
  let revPoly : Polynomial ℚ → Polynomial ℚ := fun F =>
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (F.coeff (d - i)) * Polynomial.X ^ i
  have hrev_cop : IsCoprime (revPoly P) (revPoly Q) := by
    -- Show over `ℂ` that `revPoly P` and `revPoly Q` have no common root!
    have hcopC : IsCoprime ((revPoly P).map (algebraMap ℚ ℂ)) ((revPoly Q).map (algebraMap ℚ ℂ)) := by
      rw [coprime_iff_no_common_root]
      intro z ⟨hPz, hQz⟩
      have hev_rev : ∀ F : Polynomial ℚ, F.natDegree ≤ d →
          ((revPoly F).map (algebraMap ℚ ℂ)).eval z =
            ∑ i ∈ Finset.range (d + 1), (F.coeff i : ℂ) * z ^ (d - i) := by
        intro F _
        simp only [revPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, eq_ratCast]
        rw [← Finset.sum_range_reflect (fun i => (F.coeff (d - i) : ℂ) * z ^ i) (d + 1)]
        apply Finset.sum_congr rfl; intro i hi
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [show d - (d - i) = i by omega]
      rw [hev_rev P (le_max_left _ _)] at hPz
      rw [hev_rev Q (le_max_right _ _)] at hQz
      by_cases hz0 : z = 0
      · subst hz0
        have hPtop : (P.coeff d : ℂ) = 0 := by
          rw [Finset.sum_eq_single d] at hPz
          · simpa using hPz
          · intro i hi hne; have : i < d := by have := Finset.mem_range.mp hi; omega
            rw [zero_pow (by omega), mul_zero]
          · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
        have hQtop : (Q.coeff d : ℂ) = 0 := by
          rw [Finset.sum_eq_single d] at hQz
          · simpa using hQz
          · intro i hi hne; have : i < d := by have := Finset.mem_range.mp hi; omega
            rw [zero_pow (by omega), mul_zero]
          · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
        have hcop_C : IsCoprime (P.map (algebraMap ℚ ℂ)) (Q.map (algebraMap ℚ ℂ)) :=
          isCoprime_map_hom (Polynomial.mapRingHom (algebraMap ℚ ℂ)) hcop
        have htop_ne := pair_coeff_top_ne_zero hcop_C
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at htop_ne
        rcases htop_ne with h | h
        · rw [Polynomial.coeff_map] at h; exact h hPtop
        · rw [Polynomial.coeff_map] at h; exact h hQtop
      · have hPinv : (P.map (algebraMap ℚ ℂ)).eval z⁻¹ = 0 := by
          have h1 : z ^ d * (P.map (algebraMap ℚ ℂ)).eval z⁻¹ =
              ∑ i ∈ Finset.range (d + 1), (P.coeff i : ℂ) * z ^ (d - i) := by
            have hdegP : (P.map (algebraMap ℚ ℂ)).natDegree < d + 1 := by
              rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
              exact Nat.lt_succ_of_le (le_max_left _ _)
            rw [Polynomial.eval_eq_sum_range' hdegP, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i hi
            have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Polynomial.coeff_map, inv_pow, eq_ratCast]
            have hpow : z ^ d = z ^ i * z ^ (d - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
            rw [hpow]; field_simp [pow_ne_zero i hz0]; ring
          exact (mul_eq_zero.mp (h1.trans hPz)).resolve_left (pow_ne_zero d hz0)
        have hQinv : (Q.map (algebraMap ℚ ℂ)).eval z⁻¹ = 0 := by
          have h1 : z ^ d * (Q.map (algebraMap ℚ ℂ)).eval z⁻¹ =
              ∑ i ∈ Finset.range (d + 1), (Q.coeff i : ℂ) * z ^ (d - i) := by
            have hdegQ : (Q.map (algebraMap ℚ ℂ)).natDegree < d + 1 := by
              rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
              exact Nat.lt_succ_of_le (le_max_right _ _)
            rw [Polynomial.eval_eq_sum_range' hdegQ, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i hi
            have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Polynomial.coeff_map, inv_pow, eq_ratCast]
            have hpow : z ^ d = z ^ i * z ^ (d - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
            rw [hpow]; field_simp [pow_ne_zero i hz0]; ring
          exact (mul_eq_zero.mp (h1.trans hQz)).resolve_left (pow_ne_zero d hz0)
        exact (coprime_iff_no_common_root _ _).mp
          (isCoprime_map_hom (Polynomial.mapRingHom (algebraMap ℚ ℂ)) hcop) z⁻¹ ⟨hPinv, hQinv⟩
    -- Coprime over `ℂ` implies coprime over `ℚ` (via `EuclideanDomain.gcd`)!
    rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnu
    let g := EuclideanDomain.gcd (revPoly P) (revPoly Q)
    have hdvd1 : g.map (algebraMap ℚ ℂ) ∣ (revPoly P).map (algebraMap ℚ ℂ) :=
      Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_left _ _)
    have hdvd2 : g.map (algebraMap ℚ ℂ) ∣ (revPoly Q).map (algebraMap ℚ ℂ) :=
      Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_right _ _)
    have hunitC : IsUnit (g.map (algebraMap ℚ ℂ)) := hcopC.isUnit_of_dvd' hdvd1 hdvd2
    have hdeg0 : g.natDegree = 0 := by
      have := Polynomial.natDegree_eq_zero_of_isUnit hunitC
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at this
    have hg_ne : g ≠ 0 := by
      intro h0; rw [h0, Polynomial.map_zero] at hunitC; exact not_isUnit_zero hunitC
    exact hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hg_ne, hdeg0]; rfl))
  -- Apply Bezout to `(revPoly P, revPoly Q)` to get `U'_hom * Φ + V'_hom * Ψ = R₂ * u^M₂`!
  rcases hrev_cop with ⟨U', V', hUV'⟩
  obtain ⟨c₂Z, U'₀, V'₀, hc₂Z, hU'₀, hV'₀⟩ := clear_denom_pair U' V'
  let M₂ : ℕ := max (U'₀.natDegree + d) (V'₀.natDegree + d)
  let R₂ : ℤ := c₂Z * c
  have hR₂_pos : 0 < R₂ := mul_pos hc₂Z hc
  let revHomog : Polynomial ℤ → ℕ → ℤ → ℤ → ℤ := fun F e u v => homogEvalZ F e v u
  have hbez2 : ∀ u v : ℤ,
      revHomog U'₀ (M₂ - d) u v * homogEvalZ P₀ d u v +
      revHomog V'₀ (M₂ - d) u v * homogEvalZ Q₀ d u v = R₂ * u ^ M₂ := by
    intro u v
    -- Note `homogEvalZ P₀ d u v = homogEvalZ (revPolyZ P₀) d v u`!
    let P₀rev : Polynomial ℤ := ∑ i ∈ Finset.range (d + 1), Polynomial.C (P₀.coeff (d - i)) * Polynomial.X ^ i
    let Q₀rev : Polynomial ℤ := ∑ i ∈ Finset.range (d + 1), Polynomial.C (Q₀.coeff (d - i)) * Polynomial.X ^ i
    have hP₀rev_map : P₀rev.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * revPoly P := by
      simp only [P₀rev, revPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have hc_eq : ((P₀.coeff (d - i) : ℤ) : ℚ) = (c : ℚ) * P.coeff (d - i) := by
        have := congr_arg (fun f : Polynomial ℚ => f.coeff (d - i)) hP₀
        simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using this
      simp only [Int.coe_castRingHom, hc_eq, map_mul]; ring
    have hQ₀rev_map : Q₀rev.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * revPoly Q := by
      simp only [Q₀rev, revPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have hc_eq : ((Q₀.coeff (d - i) : ℤ) : ℚ) = (c : ℚ) * Q.coeff (d - i) := by
        have := congr_arg (fun f : Polynomial ℚ => f.coeff (d - i)) hQ₀
        simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using this
      simp only [Int.coe_castRingHom, hc_eq, map_mul]; ring
    have hP₀rev_deg : P₀rev.natDegree ≤ d := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun i hi => ?_⟩
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hQ₀rev_deg : Q₀rev.natDegree ≤ d := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun i hi => ?_⟩
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hP_swap : homogEvalZ P₀ d u v = homogEvalZ P₀rev d v u := by
      unfold homogEvalZ
      rw [← Finset.sum_range_reflect (fun i => P₀.coeff i * u ^ i * v ^ (d - i)) (d + 1)]
      apply Finset.sum_congr rfl; intro i hi
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcoeff : P₀rev.coeff i = P₀.coeff (d - i) := by
        simp only [P₀rev, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exact (h hi).elim
      have hidx : d + 1 - 1 - i = d - i := by omega
      rw [hidx, hcoeff, show d - (d - i) = i by omega]; ring
    have hQ_swap : homogEvalZ Q₀ d u v = homogEvalZ Q₀rev d v u := by
      unfold homogEvalZ
      rw [← Finset.sum_range_reflect (fun i => Q₀.coeff i * u ^ i * v ^ (d - i)) (d + 1)]
      apply Finset.sum_congr rfl; intro i hi
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcoeff : Q₀rev.coeff i = Q₀.coeff (d - i) := by
        simp only [Q₀rev, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exact (h hi).elim
      have hidx : d + 1 - 1 - i = d - i := by omega
      rw [hidx, hcoeff, show d - (d - i) = i by omega]; ring
    rw [hP_swap, hQ_swap]
    by_cases hu : u = 0
    · subst hu
      have hpolyZ : U'₀ * P₀rev + V'₀ * Q₀rev = Polynomial.C R₂ := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
          hU'₀, hV'₀, hP₀rev_map, hQ₀rev_map]
        have : Polynomial.C (c₂Z : ℚ) * U' * (Polynomial.C (c : ℚ) * revPoly P) +
            Polynomial.C (c₂Z : ℚ) * V' * (Polynomial.C (c : ℚ) * revPoly Q) =
            Polynomial.C ((c₂Z * c : ℤ) : ℚ) * (U' * revPoly P + V' * revPoly Q) := by
          simp only [Int.cast_mul, map_mul]; ring
        rw [this, hUV', mul_one]; simp [R₂]
      have hcoeff_top : (U'₀ * P₀rev + V'₀ * Q₀rev).coeff M₂ = 0 := by
        rw [hpolyZ, Polynomial.coeff_C, if_neg (by omega)]
      have hU_le : U'₀.natDegree ≤ M₂ - d := by omega
      have hV_le : V'₀.natDegree ≤ M₂ - d := by omega
      have hsum : M₂ - d + d = M₂ := by omega
      have h1 : revHomog U'₀ (M₂ - d) 0 v = U'₀.coeff (M₂ - d) * v ^ (M₂ - d) := by
        simp only [revHomog, homogEvalZ]; rw [Finset.sum_eq_single (M₂ - d)]
        · simp
        · intro i hi hne; have : i < M₂ - d := by have := Finset.mem_range.mp hi; omega
          rw [zero_pow (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      have h2 : homogEvalZ P₀rev d v 0 = P₀rev.coeff d * v ^ d := by
        unfold homogEvalZ; rw [Finset.sum_eq_single d]
        · simp
        · intro i hi hne; have : i < d := by have := Finset.mem_range.mp hi; omega
          rw [zero_pow (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      have h3 : revHomog V'₀ (M₂ - d) 0 v = V'₀.coeff (M₂ - d) * v ^ (M₂ - d) := by
        simp only [revHomog, homogEvalZ]; rw [Finset.sum_eq_single (M₂ - d)]
        · simp
        · intro i hi hne; have : i < M₂ - d := by have := Finset.mem_range.mp hi; omega
          rw [zero_pow (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      have h4 : homogEvalZ Q₀rev d v 0 = Q₀rev.coeff d * v ^ d := by
        unfold homogEvalZ; rw [Finset.sum_eq_single d]
        · simp
        · intro i hi hne; have : i < d := by have := Finset.mem_range.mp hi; omega
          rw [zero_pow (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
      rw [h1, h2, h3, h4, zero_pow (by omega), mul_zero]
      have hc0 : U'₀.coeff (M₂ - d) * P₀rev.coeff d + V'₀.coeff (M₂ - d) * Q₀rev.coeff d = 0 := by
        rw [Polynomial.coeff_add, ← hsum,
          coeff_mul_add_of_natDegree_le hU_le hP₀rev_deg,
          coeff_mul_add_of_natDegree_le hV_le hQ₀rev_deg] at hcoeff_top
        exact hcoeff_top
      calc U'₀.coeff (M₂ - d) * v ^ (M₂ - d) * (P₀rev.coeff d * v ^ d) +
            V'₀.coeff (M₂ - d) * v ^ (M₂ - d) * (Q₀rev.coeff d * v ^ d)
          = (U'₀.coeff (M₂ - d) * P₀rev.coeff d + V'₀.coeff (M₂ - d) * Q₀rev.coeff d) * (v ^ (M₂ - d) * v ^ d) := by ring
        _ = 0 := by rw [hc0, zero_mul]
    · apply Int.cast_injective (α := ℚ)
      push_cast
      simp only [revHomog]
      rw [homogEvalZ_cast_rat U'₀ (M₂ - d) (by omega) v u hu,
        homogEvalZ_cast_rat P₀rev d hP₀rev_deg v u hu,
        homogEvalZ_cast_rat V'₀ (M₂ - d) (by omega) v u hu,
        homogEvalZ_cast_rat Q₀rev d hQ₀rev_deg v u hu,
        hU'₀, hV'₀, hP₀rev_map, hQ₀rev_map]
      have hpow : (u : ℚ) ^ (M₂ - d) * (u : ℚ) ^ d = (u : ℚ) ^ M₂ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hev := congr_arg (Polynomial.eval ((v : ℚ) / (u : ℚ))) hUV'
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hev
      simp only [Polynomial.eval_mul, Polynomial.eval_C, R₂, Int.cast_mul]
      calc (u : ℚ) ^ (M₂ - d) * ((c₂Z : ℚ) * U'.eval ((v : ℚ) / (u : ℚ))) *
            ((u : ℚ) ^ d * ((c : ℚ) * (revPoly P).eval ((v : ℚ) / (u : ℚ)))) +
            (u : ℚ) ^ (M₂ - d) * ((c₂Z : ℚ) * V'.eval ((v : ℚ) / (u : ℚ))) *
            ((u : ℚ) ^ d * ((c : ℚ) * (revPoly Q).eval ((v : ℚ) / (u : ℚ))))
          = ((c₂Z : ℚ) * (c : ℚ)) * ((u : ℚ) ^ (M₂ - d) * (u : ℚ) ^ d) *
            (U'.eval ((v : ℚ) / (u : ℚ)) * (revPoly P).eval ((v : ℚ) / (u : ℚ)) +
             V'.eval ((v : ℚ) / (u : ℚ)) * (revPoly Q).eval ((v : ℚ) / (u : ℚ))) := by ring
        _ = (c₂Z : ℚ) * (c : ℚ) * (u : ℚ) ^ M₂ := by rw [hpow, hev, mul_one]
  exact ⟨M₁, M₂, R₁, R₂, U₀, V₀, U'₀, V'₀, by omega, by omega, hR₁_pos, hR₂_pos, hbez1, hbez2⟩

theorem resultant_gcd_and_height_bound {P Q : Polynomial ℚ} (hcop : IsCoprime P Q)
    (hd : 1 ≤ max P.natDegree Q.natDegree)
    {c : ℤ} {P₀ Q₀ : Polynomial ℤ} (hc : 0 < c)
    (hP₀ : P₀.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * P)
    (hQ₀ : Q₀.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * Q) :
    let d := max P.natDegree Q.natDegree
    (∃ R : ℕ, 1 ≤ R ∧ ∀ u v : ℤ, IsCoprime u v →
      Int.gcd (homogEvalZ P₀ d u v) (homogEvalZ Q₀ d u v) ∣ R) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ r : ℚ, Q.eval r ≠ 0 →
      c₁ * ((max r.num.natAbs r.den : ℕ) : ℝ) ^ d ≤
        ((max (P.eval r / Q.eval r).num.natAbs (P.eval r / Q.eval r).den : ℕ) : ℝ)) := by
  set d := max P.natDegree Q.natDegree
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hP₀_le : P₀.natDegree ≤ d := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective P₀
    rw [hP₀, Polynomial.natDegree_C_mul hcQ] at h1; rw [← h1]; exact le_max_left _ _
  have hQ₀_le : Q₀.natDegree ≤ d := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective Q₀
    rw [hQ₀, Polynomial.natDegree_C_mul hcQ] at h1; rw [← h1]; exact le_max_right _ _
  obtain ⟨M₁, M₂, R₁, R₂, U₀, V₀, U'₀, V'₀, hM₁_ge, hM₂_ge, hR₁_pos, hR₂_pos, hbez1, hbez2⟩ :=
    resultant_bezout_identities hcop hd hc hP₀ hQ₀
  let revHomog : Polynomial ℤ → ℕ → ℤ → ℤ → ℤ := fun F e u v => homogEvalZ F e v u
  -- Conclusion 1: `gcd(Φ, Ψ) ∣ R₁.natAbs * R₂.natAbs`!
  let R : ℕ := R₁.natAbs * R₂.natAbs
  have hR_pos : 1 ≤ R := Nat.mul_pos (Int.natAbs_pos.mpr hR₁_pos.ne') (Int.natAbs_pos.mpr hR₂_pos.ne')
  have hgcd_dvd : ∀ u v : ℤ, IsCoprime u v →
      Int.gcd (homogEvalZ P₀ d u v) (homogEvalZ Q₀ d u v) ∣ R := by
    intro u v hcop_uv
    set g := Int.gcd (homogEvalZ P₀ d u v) (homogEvalZ Q₀ d u v)
    have hg1 : (g : ℤ) ∣ homogEvalZ P₀ d u v := Int.gcd_dvd_left
    have hg2 : (g : ℤ) ∣ homogEvalZ Q₀ d u v := Int.gcd_dvd_right
    have hdvd_v : (g : ℤ) ∣ R₁ * v ^ M₁ := by
      rw [← hbez1 u v]
      exact dvd_add (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
    have hdvd_u : (g : ℤ) ∣ R₂ * u ^ M₂ := by
      rw [← hbez2 u v]
      exact dvd_add (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
    -- Since `IsCoprime u v`, `IsCoprime (u^M₂) (v^M₁)` ⇒ `∃ a b, a * u^M₂ + b * v^M₁ = 1`!
    rcases (hcop_uv.pow (m := M₂) (n := M₁)) with ⟨a, b, hab⟩
    have hdvd_R : (g : ℤ) ∣ R₁ * R₂ := by
      have heq : R₁ * R₂ = a * R₁ * (R₂ * u ^ M₂) + b * R₂ * (R₁ * v ^ M₁) := by
        calc R₁ * R₂ = R₁ * R₂ * (a * u ^ M₂ + b * v ^ M₁) := by rw [hab, mul_one]
          _ = a * R₁ * (R₂ * u ^ M₂) + b * R₂ * (R₁ * v ^ M₁) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_u _) (dvd_mul_of_dvd_right hdvd_v _)
    have hnat : g ∣ (R₁ * R₂).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hdvd_R
    simpa [R, Int.natAbs_mul] using hnat
  -- Conclusion 2: Height lower bound `c₁ * H(r)^d ≤ H(P(r)/Q(r))`!
  refine ⟨⟨R, hR_pos, hgcd_dvd⟩, ?_⟩
  let K₁ : ℕ := (∑ i ∈ Finset.range (M₁ - d + 1), (U₀.coeff i).natAbs) +
                (∑ i ∈ Finset.range (M₁ - d + 1), (V₀.coeff i).natAbs) + 1
  let K₂ : ℕ := (∑ i ∈ Finset.range (M₂ - d + 1), (U'₀.coeff i).natAbs) +
                (∑ i ∈ Finset.range (M₂ - d + 1), (V'₀.coeff i).natAbs) + 1
  let K : ℕ := max K₁ K₂
  have hK_pos : 1 ≤ K := le_trans (by omega : 1 ≤ K₁) (le_max_left _ _)
  let c₁ : ℝ := 1 / ((R : ℝ) * (K : ℝ))
  refine ⟨c₁, by positivity, ?_⟩
  intro r hQr
  let u : ℤ := r.num
  let v : ℤ := (r.den : ℤ)
  have hv_ne : v ≠ 0 := by dsimp only [v]; exact_mod_cast r.pos.ne'
  have hcop_uv : IsCoprime u v := Int.isCoprime_iff_nat_coprime.mpr r.reduced
  set Φ := homogEvalZ P₀ d u v
  set Ψ := homogEvalZ Q₀ d u v
  set H := max r.num.natAbs r.den
  have hH_pos : 1 ≤ H := le_trans r.pos (le_max_right _ _)
  -- Helper: `|homogEvalZ F e x y| ≤ (∑ |F.coeff i|) * H^e`.
  have hhomog_bd : ∀ (F : Polynomial ℤ) (e : ℕ) (x y : ℤ),
      x.natAbs ≤ H → y.natAbs ≤ H →
      (homogEvalZ F e x y).natAbs ≤ (∑ i ∈ Finset.range (e + 1), (F.coeff i).natAbs) * H ^ e := by
    intro F e x y hx hy
    unfold homogEvalZ
    refine le_trans (FX96Mod1.finset_natAbs_sum_le _ _) ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro i hi
    have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, mul_assoc]
    apply Nat.mul_le_mul_left
    calc x.natAbs ^ i * y.natAbs ^ (e - i)
        ≤ H ^ i * H ^ (e - i) := Nat.mul_le_mul (Nat.pow_le_pow_left hx i) (Nat.pow_le_pow_left hy (e - i))
      _ = H ^ e := by rw [← pow_add, Nat.add_sub_of_le hi_le]
  -- From `hbez1` and `hbez2`, bound `H^d ≤ K * max(|Φ|, |Ψ|)`!
  have hmax_ge : H ^ d ≤ K * max Φ.natAbs Ψ.natAbs := by
    rcases max_choice r.num.natAbs r.den with hH_eq | hH_eq
    · -- `H = u.natAbs`: use `hbez2`!
      have hH_u : H = u.natAbs := hH_eq
      have h1 : (R₂ * u ^ M₂).natAbs ≤ K₂ * H ^ (M₂ - d) * max Φ.natAbs Ψ.natAbs := by
        rw [← hbez2 u v]
        have huH : u.natAbs ≤ H := le_max_left _ _
        have hvH : v.natAbs ≤ H := le_max_right r.num.natAbs r.den
        calc (revHomog U'₀ (M₂ - d) u v * Φ + revHomog V'₀ (M₂ - d) u v * Ψ).natAbs
            ≤ (revHomog U'₀ (M₂ - d) u v).natAbs * Φ.natAbs +
              (revHomog V'₀ (M₂ - d) u v).natAbs * Ψ.natAbs := by
              rw [← Int.natAbs_mul, ← Int.natAbs_mul]; exact Int.natAbs_add_le _ _
          _ ≤ ((∑ i ∈ Finset.range (M₂ - d + 1), (U'₀.coeff i).natAbs) * H ^ (M₂ - d)) * max Φ.natAbs Ψ.natAbs +
              ((∑ i ∈ Finset.range (M₂ - d + 1), (V'₀.coeff i).natAbs) * H ^ (M₂ - d)) * max Φ.natAbs Ψ.natAbs :=
              Nat.add_le_add (Nat.mul_le_mul (hhomog_bd U'₀ (M₂ - d) v u hvH huH) (le_max_left _ _))
                (Nat.mul_le_mul (hhomog_bd V'₀ (M₂ - d) v u hvH huH) (le_max_right _ _))
          _ ≤ K₂ * H ^ (M₂ - d) * max Φ.natAbs Ψ.natAbs := by
              have : ((∑ i ∈ Finset.range (M₂ - d + 1), (U'₀.coeff i).natAbs) +
                (∑ i ∈ Finset.range (M₂ - d + 1), (V'₀.coeff i).natAbs)) ≤ K₂ := by omega
              have hfactor : ((∑ i ∈ Finset.range (M₂ - d + 1), (U'₀.coeff i).natAbs) * H ^ (M₂ - d)) * max Φ.natAbs Ψ.natAbs +
                  ((∑ i ∈ Finset.range (M₂ - d + 1), (V'₀.coeff i).natAbs) * H ^ (M₂ - d)) * max Φ.natAbs Ψ.natAbs =
                  ((∑ i ∈ Finset.range (M₂ - d + 1), (U'₀.coeff i).natAbs) +
                   (∑ i ∈ Finset.range (M₂ - d + 1), (V'₀.coeff i).natAbs)) * (H ^ (M₂ - d) * max Φ.natAbs Ψ.natAbs) := by ring
              rw [hfactor, mul_assoc]; exact Nat.mul_le_mul_right _ this
      have hR2_1 : 1 ≤ R₂.natAbs := Int.natAbs_pos.mpr hR₂_pos.ne'
      have hLHS : H ^ (M₂ - d) * H ^ d ≤ (R₂ * u ^ M₂).natAbs := by
        rw [← pow_add, Nat.sub_add_cancel (by omega), Int.natAbs_mul, Int.natAbs_pow, hH_u]
        exact Nat.le_mul_of_pos_left _ hR2_1
      have hmul_le : H ^ (M₂ - d) * H ^ d ≤ H ^ (M₂ - d) * (K * max Φ.natAbs Ψ.natAbs) := by
        calc H ^ (M₂ - d) * H ^ d ≤ K₂ * H ^ (M₂ - d) * max Φ.natAbs Ψ.natAbs := le_trans hLHS h1
          _ ≤ K * H ^ (M₂ - d) * max Φ.natAbs Ψ.natAbs :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
          _ = H ^ (M₂ - d) * (K * max Φ.natAbs Ψ.natAbs) := by ring
      exact Nat.le_of_mul_le_mul_left hmul_le (pow_pos hH_pos _)
    · -- `H = v.natAbs`: use `hbez1`!
      have hH_v : H = r.den := hH_eq
      have h1 : (R₁ * v ^ M₁).natAbs ≤ K₁ * H ^ (M₁ - d) * max Φ.natAbs Ψ.natAbs := by
        rw [← hbez1 u v]
        have huH : u.natAbs ≤ H := le_max_left _ _
        have hvH : v.natAbs ≤ H := le_max_right r.num.natAbs r.den
        calc (homogEvalZ U₀ (M₁ - d) u v * Φ + homogEvalZ V₀ (M₁ - d) u v * Ψ).natAbs
            ≤ (homogEvalZ U₀ (M₁ - d) u v).natAbs * Φ.natAbs +
              (homogEvalZ V₀ (M₁ - d) u v).natAbs * Ψ.natAbs := by
              rw [← Int.natAbs_mul, ← Int.natAbs_mul]; exact Int.natAbs_add_le _ _
          _ ≤ ((∑ i ∈ Finset.range (M₁ - d + 1), (U₀.coeff i).natAbs) * H ^ (M₁ - d)) * max Φ.natAbs Ψ.natAbs +
              ((∑ i ∈ Finset.range (M₁ - d + 1), (V₀.coeff i).natAbs) * H ^ (M₁ - d)) * max Φ.natAbs Ψ.natAbs :=
              Nat.add_le_add (Nat.mul_le_mul (hhomog_bd U₀ (M₁ - d) u v huH hvH) (le_max_left _ _))
                (Nat.mul_le_mul (hhomog_bd V₀ (M₁ - d) u v huH hvH) (le_max_right _ _))
          _ ≤ K₁ * H ^ (M₁ - d) * max Φ.natAbs Ψ.natAbs := by
              have : ((∑ i ∈ Finset.range (M₁ - d + 1), (U₀.coeff i).natAbs) +
                (∑ i ∈ Finset.range (M₁ - d + 1), (V₀.coeff i).natAbs)) ≤ K₁ := by omega
              have hfactor : ((∑ i ∈ Finset.range (M₁ - d + 1), (U₀.coeff i).natAbs) * H ^ (M₁ - d)) * max Φ.natAbs Ψ.natAbs +
                  ((∑ i ∈ Finset.range (M₁ - d + 1), (V₀.coeff i).natAbs) * H ^ (M₁ - d)) * max Φ.natAbs Ψ.natAbs =
                  ((∑ i ∈ Finset.range (M₁ - d + 1), (U₀.coeff i).natAbs) +
                   (∑ i ∈ Finset.range (M₁ - d + 1), (V₀.coeff i).natAbs)) * (H ^ (M₁ - d) * max Φ.natAbs Ψ.natAbs) := by ring
              rw [hfactor, mul_assoc]; exact Nat.mul_le_mul_right _ this
      have hR1_1 : 1 ≤ R₁.natAbs := Int.natAbs_pos.mpr hR₁_pos.ne'
      have hLHS : H ^ (M₁ - d) * H ^ d ≤ (R₁ * v ^ M₁).natAbs := by
        rw [← pow_add, Nat.sub_add_cancel (by omega), Int.natAbs_mul, Int.natAbs_pow, show v.natAbs = r.den from by simp [v], hH_v]
        exact Nat.le_mul_of_pos_left _ hR1_1
      have hmul_le : H ^ (M₁ - d) * H ^ d ≤ H ^ (M₁ - d) * (K * max Φ.natAbs Ψ.natAbs) := by
        calc H ^ (M₁ - d) * H ^ d ≤ K₁ * H ^ (M₁ - d) * max Φ.natAbs Ψ.natAbs := le_trans hLHS h1
          _ ≤ K * H ^ (M₁ - d) * max Φ.natAbs Ψ.natAbs :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
          _ = H ^ (M₁ - d) * (K * max Φ.natAbs Ψ.natAbs) := by ring
      exact Nat.le_of_mul_le_mul_left hmul_le (pow_pos hH_pos _)
  -- Now relate `P.eval r / Q.eval r` to `Φ / Ψ`!
  set y : ℚ := P.eval r / Q.eval r
  have hy_eq : y = (Φ : ℚ) / (Ψ : ℚ) := by
    have hΦ : (Φ : ℚ) = (v : ℚ) ^ d * (P₀.map (Int.castRingHom ℚ)).eval ((u : ℚ) / (v : ℚ)) :=
      homogEvalZ_cast_rat P₀ d hP₀_le u v hv_ne
    have hΨ : (Ψ : ℚ) = (v : ℚ) ^ d * (Q₀.map (Int.castRingHom ℚ)).eval ((u : ℚ) / (v : ℚ)) :=
      homogEvalZ_cast_rat Q₀ d hQ₀_le u v hv_ne
    have huv_r : (u : ℚ) / (v : ℚ) = r := Rat.num_div_den r
    rw [huv_r, hP₀, Polynomial.eval_mul, Polynomial.eval_C] at hΦ
    rw [huv_r, hQ₀, Polynomial.eval_mul, Polynomial.eval_C] at hΨ
    rw [hΦ, hΨ]
    have hfac : (v : ℚ) ^ d * (c : ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero d (by exact_mod_cast hv_ne)) hcQ
    simp only [y]; field_simp [hfac, hQr]; ring
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    have hΨ : (Ψ : ℚ) = (v : ℚ) ^ d * (Q₀.map (Int.castRingHom ℚ)).eval ((u : ℚ) / (v : ℚ)) :=
      homogEvalZ_cast_rat Q₀ d hQ₀_le u v hv_ne
    have huv_r : (u : ℚ) / (v : ℚ) = r := Rat.num_div_den r
    rw [h0, Int.cast_zero, huv_r, hQ₀, Polynomial.eval_mul, Polynomial.eval_C] at hΨ
    exact mul_ne_zero (pow_ne_zero d (by exact_mod_cast hv_ne)) (mul_ne_zero hcQ hQr) hΨ.symm
  -- Since `y = Φ / Ψ`, in lowest terms `max(|Φ|, |Ψ|) = gcd(Φ, Ψ) * max(|y.num|, y.den)`!
  set g := Int.gcd Φ Ψ
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h => hΨ_ne (by simpa [g] using (Int.gcd_eq_zero_iff.mp h).2)
  have hg_le_R : g ≤ R := Nat.le_of_dvd hR_pos (hgcd_dvd u v hcop_uv)
  have hmax_eq : max Φ.natAbs Ψ.natAbs = g * max y.num.natAbs y.den := by
    have hmul : y.num * Ψ = Φ * (y.den : ℤ) := by
      have h1 : (y.num : ℚ) / (y.den : ℚ) = (Φ : ℚ) / (Ψ : ℚ) := by rw [Rat.num_div_den, hy_eq]
      have hden_ne : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.pos.ne'
      have hΨQ : (Ψ : ℚ) ≠ 0 := by exact_mod_cast hΨ_ne
      have h2 : (y.num : ℚ) * (Ψ : ℚ) = (Φ : ℚ) * (y.den : ℚ) := (div_eq_div_iff hden_ne hΨQ).mp h1
      exact_mod_cast h2
    have hmul_abs : y.num.natAbs * Ψ.natAbs = Φ.natAbs * y.den := by
      have := congr_arg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    -- Divide by `g`: `(Φ.natAbs / g)` and `(Ψ.natAbs / g)` are coprime!
    have hcop_g : Nat.Coprime (Φ.natAbs / g) (Ψ.natAbs / g) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop_y : Nat.Coprime y.num.natAbs y.den := y.reduced
    have hdvd1 : g ∣ Φ.natAbs := Nat.gcd_dvd_left _ _
    have hdvd2 : g ∣ Ψ.natAbs := Nat.gcd_dvd_right _ _
    have hdiv_eq : y.num.natAbs * (Ψ.natAbs / g) = (Φ.natAbs / g) * y.den := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (y.num.natAbs * (Ψ.natAbs / g)) = y.num.natAbs * (g * (Ψ.natAbs / g)) := by ring
        _ = y.num.natAbs * Ψ.natAbs := by rw [Nat.mul_div_cancel' hdvd2]
        _ = Φ.natAbs * y.den := hmul_abs
        _ = g * ((Φ.natAbs / g) * y.den) := by rw [← mul_assoc, Nat.mul_div_cancel' hdvd1]
    have hnum_eq : Φ.natAbs / g = y.num.natAbs := by
      apply Nat.dvd_antisymm
      · exact hcop_g.dvd_of_dvd_mul_right ⟨y.den, by linarith⟩
      · exact hcop_y.dvd_of_dvd_mul_right ⟨Ψ.natAbs / g, by linarith⟩
    have hden_eq : Ψ.natAbs / g = y.den := by
      apply Nat.dvd_antisymm
      · exact hcop_g.symm.dvd_of_dvd_mul_left ⟨y.num.natAbs, by linarith⟩
      · exact hcop_y.symm.dvd_of_dvd_mul_left ⟨Φ.natAbs / g, by linarith⟩
    have hΦ_eq : Φ.natAbs = g * y.num.natAbs := by rw [← hnum_eq, Nat.mul_div_cancel' hdvd1]
    have hΨ_eq : Ψ.natAbs = g * y.den := by rw [← hden_eq, Nat.mul_div_cancel' hdvd2]
    rw [hΦ_eq, hΨ_eq, Nat.mul_max_mul_left]
  have hfinal_nat : H ^ d ≤ (R * K) * max y.num.natAbs y.den := by
    calc H ^ d ≤ K * max Φ.natAbs Ψ.natAbs := hmax_ge
      _ = K * (g * max y.num.natAbs y.den) := by rw [hmax_eq]
      _ ≤ K * (R * max y.num.natAbs y.den) := Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ hg_le_R)
      _ = (R * K) * max y.num.natAbs y.den := by ring
  have hfinal_R : ((H : ℝ) ^ d) ≤ ((R : ℝ) * (K : ℝ)) * ((max y.num.natAbs y.den : ℕ) : ℝ) := by
    exact_mod_cast hfinal_nat
  have hRK_pos : (0 : ℝ) < (R : ℝ) * (K : ℝ) := by positivity
  simp only [c₁, one_div]
  rw [inv_mul_le_iff₀ hRK_pos]
  exact hfinal_R

end ResultantAndHeights

end FX96Mod3

/-! ## Main Theorem (`fate-x::96` — Silverman 1993 Theorem A) -/

open RatFunc FX96Mod2 FX96Mod3

/--
Let $f(x) \in \mathbb{Q}(x)$ be a rational function of degree at least 2, $\alpha \in \mathbb{Q}$.
If the orbit $\mathcal{O}_f(\alpha)$ contains infinitely many integers, then $f^2(x)$ is a polynomial.
-/
private lemma contradiction_of_approx_some
    (F : ℚ → ℚ) (a : ℚ) (k : ℕ)
    (ha : {m : ℤ | ∃ n : ℕ, (m : ℚ) = F^[n] a}.Infinite)
    (Qk : Polynomial ℚ) (ck : ℤ) (Qk₀ : Polynomial ℤ) (hck_pos : 0 < ck)
    (hQk₀ : Qk₀.map (Int.castRingHom ℚ) = Polynomial.C (ck : ℚ) * Qk)
    (hpole1 : 1 ≤ (Qk.map (algebraMap ℚ ℂ)).natDegree)
    (QkC : Polynomial ℂ) (hQkC_def : QkC = Qk₀.map (Int.castRingHom ℂ))
    (hQkC_ne : QkC ≠ 0) (S : Finset ℂ) (hS_def : S = QkC.roots.toFinset)
    (C_approx : ℝ) (hC_pos : 0 < C_approx) (N_big : ℕ)
    (happrox_some : ∀ (n : ℕ) (m : ℤ), N_big ≤ n → (m : ℚ) = F^[n + k] a →
      ∃ β ∈ S, 0 < ‖((F^[n] a : ℚ) : ℂ) - β‖ ∧
        ‖((F^[n] a : ℚ) : ℂ) - β‖ ≤ C_approx * (((F^[n] a).den : ℕ) : ℝ) ^ (-4 : ℤ)) :
    False := by
  classical
  -- Step D: Pigeonhole over finite `S`!
  -- There are infinitely many `n ≥ N_big` such that `F^[n + k] a ∈ ℤ` (and all `F^[n] a` are distinct for large `n`?
  -- Even better: the set `{F^[n] a | n ≥ N_big ∧ ∃ m : ℤ, m = F^[n + k] a}` is INFINITE because `F^[k]` maps it onto an infinite set!)
  let T_int : Set ℤ := {m : ℤ | ∃ n : ℕ, N_big ≤ n ∧ (m : ℚ) = F^[n + k] a}
  have hT_int_inf : T_int.Infinite := by
    have hfin_init : {m : ℤ | ∃ n < N_big + k, (m : ℚ) = F^[n] a}.Finite := by
      have hsub : {m : ℤ | ∃ n < N_big + k, (m : ℚ) = F^[n] a} ⊆
          (fun r : ℚ => r.num) '' ((Finset.range (N_big + k)).image (fun n => F^[n] a) : Set ℚ) := by
        rintro m ⟨n, hn, hm⟩
        refine ⟨F^[n] a, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩), ?_⟩
        rw [← hm]; simp
      exact ((Finset.range (N_big + k)).image (fun n => F^[n] a)).finite_toSet.image _ |>.subset hsub
    refine (ha.diff hfin_init).mono ?_
    rintro m ⟨⟨n, hn⟩, hnot⟩
    have hn_ge : N_big + k ≤ n := by
      by_contra hlt; push_neg at hlt; exact hnot ⟨n, hlt, hn⟩
    exact ⟨n - k, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  let T_rat : Set ℚ := {r : ℚ | ∃ n : ℕ, N_big ≤ n ∧ r = F^[n] a ∧ ∃ m : ℤ, (m : ℚ) = F^[n + k] a}
  have hT_rat_inf : T_rat.Infinite := by
    intro hfin
    -- `T_int ⊆ (fun r => (F^[k] r).num) '' T_rat`, contradiction!
    have hsub : T_int ⊆ (fun r : ℚ => (F^[k] r).num) '' T_rat := by
      rintro m ⟨n, hn, hm⟩
      refine ⟨F^[n] a, ⟨n, hn, rfl, m, hm⟩, ?_⟩
      dsimp only
      have h1 : F^[k] (F^[n] a) = F^[n + k] a := by rw [← Function.iterate_add_apply, add_comm]
      rw [h1, ← hm]; simp
    exact hT_int_inf ((hfin.image _).subset hsub)
  -- Cover `T_rat` by the finite union over `β ∈ S` of `T_β = {r ∈ T_rat | 0 < ‖r - β‖ ≤ C_approx * r.den^(-4)}`!
  have hcover : T_rat ⊆ ⋃ β ∈ S, {r : ℚ | 0 < ‖(r : ℂ) - β‖ ∧ ‖(r : ℂ) - β‖ ≤ C_approx * ((r.den : ℕ) : ℝ) ^ (-4 : ℤ)} := by
    rintro r ⟨n, hn, rfl, m, hm⟩
    obtain ⟨β, hβS, hpos, hle⟩ := happrox_some n m hn hm
    exact Set.mem_biUnion hβS ⟨hpos, hle⟩
  have hex_inf_β : ∃ β ∈ S,
      {r : ℚ | 0 < ‖(r : ℂ) - β‖ ∧ ‖(r : ℂ) - β‖ ≤ C_approx * ((r.den : ℕ) : ℝ) ^ (-4 : ℤ)}.Infinite := by
    by_contra hall_fin
    push_neg at hall_fin
    have hunion_fin : (⋃ β ∈ S, {r : ℚ | 0 < ‖(r : ℂ) - β‖ ∧ ‖(r : ℂ) - β‖ ≤ C_approx * ((r.den : ℕ) : ℝ) ^ (-4 : ℤ)}).Finite :=
      S.finite_toSet.biUnion fun β hβ => Set.not_infinite.mp (hall_fin β hβ)
    exact hT_rat_inf (hunion_fin.subset hcover)
  obtain ⟨β, hβS, hβ_inf⟩ := hex_inf_β
  -- Step E: Eliminate `β.im ≠ 0`, then contradict `roth_theorem_real β.re`!
  have hβ_real : β.im = 0 := by
    by_contra him
    have him_pos : 0 < |β.im| := abs_pos.mpr him
    let B_im : ℕ := Nat.ceil (C_approx / |β.im|) + Nat.ceil (‖β‖ + C_approx + 1) + 2
    have hsub : {r : ℚ | 0 < ‖(r : ℂ) - β‖ ∧ ‖(r : ℂ) - β‖ ≤ C_approx * ((r.den : ℕ) : ℝ) ^ (-4 : ℤ)} ⊆
        {r : ℚ | max r.num.natAbs r.den ≤ B_im * B_im} := by
      intro r ⟨_, hle⟩
      have hge_im : |β.im| ≤ ‖(r : ℂ) - β‖ := by
        have h1 := Complex.abs_im_le_abs ((r : ℂ) - β)
        simpa [Complex.sub_im, Complex.ratCast_im, abs_neg] using h1
      have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
      have hden_le : (r.den : ℝ) ≤ C_approx / |β.im| := by
        have h1 : |β.im| ≤ C_approx / (r.den : ℝ) ^ 4 := by
          rw [zpow_neg, ← div_eq_mul_inv] at hle; norm_cast at hle ⊢; linarith
        have h2 : (r.den : ℝ) ^ 4 ≤ C_approx / |β.im| := by
          rw [le_div_iff₀ him_pos]
          have := (le_div_iff₀ (pow_pos hq_pos 4)).mp h1; linarith
        have h3 : (r.den : ℝ) ≤ (r.den : ℝ) ^ 4 := by
          simpa using pow_le_pow_right₀ (by exact_mod_cast r.pos : (1 : ℝ) ≤ (r.den : ℝ)) (by norm_num : 1 ≤ 4)
        linarith
      have hden_nat : r.den ≤ B_im := by
        have h1 : (r.den : ℝ) ≤ (Nat.ceil (C_approx / |β.im|) : ℝ) := le_trans hden_le (Nat.le_ceil _)
        have h2 : r.den ≤ Nat.ceil (C_approx / |β.im|) := by exact_mod_cast h1
        omega
      have hr_bd : |(r : ℝ)| ≤ ‖β‖ + C_approx := by
        have h1 : ‖(r : ℂ)‖ ≤ ‖β‖ + C_approx := by
          have htri : ‖(r : ℂ)‖ ≤ ‖(r : ℂ) - β‖ + ‖β‖ := by
            calc ‖(r : ℂ)‖ = ‖((r : ℂ) - β) + β‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
          have hinv : ((r.den : ℝ) ^ (-4 : ℤ)) ≤ 1 := by
            rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_le_one_iff₀]
            right; exact one_le_pow₀ (by exact_mod_cast r.pos)
          nlinarith
        have hnr : ‖(r : ℂ)‖ = |(r : ℝ)| := by
          rw [show (r : ℂ) = ((r : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]
        rwa [hnr] at h1
      have hnum_nat : r.num.natAbs ≤ B_im * B_im := by
        have h1 : (r.num.natAbs : ℝ) ≤ (‖β‖ + C_approx) * (r.den : ℝ) := by
          have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
          rw [hr_eq, abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hr_bd
          rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hr_bd
        have h2 : (r.num.natAbs : ℝ) ≤ (B_im : ℝ) * (B_im : ℝ) := by
          have hB1 : ‖β‖ + C_approx ≤ (B_im : ℝ) := by
            have := Nat.le_ceil (‖β‖ + C_approx + 1)
            have : Nat.ceil (‖β‖ + C_approx + 1) ≤ B_im := by omega
            linarith [show (Nat.ceil (‖β‖ + C_approx + 1) : ℝ) ≤ (B_im : ℝ) by exact_mod_cast this]
          have hB2 : (r.den : ℝ) ≤ (B_im : ℝ) := by exact_mod_cast hden_nat
          nlinarith
        exact_mod_cast h2
      exact max_le hnum_nat (le_trans hden_nat (Nat.le_mul_of_pos_right B_im (by omega)))
    exact hβ_inf ((finite_rat_height_le _).subset hsub)
  -- `β.re` is algebraic over `ℚ` (root of nonzero `Qk₀`)!
  have hβ_alg : IsAlgebraic ℚ β.re := by
    have hQk₀_ne : Qk₀.map (Int.castRingHom ℚ) ≠ 0 := by
      rw [hQk₀]; apply mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hck_pos.ne'))
      intro h0; rw [h0, Polynomial.map_zero, Polynomial.natDegree_zero] at hpole1; omega
    refine ⟨Qk₀.map (Int.castRingHom ℚ), hQk₀_ne, ?_⟩
    have hrootC : QkC.eval β = 0 := (Polynomial.mem_roots hQkC_ne).mp (Multiset.mem_toFinset.mp (hS_def ▸ hβS))
    have hβ_eq : β = (β.re : ℂ) := Complex.ext rfl (by simp [hβ_real])
    rw [hβ_eq] at hrootC
    have hcast : ((Polynomial.aeval β.re (Qk₀.map (Int.castRingHom ℚ)) : ℝ) : ℂ) = QkC.eval (β.re : ℂ) := by
      rw [show Qk₀.map (Int.castRingHom ℚ) = Qk₀.map (algebraMap ℤ ℚ) from rfl,
        Polynomial.aeval_map_algebraMap, hQkC_def,
        Polynomial.eval_map, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      simp [Algebra.smul_def]
    exact Complex.ofReal_eq_zero.mp (hcast.trans hrootC)
  -- Apply `roth_theorem_real β.re hβ_alg 1 zero_lt_one`!
  have hroth := roth_theorem_real β.re hβ_alg 1 zero_lt_one
  -- For `r.den > C_approx`, `C_approx * r.den^(-4) < r.den^(-3) = r.den^(-(2+1))`!
  let B_roth : ℕ := Nat.ceil (C_approx + 1) + Nat.ceil (|β.re| + C_approx + 1) + 2
  have hsub : {r : ℚ | 0 < ‖(r : ℂ) - β‖ ∧ ‖(r : ℂ) - β‖ ≤ C_approx * ((r.den : ℕ) : ℝ) ^ (-4 : ℤ)} ⊆
      {r : ℚ | max r.num.natAbs r.den ≤ B_roth * B_roth} ∪
      {r : ℚ | 0 < |((r : ℝ) - β.re)| ∧ |((r : ℝ) - β.re)| < ((r.den : ℕ) : ℝ) ^ (-(2 + (1 : ℝ)))} := by
    intro r ⟨hpos, hle⟩
    have hβ_eq : β = (β.re : ℂ) := Complex.ext rfl (by simp [hβ_real])
    have hnorm_eq : ‖(r : ℂ) - β‖ = |((r : ℝ) - β.re)| := by
      have hrC : (r : ℂ) = ((r : ℝ) : ℂ) := by simp
      conv_lhs => rw [hβ_eq, hrC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq] at hpos hle
    by_cases hq_le : r.den ≤ B_roth
    · left
      have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
      have hr_bd : |(r : ℝ)| ≤ |β.re| + C_approx := by
        have hinv : ((r.den : ℝ) ^ (-4 : ℤ)) ≤ 1 := by
          rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_le_one_iff₀]
          right; exact one_le_pow₀ (by exact_mod_cast r.pos)
        have h1 : |(r : ℝ) - β.re| ≤ C_approx := by nlinarith
        have := abs_sub_abs_le_abs_sub (r : ℝ) β.re; linarith
      have hnum_nat : r.num.natAbs ≤ B_roth * B_roth := by
        have h1 : (r.num.natAbs : ℝ) ≤ (|β.re| + C_approx) * (r.den : ℝ) := by
          have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
          rw [hr_eq, abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hr_bd
          rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hr_bd
        have h2 : (r.num.natAbs : ℝ) ≤ (B_roth : ℝ) * (B_roth : ℝ) := by
          have hB1 : |β.re| + C_approx ≤ (B_roth : ℝ) := by
            have := Nat.le_ceil (|β.re| + C_approx + 1)
            have : Nat.ceil (|β.re| + C_approx + 1) ≤ B_roth := by omega
            linarith [show (Nat.ceil (|β.re| + C_approx + 1) : ℝ) ≤ (B_roth : ℝ) by exact_mod_cast this]
          have hB2 : (r.den : ℝ) ≤ (B_roth : ℝ) := by exact_mod_cast hq_le
          nlinarith
        exact_mod_cast h2
      exact max_le hnum_nat (le_trans hq_le (Nat.le_mul_of_pos_right B_roth (by omega)))
    · right
      push_neg at hq_le
      refine ⟨hpos, lt_of_le_of_lt hle ?_⟩
      have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
      have hC_lt : C_approx < (r.den : ℝ) := by
        have h1 : C_approx + 1 ≤ (Nat.ceil (C_approx + 1) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil (C_approx + 1) < r.den := by omega
        linarith [show (Nat.ceil (C_approx + 1) : ℝ) < (r.den : ℝ) by exact_mod_cast h2]
      have hpow_eq : ((r.den : ℕ) : ℝ) ^ (-(2 + (1 : ℝ))) = ((r.den : ℝ) ^ 3)⁻¹ := by
        rw [show -(2 + (1 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
          show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
      rw [hpow_eq, show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv, inv_eq_one_div,
        div_lt_div_iff₀ (pow_pos hq_pos 4) (pow_pos hq_pos 3), one_mul]
      have h4 : (r.den : ℝ) ^ 4 = (r.den : ℝ) * (r.den : ℝ) ^ 3 := by ring
      rw [h4]
      exact mul_lt_mul_of_pos_right hC_lt (pow_pos hq_pos 3)
  exact hβ_inf (((finite_rat_height_le _).union hroth).subset hsub)



private lemma homogEvalZ_norm_factor
    (Qk₀ : Polynomial ℤ) (QkC : Polynomial ℂ) (S : Finset ℂ) (D eInf : ℕ)
    (hQkC_def : QkC = Qk₀.map (Int.castRingHom ℂ))
    (hQkC_deg_le : QkC.natDegree ≤ D)
    (hQkC_prod : QkC = Polynomial.C QkC.leadingCoeff *
      ∏ β ∈ S, (Polynomial.X - Polynomial.C β) ^ QkC.rootMultiplicity β)
    (hsum_mult : eInf + ∑ β ∈ S, QkC.rootMultiplicity β = D)
    (u v : ℤ) (hv : v ≠ 0) :
    ‖(homogEvalZ Qk₀ D u v : ℂ)‖ =
    ‖QkC.leadingCoeff‖ * (‖(v : ℂ)‖ ^ eInf * ∏ β ∈ S, ‖(u : ℂ) - β * (v : ℂ)‖ ^ QkC.rootMultiplicity β) := by
  have hQk₀_le : Qk₀.natDegree ≤ D := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective Qk₀
    rw [← h1, ← hQkC_def]; exact hQkC_deg_le
  rw [homogEvalZ_cast_complex Qk₀ D hQk₀_le u v hv, ← hQkC_def]
  have heval_prod : QkC.eval ((u : ℂ) / (v : ℂ)) = QkC.leadingCoeff *
      ∏ β ∈ S, ((Polynomial.X - Polynomial.C β) ^ QkC.rootMultiplicity β).eval ((u : ℂ) / (v : ℂ)) := by
    conv_lhs => rw [hQkC_prod]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  rw [heval_prod]
  have hprod_rewrite : (v : ℂ) ^ D * (QkC.leadingCoeff *
      ∏ β ∈ S, ((Polynomial.X - Polynomial.C β) ^ QkC.rootMultiplicity β).eval ((u : ℂ) / (v : ℂ))) =
      QkC.leadingCoeff * ((v : ℂ) ^ eInf * ∏ β ∈ S, ((u : ℂ) - β * (v : ℂ)) ^ QkC.rootMultiplicity β) := by
    have hpow_split : (v : ℂ) ^ D = (v : ℂ) ^ eInf * ∏ β ∈ S, (v : ℂ) ^ QkC.rootMultiplicity β := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hsum_mult]
    rw [hpow_split]
    have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
    have hprod_mul : (∏ β ∈ S, (v : ℂ) ^ QkC.rootMultiplicity β) *
        ∏ β ∈ S, ((Polynomial.X - Polynomial.C β) ^ QkC.rootMultiplicity β).eval ((u : ℂ) / (v : ℂ)) =
        ∏ β ∈ S, ((u : ℂ) - β * (v : ℂ)) ^ QkC.rootMultiplicity β := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro β _
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← mul_pow]
      congr 1; field_simp [hvC]; ring
    have hring : ∀ a b c d : ℂ, a * b * (c * d) = c * (a * (b * d)) := fun _ _ _ _ => by ring
    rw [hring, hprod_mul]
  rw [hprod_rewrite, norm_mul, norm_mul, norm_pow, norm_prod]
  congr 2; apply Finset.prod_congr rfl; intro β _; rw [norm_pow]

private lemma exists_root_sep (S : Finset ℂ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ (r : ℚ) (β : ℂ), β ∈ S →
        ((r.den : ℝ) / ((max r.num.natAbs r.den : ℕ) : ℝ) < δ₀) →
        δ₀ ≤ ‖(r.num : ℂ) - β * (r.den : ℂ)‖ / ((max r.num.natAbs r.den : ℕ) : ℝ)) ∧
      (∀ (r : ℚ) (β₁ β₂ : ℂ), β₁ ∈ S → β₂ ∈ S → β₁ ≠ β₂ →
        ‖(r.num : ℂ) - β₁ * (r.den : ℂ)‖ / ((max r.num.natAbs r.den : ℕ) : ℝ) < δ₀ →
        δ₀ ≤ ‖(r.num : ℂ) - β₂ * (r.den : ℂ)‖ / ((max r.num.natAbs r.den : ℕ) : ℝ)) := by
  classical
  let Hrat : ℚ → ℕ := fun r => max r.num.natAbs r.den
  let Mβ : ℝ := 1 + ∑ β ∈ S, ‖β‖
  have hMβ_ge1 : 1 ≤ Mβ := by
    have : 0 ≤ ∑ β ∈ S, ‖β‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [Mβ]; linarith
  have hMβ_pos : 0 < Mβ := by linarith
  have hMβ_ge : ∀ β ∈ S, ‖β‖ ≤ Mβ - 1 := fun β hβ => by
    dsimp only [Mβ]
    linarith [Finset.single_le_sum (f := fun γ : ℂ => ‖γ‖) (fun _ _ => norm_nonneg _) hβ]
  have hsep_ex : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / (2 * Mβ) ∧
      ∀ β₁ ∈ S, ∀ β₂ ∈ S, β₁ ≠ β₂ → 2 * Mβ * δ₀ ≤ ‖β₁ - β₂‖ := by
    let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    by_cases hp : pairs.Nonempty
    · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image pairs (fun p => ‖p.1 - p.2‖) hp
      have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀_mem).2
      have hmin_pos : 0 < ‖p₀.1 - p₀.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp₀_ne)
      have h2M_pos : 0 < 2 * Mβ := by linarith
      refine ⟨min (1 / (2 * Mβ)) (‖p₀.1 - p₀.2‖ / (2 * Mβ)),
        lt_min (div_pos one_pos h2M_pos) (div_pos hmin_pos h2M_pos),
        min_le_left _ _, ?_⟩
      intro β₁ hβ₁ β₂ hβ₂ hne
      have hmem : (β₁, β₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hβ₁, hβ₂⟩, hne⟩
      have hle := hp₀_min (β₁, β₂) hmem
      have h1 : min (1 / (2 * Mβ)) (‖p₀.1 - p₀.2‖ / (2 * Mβ)) ≤ ‖p₀.1 - p₀.2‖ / (2 * Mβ) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 h2M_pos.le
      rw [mul_div_cancel₀ _ h2M_pos.ne'] at h2
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hp
      have h2M_pos : 0 < 2 * Mβ := by linarith
      refine ⟨1 / (2 * Mβ), div_pos one_pos h2M_pos, le_rfl, ?_⟩
      intro β₁ hβ₁ β₂ hβ₂ hne
      have : (β₁, β₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hβ₁, hβ₂⟩, hne⟩
      rw [hp] at this; exact (Finset.not_mem_empty _ this).elim
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hδ₀_sep⟩ := hsep_ex
  have hδ_le_half : δ₀ ≤ 1 / 2 := le_trans hδ₀_le1 (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  refine ⟨δ₀, hδ₀_pos, by linarith, ?_, ?_⟩
  · intro r β hβ hlt
    by_contra hlt2
    push_neg at hlt2
    have hH_pos : (0 : ℝ) < (Hrat r : ℝ) := by exact_mod_cast lt_of_lt_of_le r.pos (le_max_right _ _)
    have h1 : (r.den : ℝ) < δ₀ * (Hrat r : ℝ) := (div_lt_iff₀ hH_pos).mp hlt
    have h2 : ‖(r.num : ℂ) - β * (r.den : ℂ)‖ < δ₀ * (Hrat r : ℝ) := (div_lt_iff₀ hH_pos).mp hlt2
    have h3 : (r.num.natAbs : ℝ) < (1 + ‖β‖) * δ₀ * (Hrat r : ℝ) := by
      have htri : ‖(r.num : ℂ)‖ ≤ ‖(r.num : ℂ) - β * (r.den : ℂ)‖ + ‖β‖ * ‖(r.den : ℂ)‖ := by
        calc ‖(r.num : ℂ)‖ = ‖((r.num : ℂ) - β * (r.den : ℂ)) + β * (r.den : ℂ)‖ := by ring_nf
          _ ≤ ‖(r.num : ℂ) - β * (r.den : ℂ)‖ + ‖β * (r.den : ℂ)‖ := norm_add_le _ _
          _ = ‖(r.num : ℂ) - β * (r.den : ℂ)‖ + ‖β‖ * ‖(r.den : ℂ)‖ := by rw [norm_mul]
      have hnum : ‖(r.num : ℂ)‖ = (r.num.natAbs : ℝ) := by
        rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have hden : ‖(r.den : ℂ)‖ = (r.den : ℝ) := by simp
      rw [hnum, hden] at htri
      have := mul_le_mul_of_nonneg_left h1.le (norm_nonneg β)
      nlinarith
    have h4 : (1 + ‖β‖) * δ₀ ≤ 1 / 2 := by
      have hβle : 1 + ‖β‖ ≤ Mβ := by linarith [hMβ_ge β hβ]
      calc (1 + ‖β‖) * δ₀ ≤ Mβ * (1 / (2 * Mβ)) := mul_le_mul hβle hδ₀_le1 hδ₀_pos.le hMβ_pos.le
        _ = 1 / 2 := by field_simp [hMβ_pos.ne']; ring
    have h5 : (r.num.natAbs : ℝ) < (Hrat r : ℝ) := by nlinarith
    have h6 : (r.den : ℝ) < (Hrat r : ℝ) := by nlinarith
    have hmax : (Hrat r : ℝ) = max (r.num.natAbs : ℝ) (r.den : ℝ) := Nat.cast_max r.num.natAbs r.den
    rw [hmax] at h5 h6
    rcases max_choice (r.num.natAbs : ℝ) (r.den : ℝ) with hm | hm <;> linarith
  · intro r β₁ β₂ hβ₁ hβ₂ hne hlt1
    by_contra hlt2
    push_neg at hlt2
    have hH_pos : (0 : ℝ) < (Hrat r : ℝ) := by exact_mod_cast lt_of_lt_of_le r.pos (le_max_right _ _)
    have h1 : ‖(r.num : ℂ) - β₁ * (r.den : ℂ)‖ < δ₀ * (Hrat r : ℝ) := (div_lt_iff₀ hH_pos).mp hlt1
    have h2 : ‖(r.num : ℂ) - β₂ * (r.den : ℂ)‖ < δ₀ * (Hrat r : ℝ) := (div_lt_iff₀ hH_pos).mp hlt2
    have hv_bd : ‖β₁ - β₂‖ * (r.den : ℝ) < 2 * δ₀ * (Hrat r : ℝ) := by
      have hsub : (β₂ - β₁) * (r.den : ℂ) = ((r.num : ℂ) - β₁ * (r.den : ℂ)) - ((r.num : ℂ) - β₂ * (r.den : ℂ)) := by ring
      have hnorm : ‖(β₂ - β₁) * (r.den : ℂ)‖ ≤ ‖(r.num : ℂ) - β₁ * (r.den : ℂ)‖ + ‖(r.num : ℂ) - β₂ * (r.den : ℂ)‖ := by
        rw [hsub]; exact norm_sub_le _ _
      rw [norm_mul, norm_sub_rev, Complex.norm_natCast] at hnorm
      linarith
    have hu_bd : ‖β₁ - β₂‖ * (r.num.natAbs : ℝ) < (‖β₁‖ + ‖β₂‖) * δ₀ * (Hrat r : ℝ) := by
      have hsub : (β₂ - β₁) * (r.num : ℂ) =
          β₂ * ((r.num : ℂ) - β₁ * (r.den : ℂ)) - β₁ * ((r.num : ℂ) - β₂ * (r.den : ℂ)) := by ring
      have hnorm : ‖(β₂ - β₁) * (r.num : ℂ)‖ ≤
          ‖β₂‖ * ‖(r.num : ℂ) - β₁ * (r.den : ℂ)‖ + ‖β₁‖ * ‖(r.num : ℂ) - β₂ * (r.den : ℂ)‖ := by
        rw [hsub]
        calc _ ≤ ‖β₂ * ((r.num : ℂ) - β₁ * (r.den : ℂ))‖ + ‖β₁ * ((r.num : ℂ) - β₂ * (r.den : ℂ))‖ := norm_sub_le _ _
          _ = _ := by rw [norm_mul, norm_mul]
      rw [norm_mul, norm_sub_rev, Complex.norm_intCast] at hnorm
      have hnum : |(r.num : ℝ)| = (r.num.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hnum] at hnorm
      have h21 : ‖β₂‖ * ‖(r.num : ℂ) - β₁ * (r.den : ℂ)‖ ≤ ‖β₂‖ * (δ₀ * (Hrat r : ℝ)) :=
        mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)
      have h12 : ‖β₁‖ * ‖(r.num : ℂ) - β₂ * (r.den : ℂ)‖ ≤ ‖β₁‖ * (δ₀ * (Hrat r : ℝ)) :=
        mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
      have hpos_sum : 0 < ‖β₁‖ + ‖β₂‖ := by
        by_contra h0; push_neg at h0
        have hb1 : β₁ = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg β₂]) (norm_nonneg β₁))
        have hb2 : β₂ = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg β₁]) (norm_nonneg β₂))
        exact hne (hb1.trans hb2.symm)
      by_cases hβ20 : ‖β₂‖ = 0
      · have hβ1pos : 0 < ‖β₁‖ := by linarith
        have h12s := mul_lt_mul_of_pos_left h2 hβ1pos
        linarith
      · have hβ2pos : 0 < ‖β₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hβ20)
        have h21s := mul_lt_mul_of_pos_left h1 hβ2pos
        linarith
    have hsep := hδ₀_sep β₁ hβ₁ β₂ hβ₂ hne
    have hsum_le : ‖β₁‖ + ‖β₂‖ < 2 * Mβ := by
      have := hMβ_ge β₁ hβ₁; have := hMβ_ge β₂ hβ₂; linarith
    have hlt_v : (r.den : ℝ) < (Hrat r : ℝ) := by
      have hpos : 0 < ‖β₁ - β₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have h2δ : 2 * δ₀ ≤ ‖β₁ - β₂‖ := by nlinarith only [hMβ_ge1, hδ₀_pos, hsep]
      nlinarith only [hH_pos, hv_bd, h2δ, hpos]
    have hlt_u : (r.num.natAbs : ℝ) < (Hrat r : ℝ) := by
      have hpos : 0 < ‖β₁ - β₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hsumδ : (‖β₁‖ + ‖β₂‖) * δ₀ < ‖β₁ - β₂‖ := by nlinarith only [hsum_le, hδ₀_pos, hsep]
      nlinarith only [hH_pos, hu_bd, hsumδ, hpos]
    have hmax : (Hrat r : ℝ) = max (r.num.natAbs : ℝ) (r.den : ℝ) := Nat.cast_max r.num.natAbs r.den
    rw [hmax] at hlt_u hlt_v
    rcases max_choice (r.num.natAbs : ℝ) (r.den : ℝ) with hm | hm <;> linarith only [hlt_u, hlt_v, hm]

private lemma approx_some_root_step
    (Qk : Polynomial ℚ) (ck : ℤ) (Qk₀ : Polynomial ℤ) (QkC : Polynomial ℂ) (S : Finset ℂ)
    (D eInf Rk : ℕ) (δ₀ : ℝ)
    (hD_pos : 1 ≤ D) (hck_pos : 0 < ck)
    (hQkC_eq : QkC = Polynomial.C (ck : ℂ) * Qk.map (algebraMap ℚ ℂ))
    (hQkC_ne : QkC ≠ 0) (hlc_ne : QkC.leadingCoeff ≠ 0)
    (hS_def : S = QkC.roots.toFinset)
    (heInf_lt : eInf < D) (hsum_mult : eInf + ∑ β ∈ S, QkC.rootMultiplicity β = D)
    (hmult_lt4 : ∀ β ∈ S, 4 * QkC.rootMultiplicity β < D)
    (hnorm_Ψ : ∀ (u v : ℤ) (_hv : v ≠ 0),
      ‖(homogEvalZ Qk₀ D u v : ℂ)‖ =
      ‖QkC.leadingCoeff‖ * (‖(v : ℂ)‖ ^ eInf * ∏ β ∈ S, ‖(u : ℂ) - β * (v : ℂ)‖ ^ QkC.rootMultiplicity β))
    (hδ₀_pos : 0 < δ₀) (hδ_le1 : δ₀ ≤ 1)
    (hsep_inf : ∀ (r : ℚ) (β : ℂ), β ∈ S →
      ((r.den : ℝ) / ((max r.num.natAbs r.den : ℕ) : ℝ) < δ₀) →
      δ₀ ≤ ‖(r.num : ℂ) - β * (r.den : ℂ)‖ / ((max r.num.natAbs r.den : ℕ) : ℝ))
    (hsep_fin : ∀ (r : ℚ) (β₁ β₂ : ℂ), β₁ ∈ S → β₂ ∈ S → β₁ ≠ β₂ →
      ‖(r.num : ℂ) - β₁ * (r.den : ℂ)‖ / ((max r.num.natAbs r.den : ℕ) : ℝ) < δ₀ →
      δ₀ ≤ ‖(r.num : ℂ) - β₂ * (r.den : ℂ)‖ / ((max r.num.natAbs r.den : ℕ) : ℝ))
    (r : ℚ) (hQkr_ne : Qk.eval r ≠ 0)
    (hH_big : Nat.ceil ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D)) + 2 < max r.num.natAbs r.den)
    (hΨ_nat : (homogEvalZ Qk₀ D r.num (r.den : ℤ)).natAbs ≤ Rk) :
    ∃ β ∈ S, 0 < ‖(r : ℂ) - β‖ ∧
      ‖(r : ℂ) - β‖ ≤ (((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) + 1) / δ₀) * ((r.den : ℕ) : ℝ) ^ (-4 : ℤ) := by
  classical
  let Hrat : ℕ := max r.num.natAbs r.den
  let C_approx : ℝ := ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) + 1) / δ₀
  have hlc_pos : 0 < ‖QkC.leadingCoeff‖ := norm_pos_iff.mpr hlc_ne
  have hC_pos : 0 < C_approx := by
    have : 0 ≤ (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) := by positivity
    exact div_pos (by linarith) hδ₀_pos
  have hH_pos : (0 : ℝ) < (Hrat : ℝ) := by exact_mod_cast (by omega : 0 < Hrat)
  have hΨ_le : ‖(homogEvalZ Qk₀ D r.num (r.den : ℤ) : ℂ)‖ ≤ (Rk : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hΨ_nat
  have hdiv_le : ‖QkC.leadingCoeff‖ * (((r.den : ℝ) / (Hrat : ℝ)) ^ eInf *
      ∏ β ∈ S, (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ QkC.rootMultiplicity β) ≤
      (Rk : ℝ) / (Hrat : ℝ) ^ D := by
    rw [hnorm_Ψ r.num (r.den : ℤ) (by exact_mod_cast r.pos.ne')] at hΨ_le
    have hpow_H : (Hrat : ℝ) ^ D =
        (Hrat : ℝ) ^ eInf * ∏ β ∈ S, (Hrat : ℝ) ^ QkC.rootMultiplicity β := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hsum_mult]
    have hpow_pos : (0 : ℝ) < (Hrat : ℝ) ^ D := pow_pos hH_pos _
    rw [le_div_iff₀ hpow_pos]
    have hLHS_eq : ‖QkC.leadingCoeff‖ * (((r.den : ℝ) / (Hrat : ℝ)) ^ eInf *
        ∏ β ∈ S, (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ QkC.rootMultiplicity β) *
        (Hrat : ℝ) ^ D =
        ‖QkC.leadingCoeff‖ * (‖((r.den : ℤ) : ℂ)‖ ^ eInf *
        ∏ β ∈ S, ‖(r.num : ℂ) - β * ((r.den : ℤ) : ℂ)‖ ^ QkC.rootMultiplicity β) := by
      rw [hpow_H]
      have h1 : ((r.den : ℝ) / (Hrat : ℝ)) ^ eInf * (Hrat : ℝ) ^ eInf = ‖((r.den : ℤ) : ℂ)‖ ^ eInf := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hH_pos.ne')]; simp
      have h2 : (∏ β ∈ S, (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ QkC.rootMultiplicity β) *
          (∏ β ∈ S, (Hrat : ℝ) ^ QkC.rootMultiplicity β) =
          ∏ β ∈ S, ‖(r.num : ℂ) - β * ((r.den : ℤ) : ℂ)‖ ^ QkC.rootMultiplicity β := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro β _
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hH_pos.ne')]; simp
      have hring : ∀ a b c d e : ℝ, a * (b * c) * (d * e) = a * ((b * d) * (c * e)) := fun _ _ _ _ _ => by ring
      rw [hring, h1, h2]
    rw [hLHS_eq]; exact hΨ_le
  -- Case 1: `v / H < δ₀` is impossible for `H > B_big`.
  have hnot_inf : δ₀ ≤ (r.den : ℝ) / (Hrat : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have hall_ge : ∀ β ∈ S, δ₀ ≤ ‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ) :=
      fun β hβ => hsep_inf r β hβ hlt
    have hprod_ge : δ₀ ^ (D - eInf) ≤
        ∏ β ∈ S, (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ QkC.rootMultiplicity β := by
      have hsum_eq : ∑ β ∈ S, QkC.rootMultiplicity β = D - eInf := by omega
      calc δ₀ ^ (D - eInf) = ∏ β ∈ S, δ₀ ^ QkC.rootMultiplicity β := by
            rw [Finset.prod_pow_eq_pow_sum, hsum_eq]
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) fun β hβ =>
            pow_le_pow_left₀ hδ₀_pos.le (hall_ge β hβ) _
    have hδ_pow_ge : δ₀ ^ D ≤ δ₀ ^ (D - eInf) :=
      pow_le_pow_of_le_one hδ₀_pos.le hδ_le1 (Nat.sub_le _ _)
    have hden_ge1 : (1 : ℝ) ≤ (r.den : ℝ) ^ eInf := one_le_pow₀ (by exact_mod_cast r.pos)
    have h1 : ‖QkC.leadingCoeff‖ * (((r.den : ℝ) / (Hrat : ℝ)) ^ eInf * δ₀ ^ D) ≤
        (Rk : ℝ) / (Hrat : ℝ) ^ D := by
      refine le_trans ?_ hdiv_le
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (le_trans hδ_pow_ge hprod_ge) (by positivity)
    have h2 : (Hrat : ℝ) ^ (D - eInf) ≤ (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hH_pos.le D)
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hH_pos.ne')] at hmul
      have hpow_cancel : ((r.den : ℝ) / (Hrat : ℝ)) ^ eInf * (Hrat : ℝ) ^ D =
          (r.den : ℝ) ^ eInf * (Hrat : ℝ) ^ (D - eInf) := by
        rw [div_pow, show (Hrat : ℝ) ^ D = (Hrat : ℝ) ^ eInf * (Hrat : ℝ) ^ (D - eInf) by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]]
        field_simp [pow_ne_zero eInf hH_pos.ne']; ring
      have h3 : ‖QkC.leadingCoeff‖ * δ₀ ^ D * (r.den : ℝ) ^ eInf * (Hrat : ℝ) ^ (D - eInf) ≤ (Rk : ℝ) := by
        have heq3 : ‖QkC.leadingCoeff‖ * (((r.den : ℝ) / (Hrat : ℝ)) ^ eInf * δ₀ ^ D) * (Hrat : ℝ) ^ D =
            ‖QkC.leadingCoeff‖ * δ₀ ^ D * (r.den : ℝ) ^ eInf * (Hrat : ℝ) ^ (D - eInf) := by
          calc _ = ‖QkC.leadingCoeff‖ * δ₀ ^ D *
                  (((r.den : ℝ) / (Hrat : ℝ)) ^ eInf * (Hrat : ℝ) ^ D) := by ring
            _ = ‖QkC.leadingCoeff‖ * δ₀ ^ D *
                  ((r.den : ℝ) ^ eInf * (Hrat : ℝ) ^ (D - eInf)) := by rw [hpow_cancel]
            _ = _ := by ring
        linarith
      have h4 : ‖QkC.leadingCoeff‖ * δ₀ ^ D * (Hrat : ℝ) ^ (D - eInf) ≤
          ‖QkC.leadingCoeff‖ * δ₀ ^ D * (r.den : ℝ) ^ eInf * (Hrat : ℝ) ^ (D - eInf) := by
        have : 0 ≤ ‖QkC.leadingCoeff‖ * δ₀ ^ D * (Hrat : ℝ) ^ (D - eInf) := by positivity
        nlinarith
      linarith
    have hH_le_pow : (Hrat : ℝ) ≤ (Hrat : ℝ) ^ (D - eInf) := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Hrat)) (show 1 ≤ D - eInf by omega)
    have hB_ge : (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) < (Hrat : ℝ) := by
      have h1 : (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) ≤
          (Nat.ceil ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D)) < Hrat := by omega
      linarith [show (Nat.ceil ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D)) : ℝ) < (Hrat : ℝ) by
        exact_mod_cast h2]
    linarith
  -- Case 2: there MUST exist `β ∈ S` with `‖u - β v‖ / H < δ₀`.
  have hex_β : ∃ β ∈ S, ‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ) < δ₀ := by
    by_contra hno
    push_neg at hno
    have hprod_ge : δ₀ ^ D ≤ ((r.den : ℝ) / (Hrat : ℝ)) ^ eInf *
        ∏ β ∈ S, (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ QkC.rootMultiplicity β := by
      calc δ₀ ^ D = δ₀ ^ eInf * ∏ β ∈ S, δ₀ ^ QkC.rootMultiplicity β := by
            rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hsum_mult]
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hδ₀_pos.le hnot_inf eInf)
            (Finset.prod_le_prod (fun _ _ => by positivity) fun β hβ => pow_le_pow_left₀ hδ₀_pos.le (hno β hβ) _)
            (by positivity) (by positivity)
    have h1 : (Hrat : ℝ) ^ D ≤ (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hH_pos.le D)
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hH_pos.ne')] at hmul
      have h2 : ‖QkC.leadingCoeff‖ * δ₀ ^ D * (Hrat : ℝ) ^ D ≤ (Rk : ℝ) := by
        have := mul_le_mul_of_nonneg_left hprod_ge hlc_pos.le
        nlinarith [pow_nonneg hH_pos.le D]
      linarith
    have hH_le : (Hrat : ℝ) ≤ (Hrat : ℝ) ^ D := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Hrat)) hD_pos
    have hB_ge : (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) < (Hrat : ℝ) := by
      have h1' : (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) ≤
          (Nat.ceil ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D)) : ℝ) := Nat.le_ceil _
      have h2' : Nat.ceil ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D)) < Hrat := by omega
      linarith [show (Nat.ceil ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D)) : ℝ) < (Hrat : ℝ) by
        exact_mod_cast h2']
    linarith
  obtain ⟨β, hβS, hβ_lt⟩ := hex_β
  refine ⟨β, hβS, ?_, ?_⟩
  · rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hroot : QkC.eval β = 0 := (Polynomial.mem_roots hQkC_ne).mp (Multiset.mem_toFinset.mp (hS_def ▸ hβS))
    rw [← heq, hQkC_eq, Polynomial.eval_mul, Polynomial.eval_C] at hroot
    have heval_r : (Qk.map (algebraMap ℚ ℂ)).eval (r : ℂ) = ((Qk.eval r : ℚ) : ℂ) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      push_cast; simp
    rw [heval_r] at hroot
    have hQkr0 : Qk.eval r = 0 := by
      have := (mul_eq_zero.mp hroot).resolve_left (by exact_mod_cast hck_pos.ne')
      exact_mod_cast this
    exact hQkr_ne hQkr0
  · set eβ := QkC.rootMultiplicity β
    have heβ_pos : 1 ≤ eβ := (Polynomial.rootMultiplicity_pos hQkC_ne).mpr
      ((Polynomial.mem_roots hQkC_ne).mp (Multiset.mem_toFinset.mp (hS_def ▸ hβS)))
    have heβ_lt4 : 4 * eβ < D := hmult_lt4 β hβS
    have hother_ge : δ₀ ^ (D - eβ) ≤
        ((r.den : ℝ) / (Hrat : ℝ)) ^ eInf *
        ∏ γ ∈ S.erase β, (‖(r.num : ℂ) - γ * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ QkC.rootMultiplicity γ := by
      have hsum_er : eInf + ∑ γ ∈ S.erase β, QkC.rootMultiplicity γ = D - eβ := by
        have := Finset.add_sum_erase S (fun γ => QkC.rootMultiplicity γ) hβS
        change eβ + ∑ γ ∈ S.erase β, QkC.rootMultiplicity γ = ∑ γ ∈ S, QkC.rootMultiplicity γ at this
        omega
      calc δ₀ ^ (D - eβ) = δ₀ ^ eInf * ∏ γ ∈ S.erase β, δ₀ ^ QkC.rootMultiplicity γ := by
            rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hsum_er]
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hδ₀_pos.le hnot_inf eInf)
            (Finset.prod_le_prod (fun _ _ => by positivity) fun γ hγ =>
              pow_le_pow_left₀ hδ₀_pos.le (hsep_fin r β γ hβS (Finset.mem_of_mem_erase hγ)
                (Finset.ne_of_mem_erase hγ).symm hβ_lt) _)
            (by positivity) (by positivity)
    have hδ_pow_ge : δ₀ ^ D ≤ δ₀ ^ (D - eβ) :=
      pow_le_pow_of_le_one hδ₀_pos.le hδ_le1 (Nat.sub_le _ _)
    have hpow_bound : (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ eβ ≤
        ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D)) / (Hrat : ℝ) ^ D := by
      rw [← Finset.mul_prod_erase S _ hβS] at hdiv_le
      have h1 : ‖QkC.leadingCoeff‖ * δ₀ ^ D * (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ eβ ≤
          (Rk : ℝ) / (Hrat : ℝ) ^ D := by
        calc ‖QkC.leadingCoeff‖ * δ₀ ^ D * (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ eβ
            ≤ ‖QkC.leadingCoeff‖ * (((r.den : ℝ) / (Hrat : ℝ)) ^ eInf *
                ∏ γ ∈ S.erase β, (‖(r.num : ℂ) - γ * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ QkC.rootMultiplicity γ) *
                (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ eβ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left (le_trans hδ_pow_ge hother_ge) hlc_pos.le
          _ ≤ (Rk : ℝ) / (Hrat : ℝ) ^ D := by
              have hring : ∀ a b c d : ℝ, a * (b * c) * d = a * (b * (d * c)) := fun _ _ _ _ => by ring
              rw [hring]; exact hdiv_le
      rw [div_div, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hH_pos.le D)
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hH_pos.ne')] at hmul
      linarith
    set M_const : ℝ := (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) + 1
    have hM_ge1 : 1 ≤ M_const := by
      have : 0 ≤ (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) := by positivity
      dsimp only [M_const]; linarith
    have hpow_le2 : (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) ^ eβ ≤
        (M_const / (Hrat : ℝ) ^ 4) ^ eβ := by
      conv_rhs => rw [div_pow, ← pow_mul]
      have h1 : (Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ D) ≤ M_const ^ eβ :=
        le_trans (by dsimp only [M_const]; linarith) (le_self_pow₀ hM_ge1 (by omega))
      have h2 : (Hrat : ℝ) ^ (4 * eβ) ≤ (Hrat : ℝ) ^ D :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Hrat)) heβ_lt4.le
      exact le_trans hpow_bound (div_le_div₀ (by positivity) h1 (by positivity) h2)
    have hlin_le : ‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ) ≤ M_const / (Hrat : ℝ) ^ 4 := by
      by_contra hgt; push_neg at hgt
      exact not_lt_of_ge hpow_le2 (pow_lt_pow_left₀ hgt (by positivity) (by omega))
    have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
    have hdist_eq : ‖(r : ℂ) - β‖ = ((Hrat : ℝ) / (r.den : ℝ)) * (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ)) := by
      have hr_eq : (r : ℂ) - β = ((r.num : ℂ) - β * (r.den : ℂ)) / (r.den : ℂ) := by
        have hqC : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.pos.ne'
        have hrC : (r : ℂ) = (r.num : ℂ) / (r.den : ℂ) := by exact_mod_cast (Rat.num_div_den r).symm
        rw [hrC, sub_div, mul_div_cancel_right₀ β hqC]
      rw [hr_eq, norm_div, Complex.norm_natCast, div_mul_div_comm, mul_comm (r.den : ℝ),
        mul_div_mul_left _ _ hH_pos.ne']
    have hratio_le : (Hrat : ℝ) / (r.den : ℝ) ≤ 1 / δ₀ := by
      rw [div_le_div_iff₀ hq_pos hδ₀_pos, one_mul]
      have := (le_div_iff₀ hH_pos).mp hnot_inf; linarith
    have hv_le_H : (r.den : ℝ) ≤ (Hrat : ℝ) := by exact_mod_cast le_max_right r.num.natAbs r.den
    rw [hdist_eq]
    have hCM : (1 / δ₀) * M_const = C_approx := by
      dsimp only [C_approx, M_const]; ring
    calc ((Hrat : ℝ) / (r.den : ℝ)) * (‖(r.num : ℂ) - β * (r.den : ℂ)‖ / (Hrat : ℝ))
        ≤ (1 / δ₀) * (M_const / (Hrat : ℝ) ^ 4) :=
          mul_le_mul hratio_le hlin_le (by positivity) (by positivity)
      _ = C_approx / (Hrat : ℝ) ^ 4 := by rw [← hCM]; ring
      _ ≤ C_approx / (r.den : ℝ) ^ 4 :=
          div_le_div_of_nonneg_left hC_pos.le (pow_pos hq_pos 4) (pow_le_pow_left₀ hq_pos.le hv_le_H 4)
      _ = C_approx * (r.den : ℝ) ^ (-4 : ℤ) := by
          rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast, div_eq_mul_inv]

private lemma diophantine_contradiction_from_Qk0
    (F : ℚ → ℚ) (a : ℚ) (d k : ℕ) (hd : 2 ≤ d)
    (ha : {m : ℤ | ∃ n : ℕ, (m : ℚ) = F^[n] a}.Infinite)
    (Qk : Polynomial ℚ) (ck : ℤ) (Qk₀ : Polynomial ℤ) (hck_pos : 0 < ck)
    (hQk₀ : Qk₀.map (Int.castRingHom ℚ) = Polynomial.C (ck : ℚ) * Qk)
    (hpole1 : 1 ≤ (Qk.map (algebraMap ℚ ℂ)).natDegree)
    (hQkC_le : (Qk.map (algebraMap ℚ ℂ)).natDegree ≤ d ^ k)
    (hpole2 : ∀ β : ℂ, (Qk.map (algebraMap ℚ ℂ)).eval β = 0 →
      4 * (Qk.map (algebraMap ℚ ℂ)).rootMultiplicity β < d ^ k)
    (hQk_orbit_ne : ∀ n : ℕ, Qk.eval (F^[n] a) ≠ 0)
    (hH_tendsto : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B < max (F^[n] a).num.natAbs (F^[n] a).den)
    (Rk : ℕ) (hRk_pos : 1 ≤ Rk)
    (hΨ_bd : ∀ (n : ℕ) (m : ℤ), (m : ℚ) = F^[n + k] a →
      (homogEvalZ Qk₀ (d ^ k) (F^[n] a).num ((F^[n] a).den : ℤ)).natAbs ≤ Rk) :
    False := by
  classical
  set QkC : Polynomial ℂ := Qk₀.map (Int.castRingHom ℂ)
  have hQkC_eq : QkC = Polynomial.C (ck : ℂ) * Qk.map (algebraMap ℚ ℂ) := by
    have hmap : QkC = (Qk₀.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]; rfl
    rw [hmap, hQk₀, Polynomial.map_mul, Polynomial.map_C]
    simp only [eq_ratCast, Rat.cast_intCast]
  have hQkC_ne : QkC ≠ 0 := by
    rw [hQkC_eq]; apply mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hck_pos.ne'))
    intro h0; rw [h0, Polynomial.natDegree_zero] at hpole1; omega
  have hQkC_deg : QkC.natDegree = (Qk.map (algebraMap ℚ ℂ)).natDegree := by
    rw [hQkC_eq, Polynomial.natDegree_C_mul (by exact_mod_cast hck_pos.ne')]
  have hQkC_deg_pos : 1 ≤ QkC.natDegree := by rw [hQkC_deg]; exact hpole1
  have hQkC_deg_le : QkC.natDegree ≤ d ^ k := by rw [hQkC_deg]; exact hQkC_le
  have hsplits : QkC.Splits (RingHom.id ℂ) := IsAlgClosed.splits QkC
  let rootsM : Multiset ℂ := QkC.roots
  let S : Finset ℂ := rootsM.toFinset
  have hQkC_prod : QkC = Polynomial.C QkC.leadingCoeff * ∏ β ∈ S, (Polynomial.X - Polynomial.C β) ^ QkC.rootMultiplicity β := by
    have h1 := Polynomial.eq_prod_roots_of_splits_id hsplits
    conv_lhs => rw [h1]
    congr 1
    rw [multiset_prod_map_toFinset_count]
    apply Finset.prod_congr rfl; intro β _
    rw [Polynomial.count_roots]
  have hlc_ne : QkC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQkC_ne
  set eInf : ℕ := d ^ k - QkC.natDegree
  have heInf_lt : eInf < d ^ k := by omega
  have hsum_mult : eInf + ∑ β ∈ S, QkC.rootMultiplicity β = d ^ k := by
    have hcard : ∑ β ∈ S, QkC.rootMultiplicity β = QkC.natDegree := by
      have h1 : ∑ β ∈ S, rootsM.count β = rootsM.card := by
        simp [S, Multiset.toFinset_sum_count_eq]
      have h2 : rootsM.card = QkC.natDegree := by
        simpa [rootsM] using (Polynomial.natDegree_eq_card_roots hsplits).symm
      rw [← h2, ← h1]
      apply Finset.sum_congr rfl; intro β _; exact (Polynomial.count_roots QkC).symm
    omega
  have hmult_lt4 : ∀ β ∈ S, 4 * QkC.rootMultiplicity β < d ^ k := by
    intro β hβ
    have hroot : QkC.eval β = 0 := (Polynomial.mem_roots hQkC_ne).mp (Multiset.mem_toFinset.mp hβ)
    have hroot' : (Qk.map (algebraMap ℚ ℂ)).eval β = 0 := by
      rw [hQkC_eq, Polynomial.eval_mul, Polynomial.eval_C] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left (by exact_mod_cast hck_pos.ne')
    have hQkC2_ne : (Qk.map (algebraMap ℚ ℂ)) ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hpole1; omega
    have hrm_eq : QkC.rootMultiplicity β = (Qk.map (algebraMap ℚ ℂ)).rootMultiplicity β := by
      rw [hQkC_eq, rootMultiplicity_C_mul' (by exact_mod_cast hck_pos.ne') hQkC2_ne]
    rw [hrm_eq]
    exact hpole2 β hroot'
  have hnorm_Ψ : ∀ (u v : ℤ) (hv : v ≠ 0),
      ‖(homogEvalZ Qk₀ (d ^ k) u v : ℂ)‖ =
      ‖QkC.leadingCoeff‖ * (‖(v : ℂ)‖ ^ eInf * ∏ β ∈ S, ‖(u : ℂ) - β * (v : ℂ)‖ ^ QkC.rootMultiplicity β) :=
    fun u v hv => homogEvalZ_norm_factor Qk₀ QkC S (d ^ k) eInf rfl hQkC_deg_le hQkC_prod hsum_mult u v hv
  obtain ⟨δ₀, hδ₀_pos, hδ_le1, hsep_inf, hsep_fin⟩ := exists_root_sep S
  let C_approx : ℝ := ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ (d ^ k)) + 1) / δ₀
  have hC_pos : 0 < C_approx := by
    have : 0 < ‖QkC.leadingCoeff‖ := norm_pos_iff.mpr hlc_ne
    positivity
  let B_big : ℕ := Nat.ceil ((Rk : ℝ) / (‖QkC.leadingCoeff‖ * δ₀ ^ (d ^ k))) + 2
  obtain ⟨N_big, hN_big⟩ := hH_tendsto B_big
  have happrox_some : ∀ (n : ℕ) (m : ℤ), N_big ≤ n → (m : ℚ) = F^[n + k] a →
      ∃ β ∈ S, 0 < ‖((F^[n] a : ℚ) : ℂ) - β‖ ∧
        ‖((F^[n] a : ℚ) : ℂ) - β‖ ≤ C_approx * (((F^[n] a).den : ℕ) : ℝ) ^ (-4 : ℤ) :=
    fun n m hn hm => approx_some_root_step Qk ck Qk₀ QkC S (d ^ k) eInf Rk δ₀
      (Nat.one_le_pow k d (by omega)) hck_pos hQkC_eq hQkC_ne hlc_ne rfl heInf_lt hsum_mult hmult_lt4
      hnorm_Ψ hδ₀_pos hδ_le1 hsep_inf hsep_fin (F^[n] a) (hQk_orbit_ne n) (hN_big n hn) (hΨ_bd n m hm)
  exact contradiction_of_approx_some F a k ha Qk ck Qk₀ hck_pos hQk₀ hpole1 QkC rfl hQkC_ne S rfl
    C_approx hC_pos N_big happrox_some

theorem ratFunc_square_is_poly_of_orbit_contain_infinite_integer
    {f : RatFunc ℚ} (hf : f.num.natDegree ≥ 2 ∨ f.denom.natDegree ≥ 2) {a : ℚ}
    (h : ∀ n : ℕ, (f.eval (RingHom.id ℚ))^[n] a ≠ 0) -- exclude the case that the `denom` is zero
    (ha : {m : ℤ | ∃ n : ℕ, m = (f.eval (RingHom.id ℚ))^[n] a}.Infinite) :
    ∃ g : Polynomial ℚ, g = f.eval C f := by
  classical
  set P : Polynomial ℚ := f.num
  set Q : Polynomial ℚ := f.denom
  set d : ℕ := max P.natDegree Q.natDegree
  have hd : 2 ≤ d := by rcases hf with h1 | h2 <;> omega
  have hcop : IsCoprime P Q := f.isCoprime_num_denom
  have hQ_ne : Q ≠ 0 := f.denom_ne_zero
  let F : ℚ → ℚ := f.eval (RingHom.id ℚ)
  -- Helper: `F x = P.eval x / Q.eval x`.
  have hF_eq : ∀ x : ℚ, F x = P.eval x / Q.eval x := fun x => rfl
  -- By `h`, the orbit NEVER hits a pole of `Q`!
  have hQ_orbit_ne : ∀ n : ℕ, Q.eval (F^[n] a) ≠ 0 := by
    intro n h0
    have h1 : F^[n + 1] a ≠ 0 := h (n + 1)
    rw [Function.iterate_succ_apply', hF_eq, h0, div_zero] at h1
    exact h1 rfl
  -- Relation between `iterPair P Q k` and `F^[k]` on the orbit!
  have hiter_eval : ∀ (k n : ℕ),
      (iterPair P Q k).2.eval (F^[n] a) ≠ 0 ∧
      F^[n + k] a = (iterPair P Q k).1.eval (F^[n] a) / (iterPair P Q k).2.eval (F^[n] a) := by
    intro k
    induction k with
    | zero =>
      intro n; simp [iterPair]
    | succ k ih =>
      intro n
      obtain ⟨hQk_ne, hFk_eq⟩ := ih n
      have hQ_next : Q.eval (F^[n + k] a) ≠ 0 := hQ_orbit_ne (n + k)
      have hQk_pow : ((iterPair P Q k).2.eval (F^[n] a)) ^ d ≠ 0 := pow_ne_zero d hQk_ne
      have hP1 : (iterPair P Q (k + 1)).1.eval (F^[n] a) =
          ((iterPair P Q k).2.eval (F^[n] a)) ^ d * P.eval (F^[n + k] a) := by
        rw [iterPair, compPair, homogEval_eval_eq P _ _ d (le_max_left _ _) _ hQk_ne, ← hFk_eq]
      have hQ1 : (iterPair P Q (k + 1)).2.eval (F^[n] a) =
          ((iterPair P Q k).2.eval (F^[n] a)) ^ d * Q.eval (F^[n + k] a) := by
        rw [iterPair, compPair, homogEval_eval_eq Q _ _ d (le_max_right _ _) _ hQk_ne, ← hFk_eq]
      refine ⟨by rw [hQ1]; exact mul_ne_zero hQk_pow hQ_next, ?_⟩
      rw [show n + (k + 1) = (n + k) + 1 by omega, Function.iterate_succ_apply', hF_eq, hP1, hQ1,
        mul_div_mul_left _ _ hQk_pow]
  -- Relation between `f.eval C f` and `iterPair P Q 2` in `RatFunc ℚ`!
  have hf2_eq : f.eval C f =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (iterPair P Q 2).1 /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (iterPair P Q 2).2 := by
    -- Compute `iterPair P Q 1 = (P, Q)`? Wait: `homogEval P X 1 d = P` and `homogEval Q X 1 d = Q`!
    have hiter1 : iterPair P Q 1 = (P, Q) := by
      have hhom : ∀ R : Polynomial ℚ, R.natDegree ≤ d → homogEval R Polynomial.X 1 d = R := by
        intro R hR
        ext i
        simp only [homogEval, one_pow, mul_one, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hi : i ≤ d
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          apply Finset.sum_eq_zero; intro j hj
          have : i ≠ j := by have := Finset.mem_range.mp hj; omega
          simp [this]
      simp only [iterPair, compPair]
      exact Prod.ext (hhom P (le_max_left _ _)) (hhom Q (le_max_right _ _))
    have hiter2 : iterPair P Q 2 = (homogEval P P Q d, homogEval Q P Q d) := by
      change compPair P Q (iterPair P Q 1).1 (iterPair P Q 1).2 = _
      rw [hiter1]; rfl
    rw [hiter2]
    -- Show `eval₂ C f R = algebraMap (homogEval R P Q d) / (algebraMap Q)^d`!
    have hQ_rf : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q ≠ 0 := fun h0 =>
      hQ_ne (RatFunc.algebraMap_injective ℚ (by rwa [map_zero]))
    have heval_rat : ∀ R : Polynomial ℚ, R.natDegree ≤ d →
        Polynomial.eval₂ C f R =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (homogEval R P Q d) /
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) ^ d := by
      intro R hR
      have hf_div : f = algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) Q :=
        (RatFunc.num_div_denom f).symm
      rw [Polynomial.eval₂_eq_sum_range' (f := C) (x := f) (Nat.lt_succ_of_le hR), homogEval, map_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i hi
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, map_mul, map_pow, map_pow, hf_div, div_pow]
      have hC_eq : C (R.coeff i) = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (R.coeff i)) := by
        change algebraMap ℚ (RatFunc ℚ) (R.coeff i) = _
        rw [IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (RatFunc ℚ), Polynomial.algebraMap_eq]
      rw [hC_eq]
      have hpow : (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) ^ d =
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) ^ i * (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [hpow]
      have hqi : (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) ^ i ≠ 0 := pow_ne_zero i hQ_rf
      have hqd : (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) ^ (d - i) ≠ 0 := pow_ne_zero (d - i) hQ_rf
      field_simp [hqi, hqd]; ring
    unfold RatFunc.eval
    rw [heval_rat P (le_max_left _ _), heval_rat Q (le_max_right _ _)]
    have hQd_ne : (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) ^ d ≠ 0 := pow_ne_zero d hQ_rf
    exact div_div_div_cancel_right₀ hQd_ne _ _
  -- Suppose for contradiction that `f.eval C f` is NOT a polynomial!
  by_contra hnot_poly
  have hQ2_pos : 1 ≤ (iterPair P Q 2).2.natDegree := by
    by_contra hlt
    have hQ2_0 : (iterPair P Q 2).2.natDegree = 0 := by omega
    have hQ2_ne : (iterPair P Q 2).2 ≠ 0 := by
      have h2 := hiter_eval 2 0
      intro h0; rw [h0, Polynomial.eval_zero] at h2; exact h2.1 rfl
    let c0 : ℚ := (iterPair P Q 2).2.coeff 0
    have hc0_ne : c0 ≠ 0 := by
      intro h0; apply hQ2_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQ2_0, show (iterPair P Q 2).2.coeff 0 = c0 from rfl, h0, map_zero]
    have hQ2_C : (iterPair P Q 2).2 = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hQ2_0
    apply hnot_poly
    refine ⟨Polynomial.C c0⁻¹ * (iterPair P Q 2).1, ?_⟩
    change algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c0⁻¹ * (iterPair P Q 2).1) = f.eval C f
    rw [hf2_eq, hQ2_C, map_mul]
    have hC0_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c0) ≠ 0 := fun h0 =>
      Polynomial.C_ne_zero.mpr hc0_ne (RatFunc.algebraMap_injective ℚ (by rwa [map_zero]))
    rw [eq_div_iff hC0_ne, mul_comm, ← mul_assoc, ← map_mul, ← Polynomial.C_mul,
      mul_inv_cancel₀ hc0_ne, map_one, map_one, one_mul]
  -- Lift `(P, Q)` to `ℂ` and apply `pole_multiplicity_bound` for `k = 6 * d`!
  set PC := P.map (algebraMap ℚ ℂ)
  set QC := Q.map (algebraMap ℚ ℂ)
  have hcopC : IsCoprime PC QC := isCoprime_map_hom (Polynomial.mapRingHom (algebraMap ℚ ℂ)) hcop
  have hdC : max PC.natDegree QC.natDegree = d := by
    simp [PC, QC, d, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
  have hQ2C_pos : 1 ≤ (iterPair PC QC 2).2.natDegree := by
    have hmap := congr_arg Prod.snd (iterPair_map (algebraMap ℚ ℂ) P Q 2)
    dsimp only at hmap
    rw [← hmap, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
    exact hQ2_pos
  have hpole := pole_multiplicity_bound hcopC (by omega) hQ2C_pos
  rw [hdC] at hpole
  set k := 6 * d
  -- Step A: Show height along the orbit `H(F^[n] a) → ∞`!
  obtain ⟨c_f, P₀, Q₀, hc_f, hP₀, hQ₀⟩ := clear_denom_pair P Q
  obtain ⟨_, ⟨c₁, hc₁_pos, hheight_step⟩⟩ := resultant_gcd_and_height_bound hcop (by omega) hc_f hP₀ hQ₀
  let Hrat : ℚ → ℕ := fun r => max r.num.natAbs r.den
  -- Since `ha` is infinite, `{F^[n] a | n ∈ ℕ}` is infinite, so `Hrat (F^[n] a)` is unbounded!
  have hH_unbounded : ∀ B : ℕ, ∃ n : ℕ, B < Hrat (F^[n] a) := by
    intro B
    have hfin : {m : ℤ | m.natAbs ≤ B}.Finite :=
      ((Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet).subset fun m hm => by
        simp only [Finset.mem_coe, Finset.mem_Icc]
        have hm' : m.natAbs ≤ B := hm
        have habs : |m| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hm'
        exact abs_le.mp habs
    obtain ⟨m, ⟨n, hn⟩, hbig⟩ := (ha.diff hfin).nonempty
    simp only [Set.mem_setOf_eq, not_le] at hbig
    refine ⟨n, ?_⟩
    rw [← hn]
    have hnum : ((m : ℚ).num).natAbs = m.natAbs := by simp
    exact lt_of_lt_of_le hbig (by rw [← hnum]; exact le_max_left _ _)
  -- Once `c₁ * H(x_{n₀})^(d - 1) ≥ 2`, `H(x_{n₀ + t}) ≥ 2^t * H(x_{n₀})`!
  let M₀ : ℕ := Nat.ceil (2 / c₁) + 2
  obtain ⟨n₀, hn₀⟩ := hH_unbounded M₀
  have hH_grow : ∀ t : ℕ, 2 ^ t * Hrat (F^[n₀] a) ≤ Hrat (F^[n₀ + t] a) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have hgeM : M₀ < Hrat (F^[n₀ + t] a) :=
        lt_of_lt_of_le hn₀ (le_trans (Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) t)) iht)
      have hstep : c₁ * (Hrat (F^[n₀ + t] a) : ℝ) ^ d ≤ (Hrat (F^[n₀ + t + 1] a) : ℝ) := by
        have h0 := hheight_step (F^[n₀ + t] a) (hQ_orbit_ne (n₀ + t))
        rw [← hF_eq] at h0
        simpa only [Function.iterate_succ_apply'] using h0
      have h1 : (2 : ℝ) * (Hrat (F^[n₀ + t] a) : ℝ) ≤ c₁ * (Hrat (F^[n₀ + t] a) : ℝ) ^ d := by
        have hH_pos : (0 : ℝ) < (Hrat (F^[n₀ + t] a) : ℝ) := by exact_mod_cast (by omega : 0 < Hrat (F^[n₀ + t] a))
        have hH_ge : 2 / c₁ ≤ (Hrat (F^[n₀ + t] a) : ℝ) := by
          have h1 : 2 / c₁ ≤ (Nat.ceil (2 / c₁) : ℝ) := Nat.le_ceil _
          have h2 : Nat.ceil (2 / c₁) ≤ Hrat (F^[n₀ + t] a) := by omega
          linarith [show (Nat.ceil (2 / c₁) : ℝ) ≤ (Hrat (F^[n₀ + t] a) : ℝ) by exact_mod_cast h2]
        have hcH : 2 ≤ c₁ * (Hrat (F^[n₀ + t] a) : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hc₁_pos).mp hH_ge
        have hpow_ge : (Hrat (F^[n₀ + t] a) : ℝ) ^ 2 ≤ (Hrat (F^[n₀ + t] a) : ℝ) ^ d :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Hrat (F^[n₀ + t] a))) hd
        nlinarith
      have h2 : (2 * Hrat (F^[n₀ + t] a) : ℕ) ≤ Hrat (F^[n₀ + t + 1] a) := by
        have : ((2 * Hrat (F^[n₀ + t] a) : ℕ) : ℝ) ≤ (Hrat (F^[n₀ + t + 1] a) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      calc 2 ^ (t + 1) * Hrat (F^[n₀] a) = 2 * (2 ^ t * Hrat (F^[n₀] a)) := by rw [pow_succ']; ring
        _ ≤ 2 * Hrat (F^[n₀ + t] a) := Nat.mul_le_mul_left 2 iht
        _ ≤ Hrat (F^[n₀ + (t + 1)] a) := by simpa [Nat.add_assoc] using h2
  have hH_tendsto : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B < Hrat (F^[n] a) := by
    intro B
    refine ⟨n₀ + B, fun n hn => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show n₀ ≤ n by omega)
    have ht : B ≤ t := by omega
    have h1 := hH_grow t
    have h2 : B < 2 ^ t := lt_of_le_of_lt ht Nat.lt_two_pow_self
    have h3 : 1 ≤ Hrat (F^[n₀] a) := by omega
    calc B < 2 ^ t := h2
      _ ≤ 2 ^ t * Hrat (F^[n₀] a) := Nat.le_mul_of_pos_right _ h3
      _ ≤ Hrat (F^[n₀ + t] a) := h1
  -- Step B: Resultant bound for `(Pk, Qk) := iterPair P Q k`!
  set Pk := (iterPair P Q k).1
  set Qk := (iterPair P Q k).2
  have hPkC : Pk.map (algebraMap ℚ ℂ) = (iterPair PC QC k).1 :=
    congr_arg Prod.fst (iterPair_map (algebraMap ℚ ℂ) P Q k)
  have hQkC : Qk.map (algebraMap ℚ ℂ) = (iterPair PC QC k).2 :=
    congr_arg Prod.snd (iterPair_map (algebraMap ℚ ℂ) P Q k)
  have hk_propsC := iterPair_props hcopC (by omega) k
  rw [hdC] at hk_propsC
  have hcop_k : IsCoprime Pk Qk := by
    -- Coprime over `ℂ` implies coprime over `ℚ`!
    rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnu
    let g := EuclideanDomain.gcd Pk Qk
    have hunitC : IsUnit (g.map (algebraMap ℚ ℂ)) :=
      hk_propsC.1.isUnit_of_dvd'
        (hPkC ▸ Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_left Pk Qk))
        (hQkC ▸ Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_right Pk Qk))
    have hdeg0 : g.natDegree = 0 := by
      have := Polynomial.natDegree_eq_zero_of_isUnit hunitC
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at this
    have hg_ne : g ≠ 0 := fun h0 => not_isUnit_zero (by rwa [h0, Polynomial.map_zero] at hunitC)
    exact hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hg_ne, hdeg0]; rfl))
  have hdk_eq : max Pk.natDegree Qk.natDegree = d ^ k := by
    have h1 := hk_propsC.2.1
    rw [← hPkC, ← hQkC, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at h1
    exact h1
  obtain ⟨ck, Pk₀, Qk₀, hck_pos, hPk₀, hQk₀⟩ := clear_denom_pair Pk Qk
  obtain ⟨⟨Rk, hRk_pos, hgcd_k⟩, _⟩ :=
    resultant_gcd_and_height_bound hcop_k (by rw [hdk_eq]; exact Nat.one_le_pow k d (by omega)) hck_pos hPk₀ hQk₀
  rw [hdk_eq] at hgcd_k
  -- Whenever `F^[n + k] a ∈ ℤ`, we get `|(homogEvalZ Qk₀ (d^k) u v)| ≤ Rk`!
  have hΨ_bd : ∀ (n : ℕ) (m : ℤ), (m : ℚ) = F^[n + k] a →
      (homogEvalZ Qk₀ (d ^ k) (F^[n] a).num ((F^[n] a).den : ℤ)).natAbs ≤ Rk := by
    intro n m hm
    set r := F^[n] a
    set u := r.num
    set v : ℤ := (r.den : ℤ)
    have hv_ne : v ≠ 0 := by dsimp only [v]; exact_mod_cast r.pos.ne'
    have hPk₀_le : Pk₀.natDegree ≤ d ^ k := by
      have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective Pk₀
      rw [hPk₀, Polynomial.natDegree_C_mul (by exact_mod_cast hck_pos.ne')] at h1
      rw [← h1, ← hdk_eq]; exact le_max_left _ _
    have hQk₀_le : Qk₀.natDegree ≤ d ^ k := by
      have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective Qk₀
      rw [hQk₀, Polynomial.natDegree_C_mul (by exact_mod_cast hck_pos.ne')] at h1
      rw [← h1, ← hdk_eq]; exact le_max_right _ _
    set Φ := homogEvalZ Pk₀ (d ^ k) u v
    set Ψ := homogEvalZ Qk₀ (d ^ k) u v
    have heval := hiter_eval k n
    have huv_r : (u : ℚ) / (v : ℚ) = r := Rat.num_div_den r
    have hm_div : (m : ℚ) = (Φ : ℚ) / (Ψ : ℚ) := by
      have heval2 : F^[n + k] a = Pk.eval r / Qk.eval r := heval.2
      rw [hm, heval2]
      have h1 : (Φ : ℚ) = (v : ℚ) ^ (d ^ k) * (Pk₀.map (Int.castRingHom ℚ)).eval ((u : ℚ) / (v : ℚ)) :=
        homogEvalZ_cast_rat Pk₀ (d ^ k) hPk₀_le u v hv_ne
      have h2 : (Ψ : ℚ) = (v : ℚ) ^ (d ^ k) * (Qk₀.map (Int.castRingHom ℚ)).eval ((u : ℚ) / (v : ℚ)) :=
        homogEvalZ_cast_rat Qk₀ (d ^ k) hQk₀_le u v hv_ne
      rw [huv_r, hPk₀, Polynomial.eval_mul, Polynomial.eval_C] at h1
      rw [huv_r, hQk₀, Polynomial.eval_mul, Polynomial.eval_C] at h2
      rw [h1, h2]
      have hfac : (v : ℚ) ^ (d ^ k) * (ck : ℚ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hv_ne)) (by exact_mod_cast hck_pos.ne')
      have hQkr_ne : Qk.eval r ≠ 0 := heval.1
      field_simp [hfac, hQkr_ne]; ring
    have hΨ_ne : Ψ ≠ 0 := by
      intro h0
      have h2 : (Ψ : ℚ) = (v : ℚ) ^ (d ^ k) * (Qk₀.map (Int.castRingHom ℚ)).eval ((u : ℚ) / (v : ℚ)) :=
        homogEvalZ_cast_rat Qk₀ (d ^ k) hQk₀_le u v hv_ne
      rw [h0, Int.cast_zero, huv_r, hQk₀, Polynomial.eval_mul, Polynomial.eval_C] at h2
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hv_ne))
        (mul_ne_zero (by exact_mod_cast hck_pos.ne') heval.1) h2.symm
    have hΦ_eq : Φ = m * Ψ := by
      have h1 : (Φ : ℚ) = (m : ℚ) * (Ψ : ℚ) := ((eq_div_iff (by exact_mod_cast hΨ_ne)).mp hm_div).symm
      exact_mod_cast h1
    have hdvd_Ψ : Ψ.natAbs ∣ Int.gcd Φ Ψ := by
      rw [hΦ_eq]
      exact Nat.dvd_gcd (by rw [Int.natAbs_mul]; exact dvd_mul_left _ _) (dvd_refl _)
    exact Nat.le_of_dvd hRk_pos (dvd_trans hdvd_Ψ (hgcd_k u v (Int.isCoprime_iff_nat_coprime.mpr r.reduced)))
  exact diophantine_contradiction_from_Qk0 F a d k hd ha Qk ck Qk₀ hck_pos hQk₀
    (by rw [hQkC]; exact hpole.1)
    (by rw [hQkC, ← hk_propsC.2.1]; exact le_max_right _ _)
    (fun β hβ => by rw [hQkC]; exact hpole.2 β (by rwa [← hQkC]))
    (fun n => (hiter_eval k n).1) hH_tendsto Rk hRk_pos hΨ_bd
