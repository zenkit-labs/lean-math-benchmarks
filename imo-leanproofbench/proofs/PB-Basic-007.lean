import Mathlib

open Polynomial

private lemma coeff_abs_le_two (f : ℤ[X]) (hlc : f.leadingCoeff = 3) (hdeg : 1 ≤ f.degree)
    (hrec : ∀ (i : ℕ), i < f.degree → f.coeff (i + 1) = f.eval (f.coeff i)) :
    ∀ k < f.natDegree, |f.coeff k| ≤ 2 := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hdeg
    exact absurd hdeg (by decide)
  have hdeg_eq : f.degree = (f.natDegree : WithBot ℕ) := degree_eq_natDegree hf_ne
  have hn_pos : 1 ≤ f.natDegree := by
    rw [hdeg_eq] at hdeg
    exact_mod_cast hdeg
  have hrec' : ∀ i < f.natDegree, f.coeff (i + 1) = f.eval (f.coeff i) := by
    intro i hi
    apply hrec i
    rw [hdeg_eq]
    exact_mod_cast hi
  have hcn : f.coeff f.natDegree = 3 := by
    rw [leadingCoeff] at hlc
    exact hlc
  let S : Finset ℕ := Finset.range (f.natDegree + 1)
  have hS_ne : S.Nonempty := ⟨f.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image S (fun j => |f.coeff j|) hS_ne
  let M : ℤ := |f.coeff k0|
  have hM_ge3 : 3 ≤ M := by
    have hmem : f.natDegree ∈ S := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hle := hk0_max f.natDegree hmem
    rw [hcn] at hle
    norm_num at hle
    exact hle
  have hcoeff_le_M : ∀ j ≤ f.natDegree, |f.coeff j| ≤ M := by
    intro j hj
    exact hk0_max j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hk_lt_M : ∀ k < f.natDegree, |f.coeff k| < M := by
    intro k hk
    by_contra hge
    push_neg at hge
    have hk_eq : |f.coeff k| = M := le_antisymm (hcoeff_le_M k hk.le) hge
    have heval : f.coeff (k + 1) = f.eval (f.coeff k) := hrec' k hk
    have hle_next : |f.eval (f.coeff k)| ≤ M := by
      rw [← heval]
      exact hcoeff_le_M (k + 1) hk
    have hsum_split : f.eval (f.coeff k) =
        3 * (f.coeff k) ^ f.natDegree + ∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hcn]
      ring
    have hsum_bound : |∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j| ≤
        ∑ j ∈ Finset.range f.natDegree, M * M ^ j := by
      calc
        |∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j|
          ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j * (f.coeff k) ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range f.natDegree, M * M ^ j := by
            apply Finset.sum_le_sum
            intro j hj
            rw [abs_mul, abs_pow, hk_eq]
            have hjle : j ≤ f.natDegree := (Finset.mem_range.mp hj).le
            exact mul_le_mul_of_nonneg_right (hcoeff_le_M j hjle) (by positivity)
    have hgeom : (M - 1) * ∑ j ∈ Finset.range f.natDegree, M ^ j = M ^ f.natDegree - 1 := by
      have h := geom_sum_mul M f.natDegree
      linarith
    have hsum_M : (M - 1) * ∑ j ∈ Finset.range f.natDegree, M * M ^ j = M * (M ^ f.natDegree - 1) := by
      rw [← Finset.mul_sum]
      calc
        (M - 1) * (M * ∑ j ∈ Finset.range f.natDegree, M ^ j)
          = M * ((M - 1) * ∑ j ∈ Finset.range f.natDegree, M ^ j) := by ring
        _ = M * (M ^ f.natDegree - 1) := by rw [hgeom]
    have hlead : |3 * (f.coeff k) ^ f.natDegree| = 3 * M ^ f.natDegree := by
      rw [abs_mul, abs_pow, hk_eq]
      norm_num
    have htri : 3 * M ^ f.natDegree - |∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j| ≤
        |f.eval (f.coeff k)| := by
      rw [hsum_split, ← hlead]
      have h1 := abs_add_le (3 * (f.coeff k) ^ f.natDegree +
          ∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j)
          (-(∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j))
      simp only [add_neg_cancel_right, abs_neg] at h1
      linarith
    have hM1_nonneg : (0 : ℤ) ≤ M - 1 := by linarith
    have h1 : 3 * M ^ f.natDegree - ∑ j ∈ Finset.range f.natDegree, M * M ^ j ≤ M := by linarith
    have hmul : (M - 1) * (3 * M ^ f.natDegree - ∑ j ∈ Finset.range f.natDegree, M * M ^ j) ≤
        (M - 1) * M := mul_le_mul_of_nonneg_left h1 hM1_nonneg
    rw [mul_sub, hsum_M] at hmul
    have hMn : M ≤ M ^ f.natDegree := by
      calc
        M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ f.natDegree := pow_le_pow_right₀ (by linarith) hn_pos
    have hMn_ge : M * M ≤ (2 * M - 3) * M ^ f.natDegree := by
      have h2m : M ≤ 2 * M - 3 := by linarith
      calc
        M * M ≤ M * M ^ f.natDegree := mul_le_mul_of_nonneg_left hMn (by linarith)
        _ ≤ (2 * M - 3) * M ^ f.natDegree := mul_le_mul_of_nonneg_right h2m (by positivity)
    have hdiff : (M - 1) * (3 * M ^ f.natDegree) - M * (M ^ f.natDegree - 1) =
        (2 * M - 3) * M ^ f.natDegree + M := by ring
    have hrhs : (M - 1) * M = M * M - M := by ring
    linarith
  have hM_eq3 : M = 3 := by
    by_cases hkn : k0 = f.natDegree
    · subst hkn; simp [M, hcn]
    · have hklt : k0 < f.natDegree := by
        have := Finset.mem_range.mp hk0_mem
        omega
      exact absurd (hk_lt_M k0 hklt) (lt_irrefl M)
  intro k hk
  have := hk_lt_M k hk
  omega

private lemma coeff_abs_le_one (f : ℤ[X]) (hlc : f.leadingCoeff = 3) (hdeg : 1 ≤ f.degree)
    (hrec : ∀ (i : ℕ), i < f.degree → f.coeff (i + 1) = f.eval (f.coeff i)) :
    ∀ k < f.natDegree, |f.coeff k| ≤ 1 := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hdeg
    exact absurd hdeg (by decide)
  have hdeg_eq : f.degree = (f.natDegree : WithBot ℕ) := degree_eq_natDegree hf_ne
  have hn_pos : 1 ≤ f.natDegree := by
    rw [hdeg_eq] at hdeg
    exact_mod_cast hdeg
  have hrec' : ∀ i < f.natDegree, f.coeff (i + 1) = f.eval (f.coeff i) := by
    intro i hi
    apply hrec i
    rw [hdeg_eq]
    exact_mod_cast hi
  have hcn : f.coeff f.natDegree = 3 := by
    rw [leadingCoeff] at hlc
    exact hlc
  have hle2 := coeff_abs_le_two f hlc hdeg hrec
  intro k hk
  by_contra hgt
  push_neg at hgt
  have hk_eq : |f.coeff k| = 2 := by
    have := hle2 k hk
    omega
  have heval : f.coeff (k + 1) = f.eval (f.coeff k) := hrec' k hk
  have hle_next : |f.eval (f.coeff k)| ≤ 3 := by
    rw [← heval]
    by_cases hkn : k + 1 = f.natDegree
    · rw [hkn, hcn]; norm_num
    · have : k + 1 < f.natDegree := by omega
      have := hle2 (k + 1) this
      omega
  have hsum_split : f.eval (f.coeff k) =
      3 * (f.coeff k) ^ f.natDegree + ∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hcn]
    ring
  have hsum_bound : |∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j| ≤
      ∑ j ∈ Finset.range f.natDegree, (2 : ℤ) * 2 ^ j := by
    calc
      |∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j|
        ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j * (f.coeff k) ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range f.natDegree, (2 : ℤ) * 2 ^ j := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul, abs_pow, hk_eq]
          exact mul_le_mul_of_nonneg_right (hle2 j (Finset.mem_range.mp hj)) (by positivity)
  have hgeom : ∑ j ∈ Finset.range f.natDegree, (2 : ℤ) * 2 ^ j = 2 * ((2 : ℤ) ^ f.natDegree - 1) := by
    rw [← Finset.mul_sum]
    have h := geom_sum_mul (2 : ℤ) f.natDegree
    linarith
  have hlead : |3 * (f.coeff k) ^ f.natDegree| = 3 * (2 : ℤ) ^ f.natDegree := by
    rw [abs_mul, abs_pow, hk_eq]
    norm_num
  have htri : 3 * (2 : ℤ) ^ f.natDegree - |∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j| ≤
      |f.eval (f.coeff k)| := by
    rw [hsum_split, ← hlead]
    have h1 := abs_add_le (3 * (f.coeff k) ^ f.natDegree +
        ∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j)
        (-(∑ j ∈ Finset.range f.natDegree, f.coeff j * (f.coeff k) ^ j))
    simp only [add_neg_cancel_right, abs_neg] at h1
    linarith
  have h2n : (2 : ℤ) ≤ (2 : ℤ) ^ f.natDegree := by
    calc
      (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℤ) ^ f.natDegree := pow_le_pow_right₀ (by norm_num) hn_pos
  linarith

private lemma coeff_inj_and_ne_zero (f : ℤ[X]) (hlc : f.leadingCoeff = 3) (hdeg : 1 ≤ f.degree)
    (hrec : ∀ (i : ℕ), i < f.degree → f.coeff (i + 1) = f.eval (f.coeff i)) :
    (∀ i j, i < f.natDegree → j < f.natDegree → f.coeff i = f.coeff j → i = j) ∧
    (∀ k < f.natDegree, f.coeff k ≠ 0) := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hdeg
    exact absurd hdeg (by decide)
  have hdeg_eq : f.degree = (f.natDegree : WithBot ℕ) := degree_eq_natDegree hf_ne
  have hrec' : ∀ i < f.natDegree, f.coeff (i + 1) = f.eval (f.coeff i) := by
    intro i hi
    apply hrec i
    rw [hdeg_eq]
    exact_mod_cast hi
  have hcn : f.coeff f.natDegree = 3 := by
    rw [leadingCoeff] at hlc
    exact hlc
  have hle1 := coeff_abs_le_one f hlc hdeg hrec
  have hinj : ∀ i j, i < f.natDegree → j < f.natDegree → f.coeff i = f.coeff j → i = j := by
    have hlt_false : ∀ i j, i < j → j < f.natDegree → f.coeff i = f.coeff j → False := by
      intro i j hij hj heq
      have hshift : ∀ m, j + m ≤ f.natDegree → f.coeff (i + m) = f.coeff (j + m) := by
        intro m
        induction m with
        | zero => intro _; simpa using heq
        | succ m ih =>
          intro hm
          have hjm : j + m < f.natDegree := by omega
          have him : i + m < f.natDegree := by omega
          have hprev := ih (by omega)
          rw [show i + (m + 1) = (i + m) + 1 by omega, show j + (m + 1) = (j + m) + 1 by omega]
          rw [hrec' (i + m) him, hrec' (j + m) hjm, hprev]
      have hm := hshift (f.natDegree - j) (by omega)
      rw [show j + (f.natDegree - j) = f.natDegree by omega, hcn] at hm
      have hlt : i + (f.natDegree - j) < f.natDegree := by omega
      have h1 := hle1 (i + (f.natDegree - j)) hlt
      rw [hm] at h1
      norm_num at h1
    intro i j hi hj heq
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (fun h' => hlt_false i j h hj h')
    · exact h
    · exact absurd heq.symm (fun h' => hlt_false j i h hi h')
  refine ⟨hinj, ?_⟩
  intro k hk hzero
  have hnext : f.coeff (k + 1) = f.coeff 0 := by
    rw [hrec' k hk, hzero, ← coeff_zero_eq_eval_zero]
  by_cases hkn : k + 1 = f.natDegree
  · rw [hkn, hcn] at hnext
    have hn_pos : 0 < f.natDegree := by omega
    have h1 := hle1 0 hn_pos
    rw [← hnext] at h1
    norm_num at h1
  · have hlt : k + 1 < f.natDegree := by omega
    have hn_pos : 0 < f.natDegree := by omega
    have heq := hinj (k + 1) 0 hlt hn_pos hnext
    omega

private lemma PBBasic007_classify
    (f : ℤ[X]) (hlc : f.leadingCoeff = 3) (hdeg : 1 ≤ f.degree)
    (hrec : ∀ (i : ℕ), i < f.degree → f.coeff (i + 1) = f.eval (f.coeff i)) :
    f = 3 * X ^ 2 + 1 * X - 1 := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hdeg
    exact absurd hdeg (by decide)
  have hdeg_eq : f.degree = (f.natDegree : WithBot ℕ) := degree_eq_natDegree hf_ne
  have hn_pos : 1 ≤ f.natDegree := by
    rw [hdeg_eq] at hdeg
    exact_mod_cast hdeg
  have hrec' : ∀ i < f.natDegree, f.coeff (i + 1) = f.eval (f.coeff i) := by
    intro i hi
    apply hrec i
    rw [hdeg_eq]
    exact_mod_cast hi
  have hcn : f.coeff f.natDegree = 3 := by
    rw [leadingCoeff] at hlc
    exact hlc
  have hle1 := coeff_abs_le_one f hlc hdeg hrec
  obtain ⟨hinj, hne0⟩ := coeff_inj_and_ne_zero f hlc hdeg hrec
  have hpm1 : ∀ k < f.natDegree, f.coeff k = 1 ∨ f.coeff k = -1 := by
    intro k hk
    have h1 := hle1 k hk
    have h2 := hne0 k hk
    rcases abs_cases (f.coeff k) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
  have hn_le2 : f.natDegree ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have h0 := hpm1 0 (by omega)
    have h1 := hpm1 1 (by omega)
    have h2 := hpm1 2 (by omega)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (hinj 0 1 (by omega) (by omega) (by omega)) (by omega)
    · exact absurd (hinj 0 1 (by omega) (by omega) (by omega)) (by omega)
    · exact absurd (hinj 0 2 (by omega) (by omega) (by omega)) (by omega)
    · exact absurd (hinj 1 2 (by omega) (by omega) (by omega)) (by omega)
    · exact absurd (hinj 1 2 (by omega) (by omega) (by omega)) (by omega)
    · exact absurd (hinj 0 2 (by omega) (by omega) (by omega)) (by omega)
    · exact absurd (hinj 0 1 (by omega) (by omega) (by omega)) (by omega)
    · exact absurd (hinj 0 1 (by omega) (by omega) (by omega)) (by omega)
  interval_cases hn : f.natDegree
  · have h0 := hpm1 0 (by omega)
    have hr0 := hrec' 0 (by omega)
    have hev : f.eval (f.coeff 0) = f.coeff 0 + 3 * f.coeff 0 := by
      rw [Polynomial.eval_eq_sum_range, hn]
      simp [Finset.sum_range_succ, hcn]
    rw [hcn, hev] at hr0
    omega
  · have h0 := hpm1 0 (by omega)
    have h1 := hpm1 1 (by omega)
    have hr0 := hrec' 0 (by omega)
    have hev : ∀ x : ℤ, f.eval x = f.coeff 0 + f.coeff 1 * x + 3 * x ^ 2 := by
      intro x
      rw [Polynomial.eval_eq_sum_range, hn]
      simp [Finset.sum_range_succ, hcn]
    rw [hev] at hr0
    have hpair : f.coeff 0 = -1 ∧ f.coeff 1 = 1 := by
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · rw [h0, h1] at hr0; norm_num at hr0
      · rw [h0, h1] at hr0; norm_num at hr0
      · exact ⟨h0, h1⟩
      · rw [h0, h1] at hr0; norm_num at hr0
    obtain ⟨hc0, hc1⟩ := hpair
    ext k
    by_cases hk : k ≤ 2
    · interval_cases k
      · simp [hc0, coeff_X_pow, coeff_X, coeff_one]
      · simp [hc1, coeff_X_pow, coeff_X, coeff_one]
      · simp [hcn, coeff_X_pow, coeff_X, coeff_one]
    · have hkgt : f.natDegree < k := by omega
      rw [coeff_eq_zero_of_natDegree_lt hkgt]
      have hk2 : k ≠ 2 := by omega
      have hk1 : 1 ≠ k := by omega
      have hk0 : k ≠ 0 := by omega
      simp [coeff_X_pow, coeff_X, coeff_one, hk2, hk1, hk0]

/-
Determine all positive integers $n$ and integer sequences $a_0, a_1,\ldots, a_n$ such that $a_n = 3$ and
\[f(a_{i-1}) = a_i\]
for all $i = 1,2,\ldots,n$, where $f(x) = a_n x^n + a_{n-1} x^{n-1} + \cdots + a_1 x + a_0$.

-/
open Polynomial

theorem PBBasic007 :
    { f : ℤ[X] | f.leadingCoeff = 3 ∧ 1 ≤ f.degree ∧
      ∀ (i : ℕ), i < f.degree → f.coeff (i + 1) = f.eval (f.coeff i) } =
    {3 * X ^ 2 + 1 * X - 1} := by
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlc, hdeg, hrec⟩
    exact PBBasic007_classify f hlc hdeg hrec
  · rintro rfl
    have hnat : (3 * X ^ 2 + 1 * X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    have hdeg : (3 * X ^ 2 + 1 * X - 1 : ℤ[X]).degree = 2 := by compute_degree!
    refine ⟨?_, ?_, ?_⟩
    · rw [leadingCoeff, hnat]
      simp [coeff_X_pow, coeff_X, coeff_one]
    · rw [hdeg]
      decide
    · intro i hi
      rw [hdeg] at hi
      have hi2 : i < 2 := by exact_mod_cast hi
      interval_cases i <;>
        simp [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, coeff_X_pow, coeff_X, coeff_one]
