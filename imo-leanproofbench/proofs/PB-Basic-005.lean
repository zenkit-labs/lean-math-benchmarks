import Mathlib

/-
Let $P$ be a polynomial with real coefficients whose leading coefficient is $1$. Suppose that for all nonzero real numbers $x$, we have $P(x) + P(1/x) = \frac{P(x + 1/x) + P(x - 1/x)}{2}$. Determine all possibilities for $P$.

-/
open Polynomial

private lemma eval_neg_eq (P : ℝ[X])
    (h : ∀ x ≠ 0, P.eval x + P.eval (1 / x)
      = 1 / 2 * (P.eval (x + 1 / x) + P.eval (x - 1 / x))) :
    ∀ y : ℝ, P.eval (-y) = P.eval y := by
  intro y
  set s : ℝ := √(y ^ 2 + 4)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
  set x : ℝ := (y + s) / 2
  have hxpos : 0 < x := by
    have : -y < s := by nlinarith
    dsimp [x]
    linarith
  have hxne : x ≠ 0 := hxpos.ne'
  have hxy : x - 1 / x = y := by
    field_simp [hxne]
    dsimp [x]
    nlinarith [hsq]
  have h1 := h x hxne
  have h2 := h (1 / x) (one_div_ne_zero hxne)
  have hinv : 1 / (1 / x) = x := one_div_one_div x
  rw [hinv] at h2
  have hneg : 1 / x - x = -y := by linarith
  have hsum : 1 / x + x = x + 1 / x := add_comm _ _
  rw [hsum, hneg] at h2
  rw [hxy] at h1
  linarith

private lemma coeff_odd_zero (P : ℝ[X]) (heven : ∀ y : ℝ, P.eval (-y) = P.eval y)
    {k : ℕ} (hk : Odd k) : P.coeff k = 0 := by
  have hcomp : P.comp (-X) = P := by
    apply Polynomial.funext
    intro x
    simp [heven x]
  have hc : ∀ Q : ℝ[X], (Q.comp (-X)).coeff k = (-1 : ℝ) ^ k * Q.coeff k := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [add_comp, coeff_add, hp, hq]
      ring
    | monomial m a =>
      rw [monomial_comp]
      have hpow : (-X : ℝ[X]) ^ m = C ((-1 : ℝ) ^ m) * X ^ m := by
        rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← map_pow]
      rw [hpow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
      by_cases hm : k = m
      · subst hm; simp; ring
      · simp [hm, Ne.symm hm]
  have h1 : (P.comp (-X)).coeff k = P.coeff k := congr_arg (fun Q : ℝ[X] => Q.coeff k) hcomp
  rw [hc P, hk.neg_one_pow] at h1
  linarith

private lemma coeff_identity (P : ℝ[X]) (n : ℕ) (hn : P.natDegree ≤ n)
    (h : ∀ x ≠ 0, P.eval x + P.eval (1 / x)
      = 1 / 2 * (P.eval (x + 1 / x) + P.eval (x - 1 / x))) :
    (2 : ℝ[X]) * (X ^ n * P + ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ (n - i))
      = ∑ i ∈ Finset.range (n + 1), C (P.coeff i) *
          (X ^ (n - i) * ((X ^ 2 + 1) ^ i + (X ^ 2 - 1) ^ i)) := by
  let L : ℝ[X] := (2 : ℝ[X]) * (X ^ n * P + ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ (n - i))
  let R : ℝ[X] := ∑ i ∈ Finset.range (n + 1), C (P.coeff i) *
          (X ^ (n - i) * ((X ^ 2 + 1) ^ i + (X ^ 2 - 1) ^ i))
  have hX : X * L = X * R := by
    apply Polynomial.funext
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [eval_mul, eval_X]
      congr 1
      have hP : ∀ z : ℝ, P.eval z = ∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i := fun z =>
        P.eval_eq_sum_range' (Nat.lt_succ_of_le hn) z
      have hL : L.eval x = 2 * x ^ n * (P.eval x + P.eval (1 / x)) := by
        simp only [L, eval_mul, eval_ofNat, eval_add, eval_pow, eval_X, eval_finset_sum, eval_C]
        rw [hP (1 / x)]
        have hsum : ∑ i ∈ Finset.range (n + 1), P.coeff i * x ^ (n - i) =
            ∑ i ∈ Finset.range (n + 1), x ^ n * (P.coeff i * (1 / x) ^ i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : x ^ n * (1 / x) ^ i = x ^ (n - i) := by
            rw [one_div_pow, mul_one_div, ← pow_sub_mul_pow x hin, mul_div_cancel_right₀ _ (pow_ne_zero i hx)]
          linear_combination -P.coeff i * hpow
        rw [hsum, ← Finset.mul_sum]
        ring
      have hR : R.eval x = x ^ n * (P.eval (x + 1 / x) + P.eval (x - 1 / x)) := by
        simp only [R, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_sub, eval_one]
        rw [hP (x + 1 / x), hP (x - 1 / x), ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : x ^ n * (x + 1 / x) ^ i = x ^ (n - i) * (x ^ 2 + 1) ^ i := by
          have : x ^ i * (x + 1 / x) ^ i = (x ^ 2 + 1) ^ i := by
            rw [← mul_pow]
            congr 1
            field_simp [hx]
          rw [← pow_sub_mul_pow x hin, mul_assoc, this]
        have h2 : x ^ n * (x - 1 / x) ^ i = x ^ (n - i) * (x ^ 2 - 1) ^ i := by
          have : x ^ i * (x - 1 / x) ^ i = (x ^ 2 - 1) ^ i := by
            rw [← mul_pow]
            congr 1
            field_simp [hx]
          rw [← pow_sub_mul_pow x hin, mul_assoc, this]
        linear_combination -P.coeff i * (h1 + h2)
      rw [hL, hR, h x hx]
      ring
  exact mul_left_cancel₀ X_ne_zero hX

private lemma binom_diff_coeff (i m : ℕ) :
    ((X ^ 2 + 1 : ℝ[X]) ^ i + (X ^ 2 - 1 : ℝ[X]) ^ i - 2 * X ^ (2 * i)).coeff m =
      ∑ k ∈ Finset.range (i + 1),
        if 2 * k = m ∧ k ≠ i then
          (i.choose k : ℝ) * (1 + (-1 : ℝ) ^ (i - k))
        else 0 := by
  have h1 : (X ^ 2 + 1 : ℝ[X]) ^ i =
      ∑ k ∈ Finset.range (i + 1), C (i.choose k : ℝ) * X ^ (2 * k) := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (2 * k))]
    simp [mul_comm]
  have h2 : (X ^ 2 - 1 : ℝ[X]) ^ i =
      ∑ k ∈ Finset.range (i + 1), C ((i.choose k : ℝ) * (-1 : ℝ) ^ (i - k)) * X ^ (2 * k) := by
    rw [sub_eq_add_neg, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    have hneg : (-1 : ℝ[X]) ^ (i - k) = C ((-1 : ℝ) ^ (i - k)) := by simp
    rw [hneg, ← pow_mul]
    simp only [map_mul, map_natCast]
    ring
  have h3 : (X ^ 2 + 1 : ℝ[X]) ^ i + (X ^ 2 - 1 : ℝ[X]) ^ i - 2 * X ^ (2 * i) =
      ∑ k ∈ Finset.range (i + 1),
        (if k ≠ i then C ((i.choose k : ℝ) * (1 + (-1 : ℝ) ^ (i - k))) * X ^ (2 * k) else 0) := by
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_range_succ]
    have hlast : C (i.choose i : ℝ) * X ^ (2 * i) +
        C ((i.choose i : ℝ) * (-1 : ℝ) ^ (i - i)) * X ^ (2 * i) = 2 * X ^ (2 * i) := by
      simp
      ring
    rw [hlast, add_sub_cancel_right]
    rw [Finset.sum_range_succ, if_neg (by simp), add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hne : k ≠ i := ne_of_lt (Finset.mem_range.mp hk)
    rw [if_pos hne]
    simp only [map_mul, map_add, map_one]
    ring
  rw [h3, finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hne : k ≠ i
  · rw [if_pos hne, coeff_C_mul_X_pow]
    by_cases h2k : 2 * k = m
    · simp [hne, h2k]
    · simp [hne, h2k, Ne.symm h2k]
  · simp [hne]

private lemma degree_le_four (P : ℝ[X]) (hmon : P.Monic)
    (h : ∀ x ≠ 0, P.eval x + P.eval (1 / x)
      = 1 / 2 * (P.eval (x + 1 / x) + P.eval (x - 1 / x))) :
    P.natDegree ≤ 4 := by
  by_contra hgt
  push_neg at hgt
  set n := P.natDegree
  have hn5 : 5 ≤ n := hgt
  have hid := coeff_identity P n le_rfl h
  have hPsum : (2 : ℝ[X]) * (X ^ n * P) =
      ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * (X ^ (n - i) * (2 * X ^ (2 * i))) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (X : ℝ[X]) ^ (n - i) * X ^ (2 * i) = X ^ n * X ^ i := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    linear_combination -2 * C (P.coeff i) * hpow
  have hsub : (2 : ℝ[X]) * ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ (n - i) =
      ∑ i ∈ Finset.range (n + 1), C (P.coeff i) *
        (X ^ (n - i) * ((X ^ 2 + 1) ^ i + (X ^ 2 - 1) ^ i - 2 * X ^ (2 * i))) := by
    have h1 : (2 : ℝ[X]) * ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ (n - i) =
        (∑ i ∈ Finset.range (n + 1), C (P.coeff i) *
          (X ^ (n - i) * ((X ^ 2 + 1) ^ i + (X ^ 2 - 1) ^ i))) - (2 : ℝ[X]) * (X ^ n * P) := by
      rw [← hid]; ring
    rw [h1, hPsum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcoeff_eq :
      ((2 : ℝ[X]) * ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ (n - i)).coeff (2 * n - 4) =
      (∑ i ∈ Finset.range (n + 1), C (P.coeff i) *
        (X ^ (n - i) * ((X ^ 2 + 1) ^ i + (X ^ 2 - 1) ^ i - 2 * X ^ (2 * i)))).coeff (2 * n - 4) :=
    congr_arg (fun Q : ℝ[X] => Q.coeff (2 * n - 4)) hsub
  have hL0 : ((2 : ℝ[X]) * ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * X ^ (n - i)).coeff (2 * n - 4) = 0 := by
    rw [show (2 : ℝ[X]) = C (2 : ℝ) by rw [map_ofNat], coeff_C_mul, finset_sum_coeff]
    have : ∀ i ∈ Finset.range (n + 1), (C (P.coeff i) * X ^ (n - i)).coeff (2 * n - 4) = 0 := by
      intro i hi
      rw [coeff_C_mul_X_pow]
      rw [if_neg]
      omega
    rw [Finset.sum_eq_zero this, mul_zero]
  have hR_pos : (∑ i ∈ Finset.range (n + 1), C (P.coeff i) *
        (X ^ (n - i) * ((X ^ 2 + 1) ^ i + (X ^ 2 - 1) ^ i - 2 * X ^ (2 * i)))).coeff (2 * n - 4)
      = (n.choose (n - 2) : ℝ) * 2 := by
    rw [finset_sum_coeff, Finset.sum_range_succ]
    have hprev : ∑ i ∈ Finset.range n,
        (C (P.coeff i) * (X ^ (n - i) * ((X ^ 2 + 1) ^ i + (X ^ 2 - 1) ^ i - 2 * X ^ (2 * i)))).coeff (2 * n - 4) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      rw [coeff_C_mul, coeff_X_pow_mul']
      split_ifs with hle
      · rw [binom_diff_coeff]
        have hsum0 : ∑ k ∈ Finset.range (i + 1),
            (if 2 * k = 2 * n - 4 - (n - i) ∧ k ≠ i then
              (i.choose k : ℝ) * (1 + (-1 : ℝ) ^ (i - k))
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          split_ifs with hcond
          · rcases hcond with ⟨h2k, hne⟩
            have hki1 : k = i - 1 := by omega
            have hik1 : i - k = 1 := by omega
            rw [hik1]
            norm_num
          · rfl
        rw [hsum0, mul_zero]
      · simp
    rw [hprev, zero_add, Nat.sub_self, pow_zero, one_mul, coeff_C_mul,
      hmon.coeff_natDegree, one_mul, binom_diff_coeff]
    rw [Finset.sum_eq_single (n - 2)]
    · rw [if_pos ⟨by omega, by omega⟩]
      have : n - (n - 2) = 2 := by omega
      rw [this]
      norm_num
    · intro k hk hkne
      rw [if_neg]
      rintro ⟨h2k, _⟩
      omega
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_range]
      omega
  rw [hL0, hR_pos] at hcoeff_eq
  have hchoose : 0 < n.choose (n - 2) := Nat.choose_pos (by omega)
  have hpos : (0 : ℝ) < (n.choose (n - 2) : ℝ) * 2 := by positivity
  linarith

theorem PBBasic005 :
    {P : ℝ[X] | P.Monic ∧ ∀ x ≠ 0, P.eval x + P.eval (1 / x)
      = 1 / 2 * (P.eval (x + 1 / x) + P.eval (x - 1 / x))}
    = {X ^ 4 + a • X ^ 2 + 6 | (a : ℝ) } ∪ {X ^ 2} := by
  ext P
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hmon, h⟩
    have heven := eval_neg_eq P h
    have hdeg_le := degree_le_four P hmon h
    have hdeg_even : Even P.natDegree := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have h0 := coeff_odd_zero P heven hodd
      have h1 := hmon.coeff_natDegree
      linarith
    have hdeg_ne0 : P.natDegree ≠ 0 := by
      intro h0
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon h0
      have h1 := h 1 one_ne_zero
      rw [hP1] at h1
      simp at h1
    have hcases : P.natDegree = 2 ∨ P.natDegree = 4 := by
      rcases hdeg_even with ⟨m, hm⟩
      omega
    rcases hcases with hdeg2 | hdeg4
    · right
      have hP : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 := by
        have := P.as_sum_range_C_mul_X_pow
        rw [hdeg2] at this
        simpa [Finset.sum_range_succ] using this
      have hc1 : P.coeff 1 = 0 := coeff_odd_zero P heven ⟨0, rfl⟩
      have hc2 : P.coeff 2 = 1 := by rw [← hdeg2]; exact hmon.coeff_natDegree
      rw [hc1, hc2] at hP
      simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hP
      have h1 := h 1 one_ne_zero
      rw [hP] at h1
      simp at h1
      have hc0 : P.coeff 0 = 0 := by linarith
      rw [hc0] at hP
      simpa using hP
    · left
      have hP : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 +
          C (P.coeff 3) * X ^ 3 + C (P.coeff 4) * X ^ 4 := by
        have := P.as_sum_range_C_mul_X_pow
        rw [hdeg4] at this
        simpa [Finset.sum_range_succ] using this
      have hc1 : P.coeff 1 = 0 := coeff_odd_zero P heven ⟨0, rfl⟩
      have hc3 : P.coeff 3 = 0 := coeff_odd_zero P heven ⟨1, rfl⟩
      have hc4 : P.coeff 4 = 1 := by rw [← hdeg4]; exact hmon.coeff_natDegree
      rw [hc1, hc3, hc4] at hP
      simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hP
      have h1 := h 1 one_ne_zero
      rw [hP] at h1
      simp at h1
      have hc0 : P.coeff 0 = 6 := by linarith
      rw [hc0] at hP
      refine ⟨P.coeff 2, ?_⟩
      rw [Polynomial.smul_eq_C_mul]
      conv_rhs => rw [hP]
      simp only [map_ofNat]
      ring
  · rintro (⟨a, rfl⟩ | rfl)
    · refine ⟨?_, ?_⟩
      · rw [Polynomial.smul_eq_C_mul]
        monicity!
      · intro x hx
        simp only [eval_add, eval_pow, eval_X, eval_smul, smul_eq_mul, eval_ofNat]
        field_simp [hx]
        ring
    · refine ⟨by monicity!, ?_⟩
      intro x hx
      simp only [eval_pow, eval_X]
      field_simp [hx]
      ring
