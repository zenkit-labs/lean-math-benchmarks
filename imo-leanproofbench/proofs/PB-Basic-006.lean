import Mathlib

/-
Consider any infinite sequence of integers $c_0, c_1, c_2, \ldots $ such that $c_0 \neq 0$. Prove that for some integer $k \geq 0$, the polynomial $P(x) = \sum_{i = 0}^k c_i x^i$ has fewer than $k$ distinct real roots.
-/
open Polynomial

section PBBasic006Helpers

open Classical

private lemma card_roots_le_natDegree {q : ℝ[X]} (hq : q ≠ 0) {S : Finset ℝ}
    (hroot : ∀ x ∈ S, q.eval x = 0) : S.card ≤ q.natDegree := by
  have hsub : S ⊆ q.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr (hroot x hx))
  calc S.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q

private lemma poly_eq_zero_of_more_roots {q : ℝ[X]} {S : Finset ℝ}
    (hroot : ∀ x ∈ S, q.eval x = 0)
    (hcoeff : ∀ d ≥ S.card, q.coeff d = 0) : q = 0 := by
  by_contra hq
  have hle : S.card ≤ q.natDegree := card_roots_le_natDegree hq hroot
  have hlead : q.coeff q.natDegree = 0 := hcoeff q.natDegree hle
  exact Polynomial.leadingCoeff_ne_zero.mpr hq hlead

private lemma my_coeff_X_sub_C_mul (a : ℝ) (q : ℝ[X]) (n : ℕ) :
    ((X - C a) * q).coeff n = (if n = 0 then 0 else q.coeff (n - 1)) - a * q.coeff n := by
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases n with
  | zero => simp
  | succ m => simp

private lemma prod_X_sub_C_coeffs (T : Finset ℝ) :
    let Q := ∏ y ∈ T, (X - C y)
    (∀ d > T.card, Q.coeff d = 0) ∧
    Q.coeff T.card = 1 ∧
    (1 ≤ T.card → Q.coeff (T.card - 1) = - ∑ y ∈ T, y) ∧
    (2 ≤ T.card → 2 * Q.coeff (T.card - 2) = (∑ y ∈ T, y) ^ 2 - ∑ y ∈ T, y ^ 2) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d hd
      simp only [Finset.card_empty] at hd
      simp [Polynomial.coeff_one, Nat.ne_of_gt hd]
    · simp
    · intro h; simp at h
    · intro h; simp at h
  | @insert a s ha ih =>
    rcases ih with ⟨hhi, htop, h1, h2⟩
    set Qs : ℝ[X] := ∏ y ∈ s, (X - C y)
    have hQ : ∏ y ∈ insert a s, (X - C y) = (X - C a) * Qs := Finset.prod_insert ha
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d hd
      rw [hQ, my_coeff_X_sub_C_mul]
      rw [hcard] at hd
      have hd0 : d ≠ 0 := by omega
      simp only [hd0, ↓reduceIte]
      rw [hhi (d - 1) (by omega), hhi d (by omega)]
      ring
    · rw [hQ, hcard, my_coeff_X_sub_C_mul]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [htop, hhi (s.card + 1) (by omega)]
      ring
    · intro _
      rw [hQ, hcard, Nat.add_sub_cancel, my_coeff_X_sub_C_mul, Finset.sum_insert ha]
      by_cases hs : s.card = 0
      · rw [hs]
        simp only [↓reduceIte]
        rw [← hs, htop]
        have hemp : s = ∅ := Finset.card_eq_zero.mp hs
        simp [hemp]
      · have hs1 : 1 ≤ s.card := by omega
        simp only [hs, ↓reduceIte]
        rw [h1 hs1, htop]
        ring
    · intro hge
      rw [hcard] at hge
      rw [hQ, hcard]
      have hs1 : 1 ≤ s.card := by omega
      have hsub2 : s.card + 1 - 2 = s.card - 1 := by omega
      rw [hsub2, my_coeff_X_sub_C_mul, Finset.sum_insert ha, Finset.sum_insert ha]
      by_cases hs2 : s.card = 1
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs2
        simp [Qs]
        ring
      · have hs_ge2 : 2 ≤ s.card := by omega
        have hne0 : s.card - 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        have hsub' : s.card - 1 - 1 = s.card - 2 := by omega
        rw [hsub']
        have hc1 := h1 hs1
        have hc2 := h2 hs_ge2
        rw [mul_sub, hc2, hc1]
        ring

private lemma am_gm_prod_le_pow (T : Finset ℝ) (hT : 0 < T.card)
    (f : ℝ → ℝ) (hf : ∀ y ∈ T, 0 ≤ f y) :
    ∏ y ∈ T, f y ≤ ((∑ y ∈ T, f y) / (T.card : ℝ)) ^ T.card := by
  set S : ℝ := ∑ y ∈ T, f y
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hf
  have hk_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT
  by_cases hS0 : S = 0
  · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hT
    have hall : ∀ y ∈ T, f y = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0
    have hprod : ∏ y ∈ T, f y = 0 := Finset.prod_eq_zero hy₀ (hall y₀ hy₀)
    rw [hprod, hS0, zero_div, zero_pow (Nat.ne_of_gt hT)]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    set A : ℝ := S / (T.card : ℝ)
    have hA_pos : 0 < A := div_pos hS_pos hk_pos
    have hstep : ∏ y ∈ T, (f y / A) ≤ ∏ y ∈ T, Real.exp (f y / A - 1) := by
      refine Finset.prod_le_prod (fun y hy => div_nonneg (hf y hy) hA_pos.le) (fun y _ => ?_)
      have h := Real.add_one_le_exp (f y / A - 1)
      linarith
    have hexp : ∏ y ∈ T, Real.exp (f y / A - 1) = 1 := by
      rw [← Real.exp_sum]
      have hsum : ∑ y ∈ T, (f y / A - 1) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
        change S / (S / (T.card : ℝ)) - (T.card : ℝ) = 0
        have hSne : S ≠ 0 := hS0
        have hkne : (T.card : ℝ) ≠ 0 := hk_pos.ne'
        field_simp
        ring
      rw [hsum, Real.exp_zero]
    rw [Finset.prod_div_distrib, Finset.prod_const] at hstep
    rw [hexp] at hstep
    exact (div_le_one (pow_pos hA_pos T.card)).mp hstep

private lemma coeff_ne_zero_of_all_roots (c : ℕ → ℤ) (hc : c 0 ≠ 0)
    (h : ∀ k, k ≤ ((∑ i ∈ Finset.Icc 0 k, monomial i (c i)).rootSet ℝ).ncard)
    (k : ℕ) : c k ≠ 0 := by
  cases k with
  | zero => exact hc
  | succ m =>
    intro hcm
    let p : ℤ[X] := ∑ i ∈ Finset.Icc 0 (m + 1), monomial i (c i)
    let pR : ℝ[X] := ∑ i ∈ Finset.Icc 0 (m + 1), C (c i : ℝ) * X ^ i
    have hpR_eval : ∀ x : ℝ, pR.eval x = aeval x p := by
      intro x
      simp only [p, pR, map_sum, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, aeval_monomial,
        eq_intCast]
    have hpR_coeff : ∀ d : ℕ, pR.coeff d = if d ≤ m + 1 then (c d : ℝ) else 0 := by
      intro d
      simp only [pR, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_Icc, zero_le, true_and]
    have hpR_ne : pR ≠ 0 := by
      intro h0
      have h00 : pR.coeff 0 = (0 : ℝ[X]).coeff 0 := congrArg (fun q : ℝ[X] => q.coeff 0) h0
      rw [hpR_coeff 0] at h00
      simp only [zero_le, ↓reduceIte, Polynomial.coeff_zero] at h00
      exact hc (Int.cast_eq_zero.mp h00)
    have hfin : (p.rootSet ℝ).Finite := Polynomial.rootSet_finite p ℝ
    let S : Finset ℝ := hfin.toFinset
    have hScard : S.card = (p.rootSet ℝ).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
    have hroot : ∀ x ∈ S, pR.eval x = 0 := by
      intro x hx
      rw [hpR_eval]
      exact Polynomial.aeval_eq_zero_of_mem_rootSet (hfin.mem_toFinset.mp hx)
    have hle : S.card ≤ pR.natDegree := card_roots_le_natDegree hpR_ne hroot
    have hdeg_lt : pR.natDegree < m + 1 := by
      by_contra hge
      push_neg at hge
      have hlead : pR.coeff pR.natDegree = 0 := by
        rw [hpR_coeff pR.natDegree]
        split_ifs with hle'
        · have heq : pR.natDegree = m + 1 := by omega
          rw [heq, hcm]; simp
        · rfl
      exact Polynomial.leadingCoeff_ne_zero.mpr hpR_ne hlead
    have hk : m + 1 ≤ (p.rootSet ℝ).ncard := h (m + 1)
    omega

end PBBasic006Helpers

theorem PBBasic006 (c : ℕ → ℤ) (hc : c 0 ≠ 0) :
    ∃ k, ((∑ i ∈ Finset.Icc 0 k, monomial i (c i)).rootSet ℝ).ncard < k := by
  classical
  by_contra h
  push_neg at h
  have hck : ∀ k, c k ≠ 0 := coeff_ne_zero_of_all_roots c hc h
  let M : ℤ := (c 1) ^ 2 - 2 * c 0 * c 2
  let k : ℕ := max 2 (M.toNat + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hMk : (M : ℝ) < (k : ℝ) := by
    have h1 : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
    have h2 : M.toNat + 1 ≤ k := le_max_right _ _
    have h3 : M < (k : ℤ) := by omega
    exact_mod_cast h3
  let p : ℤ[X] := ∑ i ∈ Finset.Icc 0 k, monomial i (c i)
  let pR : ℝ[X] := ∑ i ∈ Finset.Icc 0 k, C (c i : ℝ) * X ^ i
  have hpR_eval : ∀ x : ℝ, pR.eval x = aeval x p := by
    intro x
    simp only [p, pR, map_sum, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, aeval_monomial, eq_intCast]
  have hpR_coeff : ∀ d : ℕ, pR.coeff d = if d ≤ k then (c d : ℝ) else 0 := by
    intro d
    simp only [pR, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_Icc, zero_le, true_and]
  have hpR_ne : pR ≠ 0 := by
    intro h0
    have h00 : pR.coeff 0 = (0 : ℝ[X]).coeff 0 := congrArg (fun q : ℝ[X] => q.coeff 0) h0
    rw [hpR_coeff 0] at h00
    simp only [zero_le, ↓reduceIte, Polynomial.coeff_zero] at h00
    exact hc (Int.cast_eq_zero.mp h00)
  have hfin : (p.rootSet ℝ).Finite := Polynomial.rootSet_finite p ℝ
  let S : Finset ℝ := hfin.toFinset
  have hScard_ge : k ≤ S.card := by
    rw [(Set.ncard_eq_toFinset_card _ hfin).symm]
    exact h k
  have hS_root : ∀ x ∈ S, pR.eval x = 0 := by
    intro x hx
    rw [hpR_eval]
    exact Polynomial.aeval_eq_zero_of_mem_rootSet (hfin.mem_toFinset.mp hx)
  have hpR_deg_le : pR.natDegree ≤ k := by
    by_contra hgt
    push_neg at hgt
    have hlead : pR.coeff pR.natDegree = 0 := by
      rw [hpR_coeff]
      simp [Nat.not_le.mpr hgt]
    exact Polynomial.leadingCoeff_ne_zero.mpr hpR_ne hlead
  have hScard : S.card = k := le_antisymm ((card_roots_le_natDegree hpR_ne hS_root).trans hpR_deg_le) hScard_ge
  have hS_ne_zero : ∀ x ∈ S, x ≠ 0 := by
    intro x hx hx0
    have hev := hS_root x hx
    rw [hx0] at hev
    have hval0 : pR.eval 0 = (c 0 : ℝ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hpR_coeff 0]
      simp
    rw [hval0] at hev
    exact hc (Int.cast_eq_zero.mp hev)
  let T : Finset ℝ := S.image Inv.inv
  have hTcard : T.card = k := by
    rw [Finset.card_image_of_injOn]
    · exact hScard
    · intro x _ y _ hxy
      exact inv_injective hxy
  -- Reciprocal polynomial R_k
  let Rk : ℝ[X] := ∑ i ∈ Finset.Icc 0 k, C (c i : ℝ) * X ^ (k - i)
  have hRk_eval_root : ∀ y ∈ T, Rk.eval y = 0 := by
    intro y hy
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
    have hx0 : x ≠ 0 := hS_ne_zero x hxS
    have hsum_eq : Rk.eval x⁻¹ = (x⁻¹) ^ k * pR.eval x := by
      simp only [Rk, pR, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Icc] at hi
      have hpow : (x⁻¹) ^ (k - i) = (x⁻¹) ^ k * x ^ i := by
        rw [inv_pow, inv_pow, ← div_eq_inv_mul]
        have h1 : x ^ k = x ^ (k - i) * x ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi.2]
        have hxki : x ^ (k - i) ≠ 0 := pow_ne_zero _ hx0
        have hxk : x ^ k ≠ 0 := pow_ne_zero _ hx0
        rw [h1]
        field_simp
      rw [hpow]
      ring
    rw [hsum_eq, hS_root x hxS, mul_zero]
  have hRk_coeff : ∀ d : ℕ, Rk.coeff d = if d ≤ k then (c (k - d) : ℝ) else 0 := by
    intro d
    simp only [Rk, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hd
    · rw [Finset.sum_eq_single (k - d)]
      · have hsub : k - (k - d) = d := Nat.sub_sub_self hd
        simp [hsub]
      · intro i hi hne
        simp only [Finset.mem_Icc] at hi
        have hne' : d ≠ k - i := by omega
        simp [hne']
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_Icc, zero_le, true_and]
        omega
    · refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_Icc] at hi
      have hne' : d ≠ k - i := by omega
      simp [hne']
  -- Compare Rk with C (c 0) * ∏ y ∈ T, (X - C y)
  let Q : ℝ[X] := ∏ y ∈ T, (X - C y)
  let D : ℝ[X] := C (c 0 : ℝ) * Q
  have hQ_props := prod_X_sub_C_coeffs T
  rcases hQ_props with ⟨hQ_hi, hQ_top, hQ_1, hQ_2⟩
  rw [hTcard] at hQ_hi hQ_top hQ_1 hQ_2
  change ∀ d > k, Q.coeff d = 0 at hQ_hi
  change Q.coeff k = 1 at hQ_top
  change 1 ≤ k → Q.coeff (k - 1) = - ∑ y ∈ T, y at hQ_1
  change 2 ≤ k → 2 * Q.coeff (k - 2) = (∑ y ∈ T, y) ^ 2 - ∑ y ∈ T, y ^ 2 at hQ_2
  have hRk_eq_D : Rk = D := by
    apply sub_eq_zero.mp
    refine poly_eq_zero_of_more_roots (S := T) ?_ ?_
    · intro y hy
      rw [Polynomial.eval_sub, hRk_eval_root y hy, zero_sub, neg_eq_zero]
      simp only [D, Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      rw [Finset.prod_eq_zero hy]
      · simp
      · simp
    · intro d hd
      rw [hTcard] at hd
      rw [Polynomial.coeff_sub, hRk_coeff d]
      simp only [D, Polynomial.coeff_C_mul]
      by_cases hdk : d = k
      · subst hdk
        simp [hQ_top]
      · have hgt : k < d := by omega
        simp only [Nat.not_le.mpr hgt, ↓reduceIte]
        rw [hQ_hi d hgt]
        ring
  -- Extract Vieta identities
  have hc0_ne : (c 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hc1_eq : (c 1 : ℝ) = (c 0 : ℝ) * (- ∑ y ∈ T, y) := by
    have h : Rk.coeff (k - 1) = D.coeff (k - 1) := congrArg (fun q : ℝ[X] => q.coeff (k - 1)) hRk_eq_D
    rw [hRk_coeff (k - 1)] at h
    have hle : k - 1 ≤ k := Nat.sub_le k 1
    have hsub : k - (k - 1) = 1 := by omega
    simp only [hle, ↓reduceIte, hsub, D, Polynomial.coeff_C_mul] at h
    rw [hQ_1 (by omega)] at h
    exact h
  have hc2_eq : (c 2 : ℝ) = (c 0 : ℝ) * Q.coeff (k - 2) := by
    have h : Rk.coeff (k - 2) = D.coeff (k - 2) := congrArg (fun q : ℝ[X] => q.coeff (k - 2)) hRk_eq_D
    rw [hRk_coeff (k - 2)] at h
    have hle : k - 2 ≤ k := Nat.sub_le k 2
    have hsub : k - (k - 2) = 2 := by omega
    simp only [hle, ↓reduceIte, hsub, D, Polynomial.coeff_C_mul] at h
    exact h
  have hck_eq : (c k : ℝ) = (c 0 : ℝ) * ∏ y ∈ T, (-y) := by
    have h : Rk.eval 0 = D.eval 0 := congrArg (fun q : ℝ[X] => q.eval 0) hRk_eq_D
    have hlhs : Rk.eval 0 = (c k : ℝ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hRk_coeff 0]
      simp
    rw [hlhs] at h
    simp only [D, Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at h
    exact h
  -- Sum and product of f y = (c 0)^2 * y^2
  let f : ℝ → ℝ := fun y => (c 0 : ℝ) ^ 2 * y ^ 2
  have hf_nonneg : ∀ y ∈ T, 0 ≤ f y := fun y _ => by positivity
  have hsum_f : ∑ y ∈ T, f y = (M : ℝ) := by
    have hsum_pull : ∑ y ∈ T, f y = (c 0 : ℝ) ^ 2 * ∑ y ∈ T, y ^ 2 := by
      simp only [f, ← Finset.mul_sum]
    have hQ2 := hQ_2 hk2
    have hM_cast : (M : ℝ) = (c 1 : ℝ) ^ 2 - 2 * (c 0 : ℝ) * (c 2 : ℝ) := by
      simp [M]
    rw [hsum_pull, hM_cast, hc1_eq, hc2_eq]
    nlinarith
  have hprod_f : 1 ≤ ∏ y ∈ T, f y := by
    have hprod_sq : (c k : ℝ) ^ 2 = (c 0 : ℝ) ^ 2 * ∏ y ∈ T, y ^ 2 := by
      have h1 : (c k : ℝ) ^ 2 = ((c 0 : ℝ) * ∏ y ∈ T, (-y)) ^ 2 :=
        congrArg (fun t : ℝ => t ^ 2) hck_eq
      rw [mul_pow, ← Finset.prod_pow] at h1
      simpa only [neg_sq] using h1
    have hprod_expand : ∏ y ∈ T, f y = ((c 0 : ℝ) ^ 2) ^ (k - 1) * (c k : ℝ) ^ 2 := by
      have h1 : ∏ y ∈ T, f y = ((c 0 : ℝ) ^ 2) ^ k * ∏ y ∈ T, y ^ 2 := by
        simp only [f, Finset.prod_mul_distrib, Finset.prod_const, hTcard]
      rw [h1, hprod_sq]
      have hkpow : ((c 0 : ℝ) ^ 2) ^ k = ((c 0 : ℝ) ^ 2) ^ (k - 1) * (c 0 : ℝ) ^ 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hkpow]
      ring
    have hc0_sq : (1 : ℝ) ≤ (c 0 : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ (c 0) ^ 2 := by
        have := Int.one_le_abs hc
        nlinarith [sq_abs (c 0)]
      exact_mod_cast h1
    have hck_sq : (1 : ℝ) ≤ (c k : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ (c k) ^ 2 := by
        have := Int.one_le_abs (hck k)
        nlinarith [sq_abs (c k)]
      exact_mod_cast h1
    rw [hprod_expand]
    have hpow_ge : (1 : ℝ) ≤ ((c 0 : ℝ) ^ 2) ^ (k - 1) := one_le_pow₀ hc0_sq
    nlinarith
  have hamgm := am_gm_prod_le_pow T (by omega) f hf_nonneg
  rw [hsum_f, hTcard] at hamgm
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by
    rw [← hsum_f]
    exact Finset.sum_nonneg hf_nonneg
  have hfrac_nonneg : (0 : ℝ) ≤ (M : ℝ) / (k : ℝ) :=
    div_nonneg hM_nonneg (Nat.cast_nonneg k)
  have hfrac_lt : (M : ℝ) / (k : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr hMk
  have hpow_lt : ((M : ℝ) / (k : ℝ)) ^ k < 1 :=
    pow_lt_one₀ hfrac_nonneg hfrac_lt (by omega)
  linarith
