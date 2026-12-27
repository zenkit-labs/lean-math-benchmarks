import Mathlib

/-
Let $S = \{ 0, 1, 2^{2024}, 3^{2024}, \ldots \}$ be the set of all perfect 2024-th powers. Find all polynomials $P$ with integer coefficients such that $P(x) = s$ has an integer solution $x$ for every $s \in S$.

-/
open Polynomial

private lemma mem_rhs_iff (P : ℤ[X]) :
    P ∈ {(X - C a) ^ d | (a : ℤ) (d : ℕ) (_ : d ∣ 2024)}
      ∪ {(- X - C a) ^ d | (a : ℤ) (d : ℕ) (_ : d ∣ 2024)} ↔
    ∃ (a : ℤ) (d : ℕ), d ∣ 2024 ∧
      (P = (X - C a) ^ d ∨ P = (-X - C a) ^ d) := by
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨a, d, hd, rfl⟩ | ⟨a, d, hd, rfl⟩)
    · exact ⟨a, d, hd, Or.inl rfl⟩
    · exact ⟨a, d, hd, Or.inr rfl⟩
  · rintro ⟨a, d, hd, rfl | rfl⟩
    · exact Or.inl ⟨a, d, hd, rfl⟩
    · exact Or.inr ⟨a, d, hd, rfl⟩

private lemma coeff_comp_C_mul_X_pow (Q : ℤ[X]) (e : ℤ) (k : ℕ) (hk : 0 < k) (j : ℕ) :
    (Q.comp (C e * X ^ k)).coeff (j * k) = Q.coeff j * e ^ j := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp, Polynomial.finset_sum_coeff]
  have hterm : ∀ i : ℕ, ((C (Q.coeff i) * X ^ i).comp (C e * X ^ k)).coeff (j * k) =
      if j * k = i * k then Q.coeff i * e ^ i else 0 := by
    intro i
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← C_mul, Nat.mul_comm k i,
        Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  have heq : ∀ i : ℕ, (j * k = i * k) ↔ i = j := fun i => by
    constructor
    · intro h; exact (Nat.mul_right_cancel hk h).symm
    · rintro rfl; rfl
  simp_rw [heq]
  by_cases hj : j ∈ Finset.range (Q.natDegree + 1)
  · simp [hj]
  · simp only [Finset.sum_ite_eq', hj, ↓reduceIte]
    have hlt : Q.natDegree < j := by
      simp only [Finset.mem_range, not_lt] at hj
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

theorem PBBasic022 :
    {P : ℤ[X] | ∀ n ≥ 0, ∃ x, P.eval x = n ^ 2024} =
      {(X - C a) ^ d | (a : ℤ) (d : ℕ) (_ : d ∣ 2024)}
        ∪ {(- X - C a) ^ d | (a : ℤ) (d : ℕ) (_ : d ∣ 2024)} := by
  ext P
  simp only [Set.mem_setOf_eq, mem_rhs_iff]
  constructor
  · intro hP
    obtain ⟨a, ha⟩ := hP 0 (le_refl 0)
    simp only [zero_pow (by norm_num : 2024 ≠ 0)] at ha
    let Q : ℤ[X] := P.comp (X + C a)
    have hPQ : P = Q.comp (X - C a) := by
      simp only [Q, Polynomial.comp_assoc]
      have hX : (X + C a).comp (X - C a) = X := by simp
      rw [hX, Polynomial.comp_X]
    have hQ0 : Q.eval 0 = 0 := by
      simp [Q, Polynomial.eval_comp, ha]
    have hXdvd : X ∣ Q := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hQ0
    obtain ⟨R, hQR⟩ := hXdvd
    have hprime_sol : ∀ p : {p : ℕ // Nat.Prime p},
        ∃ ek : Bool × Fin 2025,
          Q.eval ((if ek.1 then (1 : ℤ) else -1) * (p.1 : ℤ) ^ ek.2.1) = (p.1 : ℤ) ^ 2024 := by
      intro ⟨p, hp⟩
      obtain ⟨x, hx⟩ := hP (p : ℤ) (Nat.cast_nonneg p)
      let y : ℤ := x - a
      have hQy : Q.eval y = (p : ℤ) ^ 2024 := by
        simp [Q, Polynomial.eval_comp, y, hx]
      have hydvd : y ∣ (p : ℤ) ^ 2024 := by
        rw [← hQy, hQR]
        simp [Polynomial.eval_mul, Polynomial.eval_X]
      have hnat_dvd : y.natAbs ∣ p ^ 2024 := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hydvd
        simpa [Int.natAbs_pow] using h1
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hnat_dvd
      have hkf : k < 2025 := by omega
      rcases Int.natAbs_eq y with hy | hy
      · refine ⟨⟨true, ⟨k, hkf⟩⟩, ?_⟩
        simp only [↓reduceIte, one_mul]
        have : ((p : ℤ) ^ k) = y := by
          rw [hy, hk_eq]; push_cast; rfl
        rw [this, hQy]
      · refine ⟨⟨false, ⟨k, hkf⟩⟩, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        have : -((p : ℤ) ^ k) = y := by
          rw [hy, hk_eq]; push_cast; rfl
        rw [this, hQy]
    let f : {p : ℕ // Nat.Prime p} → Bool × Fin 2025 := fun p => (hprime_sol p).choose
    have hf : ∀ p : {p : ℕ // Nat.Prime p},
        Q.eval ((if (f p).1 then (1 : ℤ) else -1) * (p.1 : ℤ) ^ (f p).2.1) = (p.1 : ℤ) ^ 2024 :=
      fun p => (hprime_sol p).choose_spec
    have hinf_primes : Set.Infinite {p : ℕ | Nat.Prime p} :=
      Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
        obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
        have := hB hp
        omega
    haveI : Infinite {p : ℕ // Nat.Prime p} := hinf_primes.to_subtype
    obtain ⟨⟨ε, k⟩, hinf_fiber⟩ := Finite.exists_infinite_fiber f
    let e : ℤ := if ε then 1 else -1
    have he2 : e * e = 1 := by cases ε <;> decide
    have he_ne : e ≠ 0 := by cases ε <;> decide
    let F : ℤ[X] := Q.comp (C e * X ^ k.1) - X ^ 2024
    have hinf_roots : Set.Infinite {z : ℤ | F.IsRoot z} := by
      have hinj : Function.Injective (fun p : {p : ℕ // Nat.Prime p} => (p.1 : ℤ)) :=
        Nat.cast_injective.comp Subtype.val_injective
      have hinf_img : Set.Infinite ((fun p : {p : ℕ // Nat.Prime p} => (p.1 : ℤ)) '' (f ⁻¹' {(ε, k)})) :=
        (Set.infinite_coe_iff.mp hinf_fiber).image (hinj.injOn)
      refine hinf_img.mono ?_
      rintro z ⟨p, hp, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot, F, Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      have hfp := hf p
      rw [hp] at hfp
      exact hfp
    have hF0 : F = 0 := Polynomial.eq_zero_of_infinite_isRoot F hinf_roots
    have hcomp : Q.comp (C e * X ^ k.1) = X ^ 2024 := sub_eq_zero.mp hF0
    have hk_pos : 0 < k.1 := by
      by_contra hk0
      have hk0' : k.1 = 0 := by omega
      rw [hk0', pow_zero, mul_one, Polynomial.comp_C] at hcomp
      have hdeg := congrArg Polynomial.natDegree hcomp
      simp at hdeg
    have hQne : Q ≠ 0 := by
      intro hQ
      rw [hQ, Polynomial.zero_comp] at hcomp
      have hdeg := congrArg Polynomial.natDegree hcomp
      simp at hdeg
    let d : ℕ := Q.natDegree
    have hcoeff_eq : ∀ j : ℕ, Q.coeff j * e ^ j = if j * k.1 = 2024 then 1 else 0 := by
      intro j
      rw [← coeff_comp_C_mul_X_pow Q e k.1 hk_pos j, hcomp, Polynomial.coeff_X_pow]
    have hQcd_ne : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hdk : d * k.1 = 2024 := by
      have hd_eq := hcoeff_eq d
      by_contra hne
      rw [if_neg hne] at hd_eq
      have : e ^ d ≠ 0 := pow_ne_zero d he_ne
      exact mul_ne_zero hQcd_ne this hd_eq
    have hd_dvd : d ∣ 2024 := ⟨k.1, hdk.symm⟩
    have hQcd : Q.coeff d = e ^ d := by
      have hd_eq := hcoeff_eq d
      rw [if_pos hdk] at hd_eq
      have hed2 : e ^ d * e ^ d = 1 := by
        rw [← mul_pow, he2, one_pow]
      calc Q.coeff d = Q.coeff d * (e ^ d * e ^ d) := by rw [hed2, mul_one]
        _ = (Q.coeff d * e ^ d) * e ^ d := by ring
        _ = e ^ d := by rw [hd_eq, one_mul]
    have hQ_eq : Q = (C e * X) ^ d := by
      ext j
      rw [mul_pow, ← C_pow, Polynomial.coeff_C_mul_X_pow]
      by_cases hjd : j = d
      · subst hjd; simp [hQcd]
      · simp only [hjd, ↓reduceIte]
        have hjk_ne : j * k.1 ≠ 2024 := by
          intro hjk
          have := Nat.mul_right_cancel hk_pos (hjk.trans hdk.symm)
          exact hjd this
        have hj_eq := hcoeff_eq j
        rw [if_neg hjk_ne] at hj_eq
        exact (mul_eq_zero.mp hj_eq).resolve_right (pow_ne_zero j he_ne)
    rw [hQ_eq] at hPQ
    rw [Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp] at hPQ
    cases ε
    · refine ⟨-a, d, hd_dvd, Or.inr ?_⟩
      rw [hPQ]
      apply congrArg (· ^ d)
      have he_eq : e = -1 := rfl
      rw [he_eq, map_neg, map_one, map_neg]
      ring
    · refine ⟨a, d, hd_dvd, Or.inl ?_⟩
      rw [hPQ]
      apply congrArg (· ^ d)
      have he_eq : e = 1 := rfl
      rw [he_eq, map_one, one_mul]
  · rintro ⟨a, d, hd, rfl | rfl⟩ n hn
    · refine ⟨a + n ^ (2024 / d), ?_⟩
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      have hdvd : d * (2024 / d) = 2024 := Nat.mul_div_cancel' hd
      have hpow : (n ^ (2024 / d)) ^ d = n ^ 2024 := by
        rw [← pow_mul, Nat.mul_comm, hdvd]
      have : a + n ^ (2024 / d) - a = n ^ (2024 / d) := by ring
      rw [this, hpow]
    · refine ⟨-a - n ^ (2024 / d), ?_⟩
      simp only [eval_pow, eval_neg, eval_sub, eval_X, eval_C]
      have hdvd : d * (2024 / d) = 2024 := Nat.mul_div_cancel' hd
      have hpow : (n ^ (2024 / d)) ^ d = n ^ 2024 := by
        rw [← pow_mul, Nat.mul_comm, hdvd]
      have : -(-a - n ^ (2024 / d)) - a = n ^ (2024 / d) := by ring
      rw [this, hpow]
