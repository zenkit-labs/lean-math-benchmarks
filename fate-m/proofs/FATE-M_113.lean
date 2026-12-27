import Mathlib

open Polynomial

private lemma coeff_X_pow_sub_two (n : ℕ) (m : ℕ) (hmn : m < n) :
    (X ^ n - 2 : ℤ[X]).coeff m = if m = 0 then -2 else 0 := by
  have h2 : (2 : ℤ[X]) = C (2 : ℤ) := by simp
  rw [h2, coeff_sub, coeff_X_pow, coeff_C]
  rw [if_neg (by omega : ¬ (m = n))]
  by_cases h0 : m = 0
  · subst h0
    simp
  · simp [h0]

/--
Show that for every positive integer $n$, $X^n -2$ is an irreducible polynomial over the integers.
-/
theorem irreducible_X_pow_n_minus_two (n : ℕ) (npos : 1 ≤ n) : Irreducible (X ^ n - 2 : ℤ[X]) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hPprime : P.IsPrime := by
    dsimp only [P]
    rw [Ideal.span_singleton_prime (by norm_num)]
    exact Int.prime_two
  have hdeg : (X ^ n - 2 : ℤ[X]).degree = (n : WithBot ℕ) := by
    simpa using (degree_X_pow_sub_C (n := n) (by omega) (2 : ℤ))
  have hcoeff0 : (X ^ n - 2 : ℤ[X]).coeff 0 = -2 := by
    have := coeff_X_pow_sub_two n 0 (by omega)
    simpa using this
  refine irreducible_of_eisenstein_criterion (P := P) hPprime ?_ ?_ ?_ ?_ ?_
  · have hlc : (X ^ n - 2 : ℤ[X]).leadingCoeff = 1 :=
      (monic_X_pow_sub_C (a := (2 : ℤ)) (n := n) (by omega)).leadingCoeff
    rw [hlc]
    show (1 : ℤ) ∉ P
    dsimp only [P]
    rw [Ideal.mem_span_singleton]
    norm_num
  · intro m hm
    rw [hdeg] at hm
    have hmn : m < n := WithBot.coe_lt_coe.mp hm
    rw [coeff_X_pow_sub_two n m hmn]
    by_cases h0 : m = 0
    · subst h0
      simp only [↓reduceIte, P, Ideal.mem_span_singleton]
      norm_num
    · simp [h0, P]
  · rw [hdeg]
    exact_mod_cast npos
  · have hP2 : P ^ 2 = Ideal.span {(4 : ℤ)} := by
      dsimp only [P]
      rw [pow_two, Ideal.span_singleton_mul_span_singleton]
      norm_num
    rw [hcoeff0, hP2, Ideal.mem_span_singleton]
    norm_num
  · exact (monic_X_pow_sub_C (a := (2 : ℤ)) (n := n) (by omega)).isPrimitive
