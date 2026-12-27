import Mathlib

open Polynomial

private lemma natDegree_quad {F : Type*} [Field F] (a b : F) :
    (X ^ 2 + C a * X + C b : F[X]).natDegree = 2 := by
  have h1 : (C a * X + C b : F[X]).natDegree < (X ^ 2 : F[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (C a * X + C b : F[X]).natDegree
        ≤ max (C a * X : F[X]).natDegree (C b : F[X]).natDegree := natDegree_add_le _ _
      _ ≤ max ((C a : F[X]).natDegree + (X : F[X]).natDegree) 0 := by
          exact max_le_max natDegree_mul_le (by simp)
      _ < 2 := by simp
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

private lemma not_irreducible_of_quad_mul_quad {F : Type*} [Field F] {P Q : F[X]}
    (hP : P.natDegree = 2) (hQ : Q.natDegree = 2)
    (hfac : (X ^ 4 + C 1 : F[X]) = P * Q) : ¬ Irreducible (X ^ 4 + C 1 : F[X]) := by
  intro hirr
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hu
    rw [← hr, natDegree_C] at hP
    omega
  · obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hu
    rw [← hr, natDegree_C] at hQ
    omega

/--Prove that the polynomial $x^4+1$ is not irreducible over any field of positive characteristic.-/
theorem not_irreducible_X_pow_four_add_one {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] : ¬ Irreducible (X ^ 4 + C 1 : F[X]) := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2F : (2 : F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
    have h2X : (2 : F[X]) = 0 := by
      rw [← map_ofNat C 2, h2F, map_zero]
    refine not_irreducible_of_quad_mul_quad (natDegree_quad (0 : F) 1) (natDegree_quad (0 : F) 1) ?_
    simp only [map_zero, zero_mul, add_zero, map_one]
    calc (X ^ 4 + 1 : F[X]) = X ^ 4 + 2 * X ^ 2 + 1 := by rw [h2X, zero_mul, add_zero]
      _ = (X ^ 2 + 1) * (X ^ 2 + 1) := by ring
  · have hp : p.Prime := Fact.out
    have hneg1 : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      simp
    have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
      intro h
      have h2nat : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2nat
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
      · exact hp.ne_one h1
      · exact hp2 h2'
    have hneg2 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
      intro h
      apply h2
      have : (-((2 : ℤ) : ZMod p)) = 0 := by simpa using h
      exact neg_eq_zero.mp this
    have hsq : IsSquare (-1 : ZMod p) ∨ IsSquare (2 : ZMod p) ∨ IsSquare (-2 : ZMod p) := by
      rcases legendreSym.eq_one_or_neg_one p hneg1 with hL1 | hL1
      · left
        have := (legendreSym.eq_one_iff p hneg1).mp hL1
        simpa using this
      · rcases legendreSym.eq_one_or_neg_one p h2 with hL2 | hL2
        · right; left
          have := (legendreSym.eq_one_iff p h2).mp hL2
          simpa using this
        · right; right
          have hLneg2 : legendreSym p (-2) = 1 := by
            have : (-2 : ℤ) = (-1) * 2 := by norm_num
            rw [this, legendreSym.mul, hL1, hL2]
            norm_num
          have := (legendreSym.eq_one_iff p hneg2).mp hLneg2
          simpa using this
    let f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
    rcases hsq with ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
    · let a : F := f r
      have ha : a * a = -1 := by
        calc a * a = f (r * r) := (map_mul f r r).symm
          _ = f (-1) := by rw [← hr]
          _ = -1 := by simp
      refine not_irreducible_of_quad_mul_quad (natDegree_quad (0 : F) a) (natDegree_quad (0 : F) (-a)) ?_
      have hC : C a * C a = -1 := by rw [← map_mul, ha, map_neg, map_one]
      simp only [map_zero, zero_mul, add_zero, map_neg, map_one]
      linear_combination hC
    · let a : F := f r
      have ha : a * a = 2 := by
        calc a * a = f (r * r) := (map_mul f r r).symm
          _ = f 2 := by rw [← hr]
          _ = 2 := map_ofNat f 2
      refine not_irreducible_of_quad_mul_quad (natDegree_quad a 1) (natDegree_quad (-a) 1) ?_
      have hC : C a * C a = 2 := by rw [← map_mul, ha, map_ofNat]
      simp only [map_neg, map_one]
      linear_combination X ^ 2 * hC
    · let a : F := f r
      have ha : a * a = -2 := by
        calc a * a = f (r * r) := (map_mul f r r).symm
          _ = f (-2) := by rw [← hr]
          _ = -2 := by rw [map_neg, map_ofNat]
      refine not_irreducible_of_quad_mul_quad (natDegree_quad a (-1)) (natDegree_quad (-a) (-1)) ?_
      have hC : C a * C a = -2 := by rw [← map_mul, ha, map_neg, map_ofNat]
      simp only [map_neg, map_one]
      linear_combination X ^ 2 * hC
