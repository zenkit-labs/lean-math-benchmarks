import Mathlib

open MvPolynomial

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    by_contra hx0
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
    have hxmem : x ∈ Ideal.span {(p : ℤ)} := Ideal.mem_sInf.mp hx ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hxmem
    have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp hxmem
    have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd
    omega
  · haveI : P.IsMaximal := hP.isMaximal hbot
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- Let $m$ be a maximal ideal of $\mathbb{Z}[x_1, \dots, x_n]$ and $F = \mathbb{Z}[x_1, \dots, x_n]
/m$. Show that $F$ cannot have characteristic $0$. -/
theorem not_charZero_mvPolynomial_quot {n : ℕ} (m : Ideal (MvPolynomial (Fin n) ℤ))
    [hm : m.IsMaximal] : ¬ CharZero (MvPolynomial (Fin n) ℤ ⧸ m) := by
  intro hchar
  haveI : IsJacobsonRing ℤ := isJacobsonRing_int
  letI : Field (MvPolynomial (Fin n) ℤ ⧸ m) := Ideal.Quotient.field m
  have hint : RingHom.IsIntegral ((Ideal.Quotient.mk m).comp (MvPolynomial.C : ℤ →+* _)) :=
    MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing m
  have hmap : ((Ideal.Quotient.mk m).comp (MvPolynomial.C : ℤ →+* _)) =
      algebraMap ℤ (MvPolynomial (Fin n) ℤ ⧸ m) := Subsingleton.elim _ _
  rw [hmap] at hint
  haveI : Algebra.IsIntegral ℤ (MvPolynomial (Fin n) ℤ ⧸ m) := Algebra.isIntegral_def.mpr hint
  have hinj : Function.Injective (algebraMap ℤ (MvPolynomial (Fin n) ℤ ⧸ m)) := by
    intro a b hab
    have : (a : MvPolynomial (Fin n) ℤ ⧸ m) = (b : MvPolynomial (Fin n) ℤ ⧸ m) := hab
    exact Int.cast_injective this
  have hfield : IsField ℤ :=
    (Algebra.IsIntegral.isField_iff_isField (R := ℤ) (S := MvPolynomial (Fin n) ℤ ⧸ m) hinj).mpr
      (Field.toIsField _)
  obtain ⟨y, hy⟩ := hfield.mul_inv_cancel (show (2 : ℤ) ≠ 0 by decide)
  have h1 : (2 : ℤ) ∣ 1 := ⟨y, hy.symm⟩
  omega
