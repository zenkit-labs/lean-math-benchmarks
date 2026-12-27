import Mathlib

/--
Show that if $R$ is a unique factorization domain such that the quotient field of $R$ is isomorphic
to $\mathbb{R}$, then R is isomorphic to $\mathbb{R}$.
-/
theorem isomorphic_real_of_fractionRing_isomorphic_real_of_UFD (R : Type) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (h : Nonempty ((FractionRing R) ≃+* ℝ)) :
    Nonempty (R ≃+* ℝ) := by
  classical
  letI : NormalizationMonoid R := UniqueFactorizationMonoid.normalizationMonoid
  obtain ⟨e⟩ := h
  have hunit : ∀ a : R, a ≠ 0 → IsUnit a := by
    intro a ha0
    by_contra hau
    obtain ⟨p, hp, -⟩ := WfDvdMonoid.exists_irreducible_factor hau ha0
    have hp0 : p ≠ 0 := hp.ne_zero
    let f : R →+* ℝ := e.toRingHom.comp (algebraMap R (FractionRing R))
    have hf_inj : Function.Injective f :=
      e.injective.comp (IsFractionRing.injective R (FractionRing R))
    have hfp0 : f p ≠ 0 := fun h0 => hp0 (hf_inj (by simpa using h0))
    have hexp : ∃ q : R, Irreducible q ∧ 0 < f q := by
      rcases lt_or_gt_of_ne hfp0 with hlt | hgt
      · refine ⟨-p, ?_, ?_⟩
        · have hassoc : Associated p (-p) := ⟨Units.mk (-1) (-1) (by ring) (by ring), by simp⟩
          exact hassoc.irreducible hp
        · rw [map_neg]; linarith
      · exact ⟨p, hp, hgt⟩
    obtain ⟨q, hq, hfq⟩ := hexp
    have hq0 : q ≠ 0 := hq.ne_zero
    let y : ℝ := Real.sqrt (f q)
    have hy2 : y ^ 2 = f q := Real.sq_sqrt (le_of_lt hfq)
    let z : FractionRing R := e.symm y
    have hz2 : z ^ 2 = algebraMap R (FractionRing R) q := by
      apply e.injective
      rw [map_pow, RingEquiv.apply_symm_apply, hy2]
      rfl
    obtain ⟨num, den, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
    have hden0 : (den : R) ≠ 0 := nonZeroDivisors.ne_zero den.2
    have hmul : z * algebraMap R (FractionRing R) den = algebraMap R (FractionRing R) num := by
      rw [← hz, mul_comm, IsLocalization.mk'_spec']
    have heq_frac : algebraMap R (FractionRing R) (num ^ 2) =
        algebraMap R (FractionRing R) (q * (den : R) ^ 2) := by
      simp only [map_pow, map_mul]
      rw [← hz2, ← mul_pow, hmul]
    have heq : num ^ 2 = q * (den : R) ^ 2 :=
      IsFractionRing.injective R (FractionRing R) heq_frac
    have hcnt := congrArg
      (fun x => Multiset.count (normalize q) (UniqueFactorizationMonoid.normalizedFactors x)) heq
    dsimp only at hcnt
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_mul hq0 (pow_ne_zero 2 hden0),
        UniqueFactorizationMonoid.normalizedFactors_irreducible hq,
        UniqueFactorizationMonoid.normalizedFactors_pow] at hcnt
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self] at hcnt
    omega
  have hbij : Function.Bijective (algebraMap R (FractionRing R)) := by
    refine ⟨IsFractionRing.injective R (FractionRing R), ?_⟩
    intro z
    obtain ⟨num, den, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
    obtain ⟨u, hu⟩ := hunit den (nonZeroDivisors.ne_zero den.2)
    refine ⟨num * (u⁻¹ : Rˣ), ?_⟩
    have hmul : z * algebraMap R (FractionRing R) den = algebraMap R (FractionRing R) num := by
      rw [← hz, mul_comm, IsLocalization.mk'_spec']
    apply mul_right_cancel₀ (b := algebraMap R (FractionRing R) den)
    · intro h0
      exact nonZeroDivisors.ne_zero den.2
        (IsFractionRing.injective R (FractionRing R) (by simpa using h0))
    · rw [← map_mul, mul_assoc, ← hu, Units.inv_mul, mul_one, ← hmul, hu]
  exact ⟨(RingEquiv.ofBijective (algebraMap R (FractionRing R)) hbij).trans e⟩
