import Mathlib

open scoped Cardinal

/-- Prove that the cardinality $\mathrm{Aut}(\CC)$ (i.e. the group of field automorphism of $\CC$)
is infinite. -/
theorem infinite_complex_algEquiv : Infinite (ℂ ≃ₐ[ℚ] ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ
    (show Function.Injective (algebraMap ℚ ℂ) from (algebraMap ℚ ℂ).injective)
  have hcard : #ℂ = #s :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      ((↑) : s → ℂ) hs Cardinal.mk_le_aleph0 (by rw [mk_complex]; exact Cardinal.aleph0_lt_continuum)
  haveI : Infinite s := by
    rw [Cardinal.infinite_iff, ← hcard, mk_complex]
    exact le_of_lt Cardinal.aleph0_lt_continuum
  letI : IsAlgClosure (Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ))) ℂ :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → ℂ) hs
  let x₀ : s := Classical.arbitrary s
  let buildAut : Equiv.Perm s → (ℂ ≃ₐ[ℚ] ℂ) := fun e =>
    let ePoly : MvPolynomial s ℚ ≃ₐ[ℚ] MvPolynomial s ℚ :=
      AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm)
        (by ext; simp) (by ext; simp)
    let eAdj : Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) ≃+*
        Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) :=
      hs.1.aevalEquiv.symm.toRingEquiv.trans
        (ePoly.toRingEquiv.trans hs.1.aevalEquiv.toRingEquiv)
    let φ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ eAdj
    { φ with
      commutes' := fun q => by
        change φ (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q
        rw [eq_ratCast, map_ratCast] }
  have hbuild : ∀ (e : Equiv.Perm s) (x : s), buildAut e (x : ℂ) = (e x : ℂ) := by
    intro e x
    let ePoly : MvPolynomial s ℚ ≃ₐ[ℚ] MvPolynomial s ℚ :=
      AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm)
        (by ext; simp) (by ext; simp)
    let eAdj : Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) ≃+*
        Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) :=
      hs.1.aevalEquiv.symm.toRingEquiv.trans
        (ePoly.toRingEquiv.trans hs.1.aevalEquiv.toRingEquiv)
    let elem : Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) :=
      hs.1.aevalEquiv (MvPolynomial.X x)
    have helem : algebraMap (Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ))) ℂ elem = (x : ℂ) := by
      change ((hs.1.aevalEquiv (MvPolynomial.X x) : Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ))) : ℂ) = (x : ℂ)
      simp [AlgebraicIndependent.aevalEquiv]
    change IsAlgClosure.equivOfEquiv ℂ ℂ eAdj (x : ℂ) = (e x : ℂ)
    rw [← helem, IsAlgClosure.equivOfEquiv_algebraMap]
    change ((eAdj elem : Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ))) : ℂ) = (e x : ℂ)
    have hstep : eAdj elem = hs.1.aevalEquiv (MvPolynomial.X (e x)) := by
      change hs.1.aevalEquiv (ePoly (hs.1.aevalEquiv.symm (hs.1.aevalEquiv (MvPolynomial.X x)))) = _
      rw [AlgEquiv.symm_apply_apply]
      congr 1
      simp [ePoly]
    rw [hstep]
    simp [AlgebraicIndependent.aevalEquiv]
  refine Infinite.of_injective (fun y : s => buildAut (Equiv.swap x₀ y)) ?_
  intro y₁ y₂ h
  have h' := congrArg (fun f : ℂ ≃ₐ[ℚ] ℂ => f (x₀ : ℂ)) h
  dsimp at h'
  rw [hbuild, hbuild, Equiv.swap_apply_left, Equiv.swap_apply_left] at h'
  exact Subtype.ext h'
