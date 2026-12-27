import Mathlib

/- Show that a finite torsion-free module over a Dedekind domain is projective. -/
theorem projective_of_noZeroSMulDivisor {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [IsDedekindDomain R] [Module.Finite R M] [NoZeroSMulDivisors R M] : Module.Projective R M := by
  by_cases hF : IsField R
  · letI : Field R := hF.toField
    infer_instance
  · haveI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    refine Module.projective_of_localization_maximal fun I hI => ?_
    have hI0 : I ≠ ⊥ := by
      rintro rfl
      apply hF
      refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
      have htop : Ideal.span {a} = ⊤ := by
        by_contra hne
        have heq : (⊥ : Ideal R) = Ideal.span {a} := hI.eq_of_le hne bot_le
        have hmem : a ∈ (⊥ : Ideal R) := heq ▸ Ideal.subset_span rfl
        exact ha (Ideal.mem_bot.mp hmem)
      have h1 : (1 : R) ∈ Ideal.span {a} := by rw [htop]; trivial
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h1
      exact ⟨b, hb.symm⟩
    haveI : I.IsPrime := hI.isPrime
    haveI : IsDiscreteValuationRing (Localization.AtPrime I) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hI0
        (Localization.AtPrime I)
    haveI : Module.Finite (Localization.AtPrime I) (LocalizedModule I.primeCompl M) :=
      Module.Finite.of_isLocalizedModule I.primeCompl (LocalizedModule.mkLinearMap I.primeCompl M)
    haveI : NoZeroSMulDivisors (Localization.AtPrime I) (LocalizedModule I.primeCompl M) := by
      refine ⟨fun {r x} hrx => ?_⟩
      induction r using Localization.induction_on with
      | H rs =>
        rcases rs with ⟨a, s⟩
        induction x using LocalizedModule.induction_on with
        | h m t =>
          change Localization.mk a s • LocalizedModule.mk m t = 0 at hrx
          rw [LocalizedModule.mk_smul_mk, ← LocalizedModule.zero_mk (1 : I.primeCompl),
            LocalizedModule.mk_eq] at hrx
          rcases hrx with ⟨u, hu⟩
          simp only [Submonoid.smul_def, one_smul, smul_zero, ← mul_smul] at hu
          rcases smul_eq_zero.mp hu with hua | hm
          · left
            have hu0 : (u : R) ≠ 0 := fun h0 => u.2 (h0 ▸ I.zero_mem)
            have ha0 : a = 0 := (mul_eq_zero.mp hua).resolve_left hu0
            subst ha0
            exact Localization.mk_zero s
          · right
            subst hm
            exact LocalizedModule.zero_mk t
    haveI : Module.Free (Localization.AtPrime I) (LocalizedModule I.primeCompl M) :=
      Module.Free.of_basis
        (Module.basisOfFiniteTypeTorsionFree' (R := Localization.AtPrime I)
          (M := LocalizedModule I.primeCompl M)).2
    infer_instance
