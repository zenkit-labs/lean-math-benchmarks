import Mathlib


/-- Let $M$ be a finitely-generated module over a Dedekind domain. Prove that $M$ is flat if and
only if $M$ is torsion-free. -/
theorem flat_iff_noZeroSMulDivisor {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [IsDedekindDomain R] [Module.Finite R M] :
    Module.Flat R M ↔ NoZeroSMulDivisors R M := by
  constructor
  · intro hflat
    refine ⟨fun {r m} hrm => ?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have hinj : Function.Injective (LinearMap.lsmul R R r) := fun x y hxy =>
        mul_left_cancel₀ hr hxy
      have hinj' := Module.Flat.rTensor_preserves_injective_linearMap (M := M)
        (LinearMap.lsmul R R r) hinj
      have h0 : (LinearMap.lsmul R R r).rTensor M (1 ⊗ₜ[R] m) =
          (LinearMap.lsmul R R r).rTensor M 0 := by
        simp only [LinearMap.rTensor_tmul, LinearMap.lsmul_apply, smul_eq_mul, mul_one, map_zero]
        rw [← mul_one r, ← smul_eq_mul, TensorProduct.smul_tmul, hrm, TensorProduct.tmul_zero]
      have h1 : (1 : R) ⊗ₜ[R] m = 0 := hinj' h0
      have h2 := congr_arg (TensorProduct.lid R M) h1
      simpa using h2
  · intro htf
    apply Module.flat_of_localized_maximal
    intro P hP
    rw [← Module.flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl
      (LocalizedModule P.primeCompl M)]
    haveI : Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
      Module.Finite.of_isLocalizedModule P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M)
    haveI : NoZeroSMulDivisors (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
      refine ⟨fun {a x} hax => ?_⟩
      induction a using Localization.induction_on with | H rs =>
      rcases rs with ⟨r, s⟩
      induction x using LocalizedModule.induction_on with | h m t =>
      have hsmul : Localization.mk r s • LocalizedModule.mk m t =
          LocalizedModule.mk (r • m) (s * t) := LocalizedModule.mk_smul_mk r m s t
      rw [hsmul] at hax
      change LocalizedModule.mk (r • m) (s * t) = LocalizedModule.mk (0 : M) (1 : P.primeCompl) at hax
      rw [LocalizedModule.mk_eq] at hax
      obtain ⟨u, hu⟩ := hax
      simp only [Submonoid.smul_def, one_smul, smul_zero, ← mul_smul] at hu
      rcases smul_eq_zero.mp hu with hur | hm
      · have hu0 : (u : R) ≠ 0 := by
          intro h0
          exact u.2 (h0 ▸ P.zero_mem)
        have hr0 : r = 0 := (mul_eq_zero.mp hur).resolve_left hu0
        left
        rw [hr0, Localization.mk_zero]
      · right
        rw [hm, LocalizedModule.zero_mk]
    by_cases hPbot : P = ⊥
    · have hfield : IsField (Localization.AtPrime P) := by
        refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
        induction x using Localization.induction_on with | H rs =>
        rcases rs with ⟨r, s⟩
        have hr : r ≠ 0 := by
          intro hr0
          apply hx
          rw [hr0, Localization.mk_zero]
        have hrP : r ∈ P.primeCompl := by
          intro h
          rw [hPbot] at h
          exact hr h
        refine ⟨Localization.mk (s : R) ⟨r, hrP⟩, ?_⟩
        rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp [mul_comm]
      letI : Field (Localization.AtPrime P) := hfield.toField
      infer_instance
    · haveI : IsDiscreteValuationRing (Localization.AtPrime P) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hPbot _
      haveI : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
        Module.free_of_finite_type_torsion_free'
      infer_instance
