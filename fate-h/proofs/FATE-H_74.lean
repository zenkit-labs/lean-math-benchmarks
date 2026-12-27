import Mathlib

theorem noZeroSMulDivisors_of_flat {R A : Type} [CommRing R] [IsDomain R] [ValuationRing R] [AddCommGroup A]
    [Module R A] [Module.Flat R A] : NoZeroSMulDivisors R A := by
  refine ⟨fun {c x} hcx => ?_⟩
  by_cases hc : c = 0
  · exact Or.inl hc
  right
  let I : Ideal R := Ideal.span {c}
  have hcI : c ∈ I := Ideal.mem_span_singleton_self c
  have hI : I.FG := ⟨{c}, by simp [I]⟩
  have hinj : Function.Injective (LinearMap.rTensor A (Submodule.subtype I)) :=
    (Module.Flat.iff_rTensor_injective.mp ‹Module.Flat R A›) hI
  let f : R →ₗ[R] I :=
    { toFun := fun r => ⟨r * c, Ideal.mul_mem_left I r hcI⟩
      map_add' := by
        intro r s
        apply Subtype.ext
        simp [add_mul]
      map_smul' := by
        intro r s
        apply Subtype.ext
        simp [mul_assoc] }
  have hf_inj : Function.Injective f := by
    intro r s h
    exact mul_right_cancel₀ hc (congrArg Subtype.val h)
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : y.val ∈ I := y.2
    rw [Ideal.mem_span_singleton'] at hy
    obtain ⟨r, hr⟩ := hy
    exact ⟨r, Subtype.ext hr⟩
  let e : R ≃ₗ[R] I := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he1 : e 1 = ⟨c, hcI⟩ := by
    apply Subtype.ext
    simp [e, f]
  let j : A →ₗ[R] TensorProduct R R A := TensorProduct.mk R R A 1
  let z : TensorProduct R I A := (⟨c, hcI⟩ : I) ⊗ₜ[R] x
  have hz : z = 0 := by
    apply hinj
    have hmap : (LinearMap.rTensor A (Submodule.subtype I)) z = c ⊗ₜ[R] x := by
      rw [show z = (⟨c, hcI⟩ : I) ⊗ₜ[R] x from rfl]
      rw [LinearMap.rTensor_tmul]
      rfl
    rw [hmap]
    apply (TensorProduct.lid R A).injective
    simpa [TensorProduct.lid_tmul] using hcx
  have hz_eq : z = (LinearEquiv.rTensor A e) (j x) := by
    simp [z, j, he1]
  have hjx : j x = 0 := by
    apply (LinearEquiv.rTensor A e).injective
    simpa [hz_eq] using hz
  have hx0 : x = 0 := by
    have h := congrArg (TensorProduct.lid R A) hjx
    simpa [j, TensorProduct.lid_tmul] using h
  exact hx0
