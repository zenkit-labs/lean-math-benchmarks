import Mathlib

/--
A commutative ring \( A \) is \textit{absolutely flat} if every \( A \)-module is flat.
-/
class IsAbsolutelyFlat (R : Type) [CommRing R] : Prop where
  out ⦃P : Type⦄ [AddCommGroup P] [Module R P] : Module.Flat R P

/--
Prove that \( A \) is absolutely flat if and only if every principal ideal is idempotent.
-/
theorem isAbsolutelyFlat_iff_principal_ideal_idempotent (R : Type) [CommRing R] :
    IsAbsolutelyFlat R ↔ (∀ I : Ideal R, I.IsPrincipal → I ^ 2 = I) := by
  constructor
  · intro h I _
    apply le_antisymm (Ideal.pow_le_self two_ne_zero)
    intro x hx
    haveI : Module.Flat R (R ⧸ I) := h.out (P := R ⧸ I)
    have hinj : Function.Injective (I.subtype.rTensor (R ⧸ I)) :=
      Module.Flat.rTensor_preserves_injective_linearMap I.subtype I.injective_subtype
    have hzero : TensorProduct.tmul R (⟨x, hx⟩ : I) (1 : R ⧸ I) = 0 := by
      apply hinj
      rw [LinearMap.rTensor_tmul, Submodule.coe_subtype, map_zero]
      change TensorProduct.tmul R x (1 : R ⧸ I) = 0
      have hx1 : (x : R) = x • (1 : R) := by simp
      rw [hx1, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      have hmk : (algebraMap R (R ⧸ I)) x = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hx
      rw [hmk, TensorProduct.tmul_zero]
    let B : I →ₗ[R] (R ⧸ I) →ₗ[R] (R ⧸ I ^ 2) :=
      { toFun := fun a =>
          I.liftQ ((Ideal.Quotient.mkₐ R (I ^ 2)).toLinearMap.comp (LinearMap.mulRight R a.1))
            (by
              intro r hr
              simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply,
                AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
                Ideal.Quotient.eq_zero_iff_mem, sq]
              exact Ideal.mul_mem_mul hr a.2)
        map_add' := fun a b => by
          apply LinearMap.ext
          intro q
          refine Quotient.inductionOn' q fun r => ?_
          change Ideal.Quotient.mk (I ^ 2) (r * (a.1 + b.1)) =
            Ideal.Quotient.mk (I ^ 2) (r * a.1) + Ideal.Quotient.mk (I ^ 2) (r * b.1)
          rw [mul_add, map_add]
        map_smul' := fun c a => by
          apply LinearMap.ext
          intro q
          refine Quotient.inductionOn' q fun r => ?_
          change Ideal.Quotient.mk (I ^ 2) (r * (c * a.1)) =
            c • Ideal.Quotient.mk (I ^ 2) (r * a.1)
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
          congr 1
          ring }
    have hB : TensorProduct.lift B (TensorProduct.tmul R (⟨x, hx⟩ : I) (1 : R ⧸ I)) = 0 := by
      rw [hzero, map_zero]
    simp only [TensorProduct.lift.tmul, B, LinearMap.coe_mk, AddHom.coe_mk] at hB
    change Ideal.Quotient.mk (I ^ 2) ((1 : R) * x) = 0 at hB
    rw [one_mul, Ideal.Quotient.eq_zero_iff_mem] at hB
    exact hB
  · intro h
    have hsingle : ∀ a : R, ∃ e : R, e * e = e ∧ Ideal.span ({a} : Set R) = Ideal.span {e} := by
      intro a
      have hsq : Ideal.span ({a} : Set R) ^ 2 = Ideal.span {a} :=
        h _ ⟨a, rfl⟩
      have ha : a ∈ Ideal.span ({a ^ 2} : Set R) := by
        rw [← Ideal.span_singleton_pow, hsq]
        exact Ideal.subset_span (Set.mem_singleton a)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
      refine ⟨c * a, ?_, ?_⟩
      · calc
          c * a * (c * a) = c * (c * a ^ 2) := by ring
          _ = c * a := by rw [hc]
      · apply le_antisymm
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
          refine ⟨a, ?_⟩
          calc
            a * (c * a) = c * a ^ 2 := by ring
            _ = a := hc
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
          exact ⟨c, rfl⟩
    have hsup : ∀ e f : R, e * e = e → f * f = f →
        ∃ g : R, g * g = g ∧
          Ideal.span ({e} : Set R) ⊔ Ideal.span {f} = Ideal.span {g} := by
      intro e f he hf
      refine ⟨e + f - e * f, ?_, ?_⟩
      · calc
          (e + f - e * f) * (e + f - e * f)
              = e * e + f * f + (e * e) * (f * f) + 2 * e * f - 2 * (e * e) * f - 2 * e * (f * f) := by ring
          _ = e + f + e * f + 2 * e * f - 2 * e * f - 2 * e * f := by rw [he, hf]
          _ = e + f - e * f := by ring
      · apply le_antisymm
        · refine sup_le ?_ ?_
          · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
            refine ⟨e, ?_⟩
            calc
              e * (e + f - e * f) = e * e + e * f - (e * e) * f := by ring
              _ = e + e * f - e * f := by rw [he]
              _ = e := by ring
          · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
            refine ⟨f, ?_⟩
            calc
              f * (e + f - e * f) = e * f + f * f - e * (f * f) := by ring
              _ = e * f + f - e * f := by rw [hf]
              _ = f := by ring
        · rw [Ideal.span_singleton_le_iff_mem]
          have he' : e ∈ Ideal.span ({e} : Set R) ⊔ Ideal.span {f} :=
            Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton e))
          have hf' : f ∈ Ideal.span ({e} : Set R) ⊔ Ideal.span {f} :=
            Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
          exact Submodule.sub_mem _ (Submodule.add_mem _ he' hf') (Ideal.mul_mem_left _ e hf')
    have hfg : ∀ I : Ideal R, I.FG → ∃ e : R, e * e = e ∧ I = Ideal.span {e} := by
      rintro I ⟨s, rfl⟩
      classical
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨0, by simp, ?_⟩
        rw [Finset.coe_empty, Ideal.span_empty]
        exact le_antisymm bot_le ((Ideal.span_singleton_le_iff_mem ⊥).mpr (Submodule.zero_mem _))
      | @insert a s _ ih =>
        obtain ⟨e₁, he₁, hae₁⟩ := hsingle a
        obtain ⟨e₂, he₂, hse₂⟩ := ih
        obtain ⟨g, hg, hsupg⟩ := hsup e₁ e₂ he₁ he₂
        refine ⟨g, hg, ?_⟩
        rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union, hae₁, hse₂, hsupg]
    refine ⟨fun P _ _ => Module.Flat.iff_rTensor_injective.mpr fun I hIfg => ?_⟩
    obtain ⟨e, he, hIe⟩ := hfg I hIfg
    have heI : e ∈ I := by
      rw [hIe]
      exact Ideal.subset_span (Set.mem_singleton e)
    let ρ : R →ₗ[R] I :=
      { toFun := fun r => ⟨r * e, I.mul_mem_left r heI⟩
        map_add' := fun r s => Subtype.ext (add_mul r s e)
        map_smul' := fun c r => Subtype.ext (mul_assoc c r e) }
    have hcomp : ρ.comp I.subtype = LinearMap.id := by
      ext ⟨x, hx⟩
      rw [hIe, Ideal.mem_span_singleton'] at hx
      obtain ⟨c, rfl⟩ := hx
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply, ρ,
        LinearMap.coe_mk, AddHom.coe_mk, Subtype.mk.injEq]
      calc
        c * e * e = c * (e * e) := by ring
        _ = c * e := by rw [he]
    have hleft : Function.LeftInverse (ρ.rTensor P) (I.subtype.rTensor P) := by
      intro z
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, LinearMap.rTensor_id,
        LinearMap.id_apply]
    exact hleft.injective
