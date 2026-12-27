import Mathlib

/--
For a projective module \(M\) over a commutative ring \(R\),
there exists a free \(R\)-module \(N\), such that \(M \oplus N\) is free.
-/
theorem exists_directSum_free_free_of_projective (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] : ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N),
    Module.Free R N ∧ Module.Free R (N × M) := by
  classical
  let f : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hf_surj : Function.Surjective f := Finsupp.linearCombination_id_surjective R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf_surj
  have hfs : ∀ m : M, f (s m) = m := fun m => by
    have := LinearMap.congr_fun hs m
    simpa using this
  let Q := LinearMap.ker f
  let eF : (M →₀ R) ≃ₗ[R] Q × M :=
    { toFun := fun x => (⟨x - s (f x), by simp [Q, map_sub, hfs]⟩, f x)
      map_add' := fun x y => by
        apply Prod.ext
        · apply Subtype.ext; simp [map_add]; abel
        · simp [map_add]
      map_smul' := fun r x => by
        apply Prod.ext
        · apply Subtype.ext; simp [map_smul, smul_sub]
        · simp [map_smul]
      invFun := fun p => p.1.1 + s p.2
      left_inv := fun x => by simp
      right_inv := fun ⟨⟨q, hq⟩, m⟩ => by
        have hfq : f q = 0 := hq
        apply Prod.ext
        · apply Subtype.ext; simp [map_add, hfq, hfs]
        · simp [map_add, hfq, hfs] }
  let eProd : (ℕ →₀ Q × M) ≃ₗ[R] (ℕ →₀ Q) × (ℕ →₀ M) :=
    { toFun := fun g =>
        (g.mapRange (LinearMap.fst R Q M) rfl, g.mapRange (LinearMap.snd R Q M) rfl)
      map_add' := fun g1 g2 => by
        apply Prod.ext
        · refine Finsupp.ext fun n => ?_
          simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Prod.fst_add, LinearMap.fst_apply]
        · refine Finsupp.ext fun n => ?_
          simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Prod.snd_add, LinearMap.snd_apply]
      map_smul' := fun r g => by
        apply Prod.ext
        · refine Finsupp.ext fun n => ?_
          simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, Prod.smul_fst, LinearMap.fst_apply,
            RingHom.id_apply]
        · refine Finsupp.ext fun n => ?_
          simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, Prod.smul_snd, LinearMap.snd_apply,
            RingHom.id_apply]
      invFun := fun p =>
        p.1.mapRange (LinearMap.inl R Q M) rfl + p.2.mapRange (LinearMap.inr R Q M) rfl
      left_inv := fun g => by
        refine Finsupp.ext fun n => Prod.ext ?_ ?_
        · simp only [Finsupp.add_apply, Finsupp.mapRange_apply, Prod.fst_add,
            LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, add_zero]
        · simp only [Finsupp.add_apply, Finsupp.mapRange_apply, Prod.snd_add,
            LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.snd_apply, zero_add]
      right_inv := fun ⟨g1, g2⟩ => by
        apply Prod.ext
        · refine Finsupp.ext fun n => ?_
          simp only [Finsupp.mapRange_apply, Finsupp.add_apply, LinearMap.fst_apply,
            Prod.fst_add, LinearMap.inl_apply, LinearMap.inr_apply, add_zero]
        · refine Finsupp.ext fun n => ?_
          simp only [Finsupp.mapRange_apply, Finsupp.add_apply, LinearMap.snd_apply,
            Prod.snd_add, LinearMap.inl_apply, LinearMap.inr_apply, zero_add] }
  let eSplit : (ℕ →₀ (M →₀ R)) ≃ₗ[R] (ℕ →₀ Q) × (ℕ →₀ M) :=
    (Finsupp.mapRange.linearEquiv eF).trans eProd
  let eNat : ℕ ⊕ Unit ≃ ℕ :=
    { toFun := fun x => match x with | Sum.inl n => n + 1 | Sum.inr () => 0
      invFun := fun n => match n with | 0 => Sum.inr () | k + 1 => Sum.inl k
      left_inv := fun x => by cases x with | inl n => rfl | inr u => cases u; rfl
      right_inv := fun n => by cases n <;> rfl }
  let eUnit : (Unit →₀ M) ≃ₗ[R] M :=
    { toFun := fun g => g ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun m => Finsupp.single () m
      left_inv := fun g => Finsupp.ext fun u => by cases u; simp
      right_inv := fun m => by simp }
  let eAbsorbM : ((ℕ →₀ M) × M) ≃ₗ[R] (ℕ →₀ M) :=
    ((LinearEquiv.refl R (ℕ →₀ M)).prod eUnit.symm).trans
      ((Finsupp.sumFinsuppLEquivProdFinsupp R).symm.trans (Finsupp.domLCongr eNat))
  let eAssoc : (((ℕ →₀ Q) × (ℕ →₀ M)) × M) ≃ₗ[R] ((ℕ →₀ Q) × ((ℕ →₀ M) × M)) :=
    { toFun := fun p => (p.1.1, (p.1.2, p.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ((p.1, p.2.1), p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eTotal : ((ℕ →₀ (M →₀ R)) × M) ≃ₗ[R] (ℕ →₀ (M →₀ R)) :=
    (eSplit.prod (LinearEquiv.refl R M)).trans
      (eAssoc.trans (((LinearEquiv.refl R (ℕ →₀ Q)).prod eAbsorbM).trans eSplit.symm))
  have hN_free : Module.Free R (ℕ →₀ (M →₀ R)) := inferInstance
  exact ⟨ℕ →₀ (M →₀ R), inferInstance, inferInstance, hN_free,
    Module.Free.of_equiv' hN_free eTotal.symm⟩
