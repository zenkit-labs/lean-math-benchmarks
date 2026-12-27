import Mathlib

section FerrandVasconcelos

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

section Block1

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma hasProjectiveDimensionLT_one_of_projective (P : C) [Projective P] :
    HasProjectiveDimensionLT P 1 := by
  letI := HasDerivedCategory.standard C
  letI := HasExt.standard C
  rw [hasProjectiveDimensionLT_iff]
  intro i hi Y e
  ext
  change e.hom = (0 : Ext.{max u v} P Y i).hom
  rw [Ext.zero_hom]
  let W := (HomotopyCategory.subcategoryAcyclic C).W
  let S₀P : CochainComplex C ℤ := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj P
  let S₀Y : CochainComplex C ℤ := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Y
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e_iso_tgt : ((DerivedCategory.singleFunctor C 0).obj Y)⟦(i : ℤ)⟧ ≅
      DerivedCategory.Qh.obj ((q.obj S₀Y)⟦(i : ℤ)⟧) :=
    (DerivedCategory.Qh.commShiftIso (i : ℤ)).symm.app (q.obj S₀Y)
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction DerivedCategory.Qh W
    (e.hom ≫ e_iso_tgt.hom)
  let K : CochainComplex C ℤ := φ.X'.as
  obtain ⟨s₀, hs₀⟩ := q.map_surjective (X := K) (Y := S₀P) φ.s
  obtain ⟨f₀, hf₀⟩ := q.map_surjective (X := K) (Y := S₀Y⟦(i : ℤ)⟧)
    (φ.f ≫ (q.commShiftIso (i : ℤ)).inv.app S₀Y)
  have hs_qiso : QuasiIso s₀ := by
    have hsW : (HomotopyCategory.subcategoryAcyclic C).W φ.s := φ.hs
    rw [← HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W] at hsW
    rw [← hs₀, HomotopyCategory.quotient_map_mem_quasiIso_iff] at hsW
    exact hsW
  haveI : IsIso (HomologicalComplex.homologyMap s₀ 0) :=
    (quasiIsoAt_iff_isIso_homologyMap s₀ 0).mp ((quasiIso_iff s₀).mp hs_qiso 0)
  let isoH : K.homology 0 ≅ P :=
    asIso (HomologicalComplex.homologyMap s₀ 0) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 P
  haveI : Epi (K.homologyπ 0 ≫ isoH.hom) := epi_comp _ _
  let u : P ⟶ K.cycles 0 := Projective.factorThru (𝟙 P) (K.homologyπ 0 ≫ isoH.hom)
  have hu : u ≫ K.homologyπ 0 ≫ isoH.hom = 𝟙 P := Projective.factorThru_comp _ _
  let g₀ : S₀P ⟶ K :=
    HomologicalComplex.mkHomFromSingle (u ≫ K.iCycles 0) (fun k hk => by
      simp [Category.assoc, HomologicalComplex.iCycles_d])
  have hgs : g₀ ≫ s₀ = 𝟙 S₀P := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, g₀,
      HomologicalComplex.mkHomFromSingle_f, Category.assoc]
    rw [← HomologicalComplex.cyclesMap_i]
    rw [← cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P).hom]
    simp only [Category.assoc, Category.id_comp]
    rw [← HomologicalComplex.singleObjCyclesSelfIso_hom,
      ← HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
      ← Category.assoc (HomologicalComplex.cyclesMap s₀ 0),
      ← HomologicalComplex.homologyπ_naturality]
    have h4 := congrArg ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P).hom ≫ ·) hu
    simp only [isoH, Iso.trans_hom, asIso_hom, Category.assoc, Category.comp_id] at h4 ⊢
    rw [Category.id_comp]
    exact h4
  have hgf : g₀ ≫ f₀ = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    have hzero : IsZero ((S₀Y⟦(i : ℤ)⟧).X 0) := by
      change IsZero (S₀Y.X (0 + (i : ℤ)))
      rw [zero_add]
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Y (i : ℤ) (by omega)
    exact hzero.eq_of_tgt _ _
  have hmap : φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W) = 0 := by
    have hinv : DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.s = 𝟙 _ := by
      rw [← hs₀, ← Functor.map_comp, ← Functor.map_comp, hgs]
      simp
    have h_eq : φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W) =
        DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.f := by
      calc φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W)
          = 𝟙 _ ≫ φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W) :=
            (Category.id_comp _).symm
        _ = (DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.s) ≫
              φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W) := by
            erw [hinv]; rfl
        _ = DerivedCategory.Qh.map (q.map g₀) ≫
              (DerivedCategory.Qh.map φ.s ≫
                φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W)) :=
            Category.assoc _ _ _
        _ = DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.f := by
            rw [MorphismProperty.RightFraction.map_s_comp_map]
    rw [h_eq]
    have h_comp : DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.f ≫
        DerivedCategory.Qh.map ((q.commShiftIso (i : ℤ)).inv.app S₀Y) = 0 := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← hf₀, ← Functor.map_comp,
        hgf, Functor.map_zero, Functor.map_zero]
    haveI : IsIso (DerivedCategory.Qh.map ((q.commShiftIso (i : ℤ)).inv.app S₀Y)) := inferInstance
    rw [← cancel_mono (DerivedCategory.Qh.map ((q.commShiftIso (i : ℤ)).inv.app S₀Y)),
      Category.assoc, h_comp, zero_comp]
  have h0 : e.hom ≫ e_iso_tgt.hom = 0 := by
    rw [hφ, hmap]
  rw [← cancel_mono e_iso_tgt.hom, h0, zero_comp]

private lemma projective_of_hasProjectiveDimensionLT_one (X : C) [HasProjectiveDimensionLT X 1] :
    Projective X := by
  letI := HasDerivedCategory.standard C
  letI := HasExt.standard C
  refine ⟨fun {E Y} f e he => ?_⟩
  let S : ShortComplex C := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel e)) inferInstance he
  have h_ext0 : (Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 :=
    Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 (le_refl 1)
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ f) (zero_add 1) h_ext0
  let u₀ : (DerivedCategory.singleFunctor C 0).obj X ⟶ (DerivedCategory.singleFunctor C 0).obj E :=
    (ShiftedHom.homEquiv (↑(0 : ℕ) : ℤ) (by simp)).symm x₂.hom
  have hcomp : u₀ ≫ (DerivedCategory.singleFunctor C 0).map e =
      (DerivedCategory.singleFunctor C 0).map f := by
    apply (ShiftedHom.homEquiv (↑(0 : ℕ) : ℤ) (by simp)).injective
    change ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) (u₀ ≫ (DerivedCategory.singleFunctor C 0).map e) =
      ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) ((DerivedCategory.singleFunctor C 0).map f)
    calc ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) (u₀ ≫ (DerivedCategory.singleFunctor C 0).map e)
        = u₀ ≫ ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) ((DerivedCategory.singleFunctor C 0).map e) := by
          simp [ShiftedHom.mk₀, Category.assoc]
      _ = (ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) u₀).comp
            (ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) ((DerivedCategory.singleFunctor C 0).map e))
            (by simp) :=
          (ShiftedHom.mk₀_comp (↑(0 : ℕ) : ℤ) (by simp) u₀ _).symm
      _ = x₂.hom.comp (Ext.mk₀ e).hom (by simp) := by
          rw [show ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) u₀ = x₂.hom from
            (ShiftedHom.homEquiv (↑(0 : ℕ) : ℤ) (by simp)).apply_symm_apply x₂.hom, Ext.mk₀_hom]
      _ = (Ext.mk₀ f).hom := by
          rw [← Ext.comp_hom, hx₂]
      _ = ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) ((DerivedCategory.singleFunctor C 0).map f) :=
          Ext.mk₀_hom f
  let H0 := DerivedCategory.homologyFunctor C 0
  let eH : DerivedCategory.singleFunctor C 0 ⋙ H0 ≅ 𝟭 C :=
    isoWhiskerRight
      ((SingleFunctors.evaluation _ _ 0).mapIso (DerivedCategory.singleFunctorsPostcompQIso C)) H0 ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (CochainComplex.singleFunctor C 0)
      (DerivedCategory.homologyFunctorFactors C 0) ≪≫
    HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℤ) 0
  let g : X ⟶ E := eH.inv.app X ≫ H0.map u₀ ≫ eH.hom.app E
  refine ⟨g, ?_⟩
  dsimp only [g]
  rw [Category.assoc, Category.assoc]
  have hnat_e : H0.map ((DerivedCategory.singleFunctor C 0).map e) ≫ eH.hom.app Y =
      eH.hom.app E ≫ e := eH.hom.naturality e
  have hnat_f : H0.map ((DerivedCategory.singleFunctor C 0).map f) ≫ eH.hom.app Y =
      eH.hom.app X ≫ f := eH.hom.naturality f
  calc eH.inv.app X ≫ H0.map u₀ ≫ eH.hom.app E ≫ e
      = eH.inv.app X ≫ H0.map u₀ ≫
          H0.map ((DerivedCategory.singleFunctor C 0).map e) ≫ eH.hom.app Y := by
        rw [← hnat_e]
    _ = eH.inv.app X ≫ H0.map ((DerivedCategory.singleFunctor C 0).map f) ≫ eH.hom.app Y := by
        rw [← Category.assoc (H0.map u₀), ← Functor.map_comp, hcomp]
    _ = eH.inv.app X ≫ eH.hom.app X ≫ f := by
        rw [hnat_f]
    _ = f := by rw [← Category.assoc, eH.inv_hom_id_app, Category.id_comp]

end Block1

section Block2

private def linearMapExtendQuot {R A B : Type} [CommRing R] (J : Ideal R)
    [AddCommGroup A] [Module R A] [Module (R ⧸ J) A] [IsScalarTower R (R ⧸ J) A]
    [AddCommGroup B] [Module R B] [Module (R ⧸ J) B] [IsScalarTower R (R ⧸ J) B]
    (f : A →ₗ[R] B) : A →ₗ[R ⧸ J] B where
  toFun := f
  map_add' := f.map_add
  map_smul' rbar a := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
    change f (algebraMap R (R ⧸ J) r • a) = algebraMap R (R ⧸ J) r • f a
    rw [algebraMap_smul, algebraMap_smul, map_smul]

private inductive HasFinFreeRes (R : Type) [CommRing R] :
    ∀ (M : Type) [AddCommGroup M] [Module R M], ℕ → ℤ → Prop
  | base (M : Type) [AddCommGroup M] [Module R M] (m : ℕ)
      (e : M ≃ₗ[R] (Fin m → R)) : HasFinFreeRes R M 0 (m : ℤ)
  | step (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) (chi : ℤ) (m : ℕ)
      (f : (Fin m → R) →ₗ[R] M) (hf : Function.Surjective f)
      (hk : HasFinFreeRes R (LinearMap.ker f) n chi) :
      HasFinFreeRes R M (n + 1) ((m : ℤ) - chi)

private inductive HasMinFreeRes (R : Type) [CommRing R] [IsLocalRing R] :
    ∀ (M : Type) [AddCommGroup M] [Module R M], ℕ → Prop
  | base (M : Type) [AddCommGroup M] [Module R M] (m : ℕ)
      (e : M ≃ₗ[R] (Fin m → R)) : HasMinFreeRes R M 0
  | step (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) (m : ℕ)
      (f : (Fin m → R) →ₗ[R] M) (hf : Function.Surjective f)
      (hmin : LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin m → R)))
      (hk : HasMinFreeRes R (LinearMap.ker f) n) :
      HasMinFreeRes R M (n + 1)

private lemma hasFinFreeRes_of_equiv {R M M' : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) (e : M' ≃ₗ[R] M) :
    HasFinFreeRes R M' n chi := by
  cases h with
  | base _ m e0 => exact HasFinFreeRes.base M' m (e.trans e0)
  | step _ n chi' m f hf hk =>
    let f' : (Fin m → R) →ₗ[R] M' := e.symm.toLinearMap.comp f
    have hf' : Function.Surjective f' := e.symm.surjective.comp hf
    have hker : LinearMap.ker f' = LinearMap.ker f := by
      ext x; simp [f', LinearMap.mem_ker]
    have ek : LinearMap.ker f' ≃ₗ[R] LinearMap.ker f := LinearEquiv.ofEq _ _ hker
    exact HasFinFreeRes.step M' n chi' m f' hf' (hasFinFreeRes_of_equiv hk ek)

private lemma hasFinFreeRes_of_hasMinFreeRes {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (h : HasMinFreeRes R M n) :
    ∃ chi, HasFinFreeRes R M n chi := by
  induction h with
  | base M m e => exact ⟨m, HasFinFreeRes.base M m e⟩
  | step M n m f hf _ _ ih =>
    obtain ⟨chi, hchi⟩ := ih
    exact ⟨(m : ℤ) - chi, HasFinFreeRes.step M n chi m f hf hchi⟩

private lemma exists_minimal_surjection (R M : Type) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (m : ℕ) (f : (Fin m → R) →ₗ[R] M), Function.Surjective f ∧
      LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin m → R)) := by
  let k := IsLocalRing.ResidueField R
  let N : Submodule R M := IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)
  let Q := M ⧸ N
  have htors : Module.IsTorsionBySet R Q (IsLocalRing.maximalIdeal R) := by
    intro q r
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    change Submodule.Quotient.mk (r.1 • x) = (0 : Q)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul r.2 Submodule.mem_top
  letI : Module k Q := htors.module
  haveI : IsScalarTower R k Q := htors.isScalarTower
  haveI : Module.Finite k Q := Module.Finite.of_restrictScalars_finite R k Q
  let b := Module.finBasis k Q
  let m := Module.finrank k Q
  have hlift : ∀ i : Fin m, ∃ v : M, N.mkQ v = b i :=
    fun i => Submodule.mkQ_surjective N (b i)
  choose v hv using hlift
  let f : (Fin m → R) →ₗ[R] M := (Pi.basisFun R (Fin m)).constr R v
  have hf_apply : ∀ c : Fin m → R, f c = ∑ i, c i • v i := by
    intro c
    simp [f, Pi.basisFun_equivFun, Finsupp.linearCombination_apply]
  have hf_surj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
    intro x _
    have hcoeff : ∀ i : Fin m, ∃ r : R, IsLocalRing.residue R r = b.repr (N.mkQ x) i :=
      fun i => Ideal.Quotient.mk_surjective _
    choose c hc using hcoeff
    have hdiff : x - f c ∈ N := by
      rw [← Submodule.ker_mkQ N, LinearMap.mem_ker, map_sub, hf_apply, map_sum, sub_eq_zero]
      rw [← b.sum_repr (N.mkQ x)]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hv i, ← hc i]
      exact (algebraMap_smul k (c i) (b i)).symm
    have hsum : x = f c + (x - f c) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self f c) hdiff
  have hker : LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin m → R)) := by
    intro c hc
    rw [LinearMap.mem_ker, hf_apply] at hc
    have h0 : ∑ i : Fin m, IsLocalRing.residue R (c i) • b i = 0 := by
      have := congrArg N.mkQ hc
      rw [map_zero, map_sum] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hv i]
      exact algebraMap_smul k (c i) (b i)
    have hci : ∀ i : Fin m, c i ∈ IsLocalRing.maximalIdeal R := by
      intro i
      have hli := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun j => IsLocalRing.residue R (c j)) h0 i
      exact Ideal.Quotient.eq_zero_iff_mem.mp hli
    have hceq : c = ∑ i : Fin m, c i • (Pi.single i (1 : R) : Fin m → R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hceq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (hci i) Submodule.mem_top
  exact ⟨m, f, hf_surj, hker⟩

private lemma free_of_projective_local (R M : Type) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ m : ℕ, Nonempty (M ≃ₗ[R] (Fin m → R)) := by
  obtain ⟨m, f, hf_surj, hker⟩ := exists_minimal_surjection R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf_surj
  let p : (Fin m → R) →ₗ[R] (Fin m → R) := LinearMap.id - s.comp f
  have hrange : LinearMap.range p = LinearMap.ker f := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, p, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_sub, show f (s (f y)) = f y from LinearMap.congr_fun hs (f y), sub_self]
    · intro hx
      exact ⟨x, by rw [hx, map_zero, sub_zero]⟩
  have hfg : (LinearMap.ker f).FG := by
    rw [← hrange, ← Submodule.map_top]
    exact Module.Finite.fg_top.map p
  have hle : LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • LinearMap.ker f := by
    have hmap : (LinearMap.ker f).map p = LinearMap.ker f := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simp [p, hy]
      · intro hx
        exact ⟨x, hx, by simp [p, hx]⟩
    calc LinearMap.ker f = (LinearMap.ker f).map p := hmap.symm
      _ ≤ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin m → R))).map p :=
        Submodule.map_mono hker
      _ = IsLocalRing.maximalIdeal R • ((⊤ : Submodule R (Fin m → R)).map p) :=
        Submodule.map_smul'' _ _ _
      _ = IsLocalRing.maximalIdeal R • LinearMap.ker f := by
        rw [Submodule.map_top, hrange]
  have hbot : LinearMap.ker f = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg hle
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  exact ⟨m, ⟨(LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hbot, hf_surj⟩).symm⟩⟩

private lemma shortExact_ker_surj {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hf : Function.Surjective f) :
    (ShortComplex.moduleCatMk (LinearMap.ker f).subtype f
      (by ext ⟨_, hx⟩; exact hx)).ShortExact := by
  let S := ShortComplex.moduleCatMk (LinearMap.ker f).subtype f (by ext ⟨_, hx⟩; exact hx)
  have hex : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    ext
    simp [S]
  haveI : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr Subtype.val_injective
  haveI : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr hf
  exact ShortComplex.ShortExact.mk' hex inferInstance inferInstance

private lemma hasMinFreeRes_of_hasProjectiveDimensionLE (R : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) n → HasMinFreeRes R M n
  | 0, M, _, _, _, hpd => by
    haveI : HasProjectiveDimensionLT (ModuleCat.of R M) 1 := hpd
    haveI : Projective (ModuleCat.of R M) := projective_of_hasProjectiveDimensionLT_one _
    haveI : Module.Projective R M := IsProjective.iff_projective.mpr inferInstance
    obtain ⟨m, ⟨e⟩⟩ := free_of_projective_local R M
    exact HasMinFreeRes.base M m e
  | n + 1, M, _, _, _, hpd => by
    obtain ⟨m, f, hf, hker⟩ := exists_minimal_surjection R M
    have hS := shortExact_ker_surj f hf
    haveI : Projective (ModuleCat.of R (Fin m → R)) :=
      ModuleCat.projective_of_free (Pi.basisFun R (Fin m))
    have hF : HasProjectiveDimensionLT (ModuleCat.of R (Fin m → R)) (n + 1) := by
      haveI := hasProjectiveDimensionLT_one_of_projective (ModuleCat.of R (Fin m → R))
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
    have hKpd : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker f)) n :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) hF hpd
    haveI : Module.Finite R (LinearMap.ker f) := inferInstance
    exact HasMinFreeRes.step M n m f hf hker
      (hasMinFreeRes_of_hasProjectiveDimensionLE R n (LinearMap.ker f) hKpd)

private lemma hasProjectiveDimensionLE_of_hasFinFreeRes {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) :
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  induction h with
  | base M m e =>
    haveI : Projective (ModuleCat.of R M) :=
      ModuleCat.projective_of_free ((Pi.basisFun R (Fin m)).map e.symm)
    exact hasProjectiveDimensionLT_one_of_projective (ModuleCat.of R M)
  | step M n chi m f hf _ ih =>
    have hS := shortExact_ker_surj f hf
    haveI : Projective (ModuleCat.of R (Fin m → R)) :=
      ModuleCat.projective_of_free (Pi.basisFun R (Fin m))
    have hF : HasProjectiveDimensionLT (ModuleCat.of R (Fin m → R)) (n + 2) := by
      haveI := hasProjectiveDimensionLT_one_of_projective (ModuleCat.of R (Fin m → R))
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 2) (by omega)
    exact hS.hasProjectiveDimensionLT_X₃ (n + 1) ih hF

private lemma module_finite_of_hasFinFreeRes {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) :
    Module.Finite R M := by
  cases h with
  | base _ m e => exact Module.Finite.equiv e.symm
  | step _ _ _ m f hf _ => exact Module.Finite.of_surjective f hf

end Block2

section Block3

private lemma depth_zero_free {S M : Type} [CommRing S] [IsLocalRing S]
    [AddCommGroup M] [Module S M]
    (hdepth : ∃ a : S, a ≠ 0 ∧ ∀ x ∈ IsLocalRing.maximalIdeal S, x * a = 0)
    {n : ℕ} (h : HasMinFreeRes S M n) :
    ∃ r : ℕ, Nonempty (M ≃ₗ[S] (Fin r → S)) := by
  obtain ⟨a, ha0, hax⟩ := hdepth
  induction h with
  | base M m e => exact ⟨m, ⟨e⟩⟩
  | step M n m f hf hmin _ ih =>
    obtain ⟨r, ⟨ek⟩⟩ := ih
    have hr0 : r = 0 := by
      by_contra hr
      have hpos : 0 < r := Nat.pos_of_ne_zero hr
      let idx : Fin r := ⟨0, hpos⟩
      let v : LinearMap.ker f := ek.symm (Pi.single idx (1 : S))
      have hav : a • v.1 = 0 := by
        have hvmem : v.1 ∈ IsLocalRing.maximalIdeal S • (⊤ : Submodule S (Fin m → S)) := hmin v.2
        refine Submodule.smul_induction_on hvmem ?_ ?_
        · intro x hx w _
          rw [smul_smul, mul_comm, hax x hx, zero_smul]
        · intro w₁ w₂ h₁ h₂
          rw [smul_add, h₁, h₂, add_zero]
      have hav' : a • v = 0 := Subtype.ext hav
      have h1 : ek (a • v) = 0 := by rw [hav', map_zero]
      rw [map_smul, LinearEquiv.apply_symm_apply] at h1
      have h2 := congrFun h1 idx
      simp [idx] at h2
      exact ha0 h2
    subst hr0
    have hbot : LinearMap.ker f = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hsub : Subsingleton (LinearMap.ker f) := ek.toEquiv.subsingleton
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0)
    exact ⟨m, ⟨(LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hbot, hf⟩).symm⟩⟩

private def prodLinearEquiv {S A B C D : Type} [CommRing S]
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    [AddCommGroup C] [Module S C] [AddCommGroup D] [Module S D]
    (e₁ : A ≃ₗ[S] C) (e₂ : B ≃ₗ[S] D) : (A × B) ≃ₗ[S] (C × D) :=
  LinearEquiv.ofLinear (LinearMap.prodMap e₁.toLinearMap e₂.toLinearMap)
    (LinearMap.prodMap e₁.symm.toLinearMap e₂.symm.toLinearMap)
    (by apply LinearMap.ext; rintro ⟨c, d⟩; simp)
    (by apply LinearMap.ext; rintro ⟨a, b⟩; simp)

private lemma euler_unique {S M : Type} [CommRing S] [IsLocalRing S]
    [AddCommGroup M] [Module S M] {n : ℕ} {chi : ℤ}
    (h : HasFinFreeRes S M n chi) :
    ∀ r : ℕ, Nonempty (M ≃ₗ[S] (Fin r → S)) → chi = (r : ℤ) := by
  induction h with
  | base M m e =>
    intro r ⟨er⟩
    have hfr := LinearEquiv.finrank_eq (e.symm.trans er)
    rw [Module.finrank_fin_fun S, Module.finrank_fin_fun S] at hfr
    exact_mod_cast hfr
  | step M n chi m f hf _ ih =>
    intro r ⟨er⟩
    haveI : Module.Free S M := Module.Free.of_equiv er.symm
    haveI : Module.Projective S M := inferInstance
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hfs : ∀ z, f (s z) = z := fun z => LinearMap.congr_fun hs z
    let splitEquiv : (Fin m → S) ≃ₗ[S] LinearMap.ker f × M :=
      LinearEquiv.ofLinear
        { toFun := fun x => (⟨x - s (f x), by
            rw [LinearMap.mem_ker, map_sub, hfs (f x), sub_self]⟩, f x)
          map_add' := fun x y => by ext <;> simp [sub_add_sub_comm]
          map_smul' := fun c x => by ext <;> simp [smul_sub] }
        { toFun := fun p => p.1.1 + s p.2
          map_add' := fun p q => by simp; abel
          map_smul' := fun c p => by simp }
        (by
          apply LinearMap.ext
          rintro ⟨⟨x, hx⟩, y⟩
          apply Prod.ext
          · apply Subtype.ext
            simp [LinearMap.mem_ker.mp hx, hfs y]
          · simp [LinearMap.mem_ker.mp hx, hfs y])
        (by
          apply LinearMap.ext
          intro x
          simp)
    haveI : Module.Finite S (LinearMap.ker f) :=
      Module.Finite.of_surjective ((LinearMap.fst S (LinearMap.ker f) M).comp splitEquiv.toLinearMap)
        (Prod.fst_surjective.comp splitEquiv.surjective)
    haveI : Module.Projective S (LinearMap.ker f) := by
      haveI : Module.Projective S (LinearMap.ker f × M) :=
        Module.Projective.of_equiv splitEquiv
      exact Module.Projective.of_split (LinearMap.inl S (LinearMap.ker f) M)
        (LinearMap.fst S (LinearMap.ker f) M) (by ext; rfl)
    obtain ⟨k, ⟨ek⟩⟩ := free_of_projective_local S (LinearMap.ker f)
    have hchi : chi = (k : ℤ) := ih k ⟨ek⟩
    let eProd : (Fin m → S) ≃ₗ[S] (Fin k → S) × (Fin r → S) :=
      splitEquiv.trans (prodLinearEquiv ek er)
    have hfr := LinearEquiv.finrank_eq eProd
    rw [Module.finrank_fin_fun S, Module.finrank_prod,
      Module.finrank_fin_fun S, Module.finrank_fin_fun S] at hfr
    omega

end Block3

section Block4

private lemma hasFinFreeRes_localize {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (S : Submonoid R)
    {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) :
    HasFinFreeRes (Localization S) (LocalizedModule S M) n chi := by
  induction h with
  | base M m e =>
    let b : Basis (Fin m) R M := (Pi.basisFun R (Fin m)).map e.symm
    let bS : Basis (Fin m) (Localization S) (LocalizedModule S M) :=
      b.ofIsLocalizedModule (Localization S) S (LocalizedModule.mkLinearMap S M)
    exact HasFinFreeRes.base _ m bS.equivFun
  | step M n chi m f hf _ ih =>
    let bF : Basis (Fin m) (Localization S) (LocalizedModule S (Fin m → R)) :=
      (Pi.basisFun R (Fin m)).ofIsLocalizedModule (Localization S) S
        (LocalizedModule.mkLinearMap S (Fin m → R))
    let eF : LocalizedModule S (Fin m → R) ≃ₗ[Localization S] (Fin m → Localization S) :=
      bF.equivFun
    let fS : LocalizedModule S (Fin m → R) →ₗ[Localization S] LocalizedModule S M :=
      LocalizedModule.map S f
    let g : (Fin m → Localization S) →ₗ[Localization S] LocalizedModule S M :=
      fS.comp eF.symm.toLinearMap
    have hg : Function.Surjective g := (LocalizedModule.map_surjective S f hf).comp eF.symm.surjective
    let ιS : LocalizedModule S (LinearMap.ker f) →ₗ[Localization S] LocalizedModule S (Fin m → R) :=
      LocalizedModule.map S (LinearMap.ker f).subtype
    have hιS_inj : Function.Injective ιS :=
      LocalizedModule.map_injective S (LinearMap.ker f).subtype Subtype.val_injective
    have hex_orig : Function.Exact (LinearMap.ker f).subtype f := by
      intro x
      simp [LinearMap.mem_ker]
    have hex_loc : Function.Exact ιS fS :=
      LocalizedModule.map_exact S (LinearMap.ker f).subtype f hex_orig
    have hrange_eq : LinearMap.range (eF.toLinearMap.comp ιS) = LinearMap.ker g := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, g,
        LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨z, rfl⟩
        rw [LinearEquiv.symm_apply_apply]
        exact (hex_loc (ιS z)).mpr ⟨z, rfl⟩
      · intro hy
        obtain ⟨z, hz⟩ := (hex_loc (eF.symm y)).mp hy
        exact ⟨z, by rw [hz, LinearEquiv.apply_symm_apply]⟩
    let φ : LocalizedModule S (LinearMap.ker f) →ₗ[Localization S] LinearMap.ker g :=
      (eF.toLinearMap.comp ιS).codRestrict (LinearMap.ker g) (fun z => by
        rw [← hrange_eq]; exact LinearMap.mem_range_self _ z)
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro z₁ z₂ h12
        exact hιS_inj (eF.injective (congrArg Subtype.val h12))
      · rintro ⟨y, hy⟩
        rw [← hrange_eq] at hy
        obtain ⟨z, hz⟩ := hy
        exact ⟨z, Subtype.ext hz⟩
    let ek : LinearMap.ker g ≃ₗ[Localization S] LocalizedModule S (LinearMap.ker f) :=
      (LinearEquiv.ofBijective φ hφ_bij).symm
    exact HasFinFreeRes.step _ n chi m g hg (hasFinFreeRes_of_equiv ih ek)

end Block4

section Block5

private lemma associatedPrimes_shortExact {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (N : Submodule R M) :
    associatedPrimes R M ⊆ associatedPrimes R N ∪ associatedPrimes R (M ⧸ N) := by
  intro q hq
  rcases hq with ⟨hq_prime, x, hxq⟩
  by_cases h : ∃ r : R, r • x ≠ 0 ∧ r • x ∈ N
  · left
    obtain ⟨r, hr0, hrN⟩ := h
    refine ⟨hq_prime, ⟨r • x, hrN⟩, ?_⟩
    ext s
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, SetLike.mk_smul_mk,
      Submodule.mk_eq_zero]
    rw [smul_smul]
    have hsx : (s * r) • x = 0 ↔ s * r ∈ q := by
      rw [hxq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    have hrq : r ∉ q := by
      intro hr
      rw [hxq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr
      exact hr0 hr
    rw [hsx, hq_prime.mul_mem_iff_mem_or_mem]
    exact ⟨fun hs => Or.inl hs, fun hsr => hsr.resolve_right hrq⟩
  · right
    push_neg at h
    refine ⟨hq_prime, N.mkQ x, ?_⟩
    ext s
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Submodule.mkQ_apply,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hs
      have hs0 : s • x = 0 := by
        rw [hxq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hs
        exact hs
      rw [hs0]; exact N.zero_mem
    · intro hsN
      have hs0 : s • x = 0 := by
        by_contra hne
        exact absurd hsN (h s hne)
      rw [hxq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hs0

private lemma associatedPrimes_quot_prime_subset {R : Type} [CommRing R]
    (p : Ideal R) (hp : p.IsPrime) :
    associatedPrimes R (R ⧸ p) ⊆ {p} := by
  rintro q ⟨hq_prime, y, hqy⟩
  rw [Set.mem_singleton_iff]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have ha : a ∉ p := by
    intro hap
    have hy0 : Ideal.Quotient.mk p a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hap
    apply hq_prime.ne_top
    rw [hqy, hy0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
  ext s
  rw [hqy, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  change Ideal.Quotient.mk p (s * a) = 0 ↔ s ∈ p
  rw [Ideal.Quotient.eq_zero_iff_mem, hp.mul_mem_iff_mem_or_mem]
  exact ⟨fun h => h.resolve_right ha, fun h => Or.inl h⟩

private lemma associatedPrimes_finite (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (associatedPrimes R M).Finite := by
  haveI : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
  let S : Set (Submodule R M) := { N | (associatedPrimes R N).Finite }
  have hbot : (⊥ : Submodule R M) ∈ S := by
    change (associatedPrimes R (⊥ : Submodule R M)).Finite
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.finite_empty
  obtain ⟨N₀, hN₀, hmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S ⟨⊥, hbot⟩
  by_cases htop : N₀ = ⊤
  · subst htop
    have heq := LinearEquiv.AssociatedPrimes.eq (Submodule.topEquiv (R := R) (M := M))
    rw [← heq]
    exact hN₀
  · exfalso
    haveI : Nontrivial (M ⧸ N₀) :=
      Submodule.Quotient.nontrivial_of_lt_top N₀ (lt_top_iff_ne_top.mpr htop)
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R (M ⧸ N₀)
    rcases hp with ⟨hp_prime, y, hpy⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N₀ y
    have hxN₀ : x ∉ N₀ := by
      intro hx
      have hy0 : N₀.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N₀).mpr hx
      apply hp_prime.ne_top
      rw [hpy, hy0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
    let N₁ : Submodule R M := N₀ ⊔ Submodule.span R {x}
    have hlt : N₀ < N₁ := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have : x ∈ N₁ := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
      rw [← heq] at this
      exact hxN₀ this
    let K : Submodule R N₁ := N₀.comap N₁.subtype
    let eK : K ≃ₗ[R] N₀ :=
      LinearEquiv.ofLinear
        { toFun := fun z => ⟨z.1.1, z.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        { toFun := fun z => ⟨⟨z.1, Submodule.mem_sup_left z.2⟩, z.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (by ext; rfl) (by ext; rfl)
    let φ : R →ₗ[R] N₁ ⧸ K :=
      { toFun := fun r =>
          K.mkQ ⟨r • x, Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)⟩
        map_add' := fun r₁ r₂ => by
          rw [← map_add]; exact congrArg K.mkQ (Subtype.ext (add_smul r₁ r₂ x))
        map_smul' := fun r₁ r₂ => by
          simp only [RingHom.id_apply, smul_eq_mul, ← map_smul]
          exact congrArg K.mkQ (Subtype.ext (mul_smul r₁ r₂ x)) }
    have hφ_surj : Function.Surjective φ := by
      intro z
      obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective K z
      rw [Submodule.mem_sup] at hw
      obtain ⟨n₀, hn₀, v, hv, rfl⟩ := hw
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨r, rfl⟩ := hv
      refine ⟨r, ?_⟩
      change K.mkQ ⟨r • x, _⟩ = K.mkQ ⟨n₀ + r • x, _⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change (r • x - (n₀ + r • x)) ∈ N₀
      have : r • x - (n₀ + r • x) = -n₀ := by abel
      rw [this]
      exact N₀.neg_mem hn₀
    have hφ_ker : LinearMap.ker φ = p := by
      ext r
      rw [LinearMap.mem_ker, hpy, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      change K.mkQ ⟨r • x, _⟩ = 0 ↔ r • N₀.mkQ x = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← map_smul,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    let eQ : (R ⧸ p) ≃ₗ[R] (N₁ ⧸ K) :=
      (Submodule.quotEquivOfEq p (LinearMap.ker φ) hφ_ker.symm).trans
        (φ.quotKerEquivOfSurjective hφ_surj)
    have hN₁_fin : N₁ ∈ S := by
      change (associatedPrimes R N₁).Finite
      refine Set.Finite.subset ?_ (associatedPrimes_shortExact K)
      rw [LinearEquiv.AssociatedPrimes.eq eK, ← LinearEquiv.AssociatedPrimes.eq eQ]
      exact Set.Finite.union hN₀ (Set.Finite.subset (Set.finite_singleton p)
        (associatedPrimes_quot_prime_subset p hp_prime))
    exact hmax N₁ hN₁_fin hlt

private lemma depth_zero_at_associatedPrime {R : Type} [CommRing R]
    {p : Ideal R} (hp : p ∈ associatedPrimes R R) :
    haveI : p.IsPrime := hp.1
    ∃ a : Localization.AtPrime p, a ≠ 0 ∧
      ∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p), x * a = 0 := by
  haveI : p.IsPrime := hp.1
  obtain ⟨_, c, hcp⟩ := hp
  let Rp := Localization.AtPrime p
  refine ⟨algebraMap R Rp c, ?_, ?_⟩
  · intro h0
    rw [IsLocalization.map_eq_zero_iff p.primeCompl] at h0
    obtain ⟨s, hs⟩ := h0
    have hsp : s.1 ∈ p := by
      rw [SetLike.ext_iff.mp hcp s.1, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      exact hs
    exact s.2 hsp
  · intro x hx
    obtain ⟨r, s, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    have hrp : r ∈ p := (IsLocalization.AtPrime.mk'_mem_maximal_iff Rp p r s).mp hx
    have hrc : r * c = 0 := by
      rw [SetLike.ext_iff.mp hcp r, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        smul_eq_mul] at hrp
      exact hrp
    rw [← IsLocalization.mk'_one (M := p.primeCompl) Rp c,
      ← IsLocalization.mk'_mul, hrc, IsLocalization.mk'_zero]

private noncomputable def localizedIdealToRing {R : Type} [CommRing R]
    (I : Ideal R) (p : Ideal R) [p.IsPrime] :
    LocalizedModule p.primeCompl I →ₗ[Localization.AtPrime p] Localization.AtPrime p :=
  let Rp := Localization.AtPrime p
  { toFun := fun x => LocalizedModule.liftOn x
      (fun q : I × p.primeCompl => IsLocalization.mk' Rp q.1.1 q.2) (by
        rintro ⟨⟨y₁, hy₁⟩, s₁⟩ ⟨⟨y₂, hy₂⟩, s₂⟩ ⟨u, hu⟩
        rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists p.primeCompl Rp]
        have h1 : u.1 * (s₂.1 * y₁) = u.1 * (s₁.1 * y₂) := congrArg Subtype.val hu
        refine ⟨u, ?_⟩
        change u.1 * (s₂.1 * y₁) = u.1 * (s₁.1 * y₂)
        exact h1)
    map_add' := fun a b => by
      refine LocalizedModule.induction_on₂ (fun y₁ y₂ s₁ s₂ => ?_) a b
      dsimp only
      rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
        LocalizedModule.liftOn_mk]
      change IsLocalization.mk' Rp (s₂.1 * y₁.1 + s₁.1 * y₂.1) (s₁ * s₂) =
        IsLocalization.mk' Rp y₁.1 s₁ + IsLocalization.mk' Rp y₂.1 s₂
      rw [show (s₂.1 * y₁.1 + s₁.1 * y₂.1 : R) = y₁.1 * s₂.1 + y₂.1 * s₁.1 by ring,
        IsLocalization.mk'_add]
    map_smul' := fun r a => by
      refine Localization.induction_on r (fun q => ?_)
      rcases q with ⟨t, s₁⟩
      refine LocalizedModule.induction_on (fun y s₂ => ?_) a
      dsimp only [RingHom.id_apply, smul_eq_mul]
      rw [LocalizedModule.mk_smul_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]
      change IsLocalization.mk' Rp (t * y.1) (s₁ * s₂) =
        Localization.mk t s₁ * IsLocalization.mk' Rp y.1 s₂
      rw [← Localization.mk_eq_mk'_apply, ← Localization.mk_eq_mk'_apply, Localization.mk_mul] }

private lemma localizedIdealToRing_mk {R : Type} [CommRing R]
    (I : Ideal R) (p : Ideal R) [p.IsPrime] (y : I) (s : p.primeCompl) :
    localizedIdealToRing I p (LocalizedModule.mk y s) =
      IsLocalization.mk' (Localization.AtPrime p) y.1 s := by
  dsimp only [localizedIdealToRing, LinearMap.coe_mk, AddHom.coe_mk]
  exact LocalizedModule.liftOn_mk _ y s

private lemma localizedIdealToRing_injective {R : Type} [CommRing R]
    (I : Ideal R) (p : Ideal R) [p.IsPrime] :
    Function.Injective (localizedIdealToRing I p) := by
  intro a b hab
  refine LocalizedModule.induction_on₂ (fun y₁ y₂ s₁ s₂ h => ?_) a b hab
  rw [localizedIdealToRing_mk, localizedIdealToRing_mk, IsLocalization.mk'_eq_iff_eq,
    IsLocalization.eq_iff_exists p.primeCompl (Localization.AtPrime p)] at h
  obtain ⟨u, hu⟩ := h
  rw [LocalizedModule.mk_eq]
  refine ⟨u, Subtype.ext ?_⟩
  change u.1 * (s₂.1 * y₁.1) = u.1 * (s₁.1 * y₂.1)
  have hu' : u.1 * (s₂.1 * y₁.1) = u.1 * (s₁.1 * y₂.1) := by linear_combination hu
  exact hu'

private lemma localized_ideal_free_rank_le_one {R : Type} [CommRing R]
    (I : Ideal R) (p : Ideal R) [p.IsPrime] {r : ℕ}
    (e : LocalizedModule p.primeCompl I ≃ₗ[Localization.AtPrime p] (Fin r → Localization.AtPrime p)) :
    r ≤ 1 := by
  by_contra hr
  push_neg at hr
  let Rp := Localization.AtPrime p
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let u := e.symm (Pi.single i₀ (1 : Rp))
  let v := e.symm (Pi.single i₁ (1 : Rp))
  let j := localizedIdealToRing I p
  have hrel : j v • u - j u • v = 0 := by
    apply localizedIdealToRing_injective I p
    rw [map_sub, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have h1 : e (j v • u - j u • v) = 0 := by rw [hrel, map_zero]
  rw [map_sub, map_smul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
  have h2 := congrFun h1 i₀
  simp [i₀, i₁] at h2
  have hv0 : v = 0 := localizedIdealToRing_injective I p (by rw [h2, map_zero])
  have h3 := congrFun (congrArg e hv0) i₁
  simp [v, i₁] at h3

private lemma not_le_of_mem_associatedPrimes {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI0 : I ≠ ⊥) {n : ℕ} {chi : ℤ}
    (hres : HasFinFreeRes R I n chi) :
    ∀ p ∈ associatedPrimes R R, ¬ (I ≤ p) := by
  have hfree_at : ∀ (p : Ideal R) (hp : p ∈ associatedPrimes R R),
      haveI : p.IsPrime := hp.1
      ∃ r : ℕ, (chi = (r : ℤ)) ∧
        Nonempty (LocalizedModule p.primeCompl I ≃ₗ[Localization.AtPrime p]
          (Fin r → Localization.AtPrime p)) := by
    intro p hp
    haveI : p.IsPrime := hp.1
    let Rp := Localization.AtPrime p
    let Ip := LocalizedModule p.primeCompl I
    haveI : IsNoetherianRing Rp := IsLocalization.isNoetherianRing p.primeCompl Rp inferInstance
    have hloc : HasFinFreeRes Rp Ip n chi := hasFinFreeRes_localize p.primeCompl hres
    haveI : Module.Finite Rp Ip := module_finite_of_hasFinFreeRes hloc
    have hpd : HasProjectiveDimensionLE (ModuleCat.of Rp Ip) n :=
      hasProjectiveDimensionLE_of_hasFinFreeRes hloc
    have hmin : HasMinFreeRes Rp Ip n := hasMinFreeRes_of_hasProjectiveDimensionLE Rp n Ip hpd
    obtain ⟨r, ⟨er⟩⟩ := depth_zero_free (depth_zero_at_associatedPrime hp) hmin
    exact ⟨r, euler_unique hloc r ⟨er⟩, ⟨er⟩⟩
  have hchi1 : chi = 1 := by
    haveI : Nontrivial I := by
      have hne : ∃ x ∈ I, x ≠ (0 : R) := by
        by_contra h
        push_neg at h
        exact hI0 (eq_bot_iff.mpr h)
      obtain ⟨x, hxI, hx0⟩ := hne
      exact ⟨⟨x, hxI⟩, 0, fun heq => hx0 (congrArg Subtype.val heq)⟩
    obtain ⟨q, hqI⟩ := associatedPrimes.nonempty R I
    have hqR : q ∈ associatedPrimes R R :=
      associatedPrimes.subset_of_injective I.subtype Subtype.val_injective hqI
    haveI : q.IsPrime := hqR.1
    obtain ⟨r, hchir, ⟨er⟩⟩ := hfree_at q hqR
    have hrle : r ≤ 1 := localized_ideal_free_rank_le_one I q er
    have hrne0 : r ≠ 0 := by
      intro hr0
      subst hr0
      obtain ⟨_, b, hbq⟩ := hqI
      have hsub : Subsingleton (LocalizedModule q.primeCompl I) := er.toEquiv.subsingleton
      have hb0 : LocalizedModule.mk b (1 : q.primeCompl) = 0 := Subsingleton.elim _ _
      rw [← LocalizedModule.zero_mk (1 : q.primeCompl), LocalizedModule.mk_eq] at hb0
      obtain ⟨u, hu⟩ := hb0
      simp only [one_smul, smul_zero] at hu
      have huq : u.1 ∈ q := by
        rw [SetLike.ext_iff.mp hbq u.1, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact hu
      exact u.2 huq
    have hr1 : r = 1 := by omega
    rw [hchir, hr1]; rfl
  intro p hp hIp
  haveI : p.IsPrime := hp.1
  let Rp := Localization.AtPrime p
  obtain ⟨r, hchir, ⟨er⟩⟩ := hfree_at p hp
  have hr1 : r = 1 := by omega
  subst hr1
  obtain ⟨a, ha0, hax⟩ := depth_zero_at_associatedPrime hp
  let u := er.symm (fun _ => (1 : Rp))
  have hau : a • u ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg er h0) ⟨0, by omega⟩
    simp [u] at h1
    exact ha0 h1
  have hju : localizedIdealToRing I p u ∉ IsLocalRing.maximalIdeal Rp := by
    intro hmem
    apply hau
    apply localizedIdealToRing_injective I p
    rw [map_smul, map_zero, smul_eq_mul, mul_comm, hax _ hmem]
  refine LocalizedModule.induction_on (fun y s h => ?_) u hju
  rw [localizedIdealToRing_mk] at h
  exact h ((IsLocalization.AtPrime.mk'_mem_maximal_iff Rp p y.1 s).mpr (hIp y.2))

private lemma exists_regular_not_mem_max_smul {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤)
    {n : ℕ} {chi : ℤ} (hres : HasFinFreeRes R I n chi) :
    ∃ x ∈ I, x ∉ IsLocalRing.maximalIdeal R • I ∧ IsSMulRegular R x := by
  classical
  have hnotle : ∀ p ∈ associatedPrimes R R, ¬ (I ≤ p) :=
    not_le_of_mem_associatedPrimes I hI0 hres
  let S : Finset (Ideal R) := (associatedPrimes_finite R R).toFinset
  have hS_mem : ∀ p, p ∈ S ↔ p ∈ associatedPrimes R R := by
    intro p; simp [S]
  let T : Finset (Ideal R) := S.filter (fun p => ∀ q ∈ S, p ≤ q → p = q)
  have hT_max : ∀ p ∈ S, ∃ q ∈ T, p ≤ q := by
    intro p hp
    let U : Finset (Ideal R) := S.filter (fun q => p ≤ q)
    have hUne : U.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, le_refl p⟩⟩
    obtain ⟨q, hqU, hqmax⟩ := Finset.exists_maximal U hUne
    refine ⟨q, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqU).1, fun r hr hqr => ?_⟩,
      (Finset.mem_filter.mp hqU).2⟩
    have hrU : r ∈ U := Finset.mem_filter.mpr ⟨hr, (Finset.mem_filter.mp hqU).2.trans hqr⟩
    by_contra hne
    exact hqmax r hrU (lt_of_le_of_ne hqr hne)
  have ha_ex : ∃ a ∈ I, a ∉ IsLocalRing.maximalIdeal R • I := by
    by_contra h
    push_neg at h
    have hle : I ≤ IsLocalRing.maximalIdeal R • I := h
    have hfg : I.FG := IsNoetherian.noetherian I
    exact hI0 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I hfg hle
      (IsLocalRing.maximalIdeal_le_jacobson ⊥))
  obtain ⟨a, haI, ha_not_mI⟩ := ha_ex
  let T₁ := T.filter (fun p => a ∈ p)
  let T₂ := T.filter (fun p => a ∉ p)
  let J : Ideal R := (IsLocalRing.maximalIdeal R * I) * ∏ q ∈ T₂, q
  have hJ_mI : J ≤ IsLocalRing.maximalIdeal R • I := by
    rw [smul_eq_mul]
    exact Ideal.mul_le_right
  have hJ_T₂ : ∀ q ∈ T₂, J ≤ q := by
    intro q hq
    refine le_trans Ideal.mul_le_left ?_
    exact le_trans Ideal.prod_le_inf (Finset.inf_le hq)
  have hJ_not_T₁ : ∀ p ∈ T₁, ¬ (J ≤ p) := by
    intro p hpT₁ hJp
    have hpT : p ∈ T := (Finset.mem_filter.mp hpT₁).1
    have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
    have hpAss : p ∈ associatedPrimes R R := (hS_mem p).mp hpS
    have hpPrime : p.IsPrime := hpAss.1
    rw [hpPrime.mul_le] at hJp
    rcases hJp with hmI | hprod
    · rw [hpPrime.mul_le] at hmI
      rcases hmI with hm | hI
      · exact hnotle p hpAss ((IsLocalRing.le_maximalIdeal hItop).trans hm)
      · exact hnotle p hpAss hI
    · have hex_prod : ∀ (s : Finset (Ideal R)), (∏ q ∈ s, q) ≤ p → ∃ q ∈ s, q ≤ p := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro h1
          simp only [Finset.prod_empty, Ideal.one_eq_top] at h1
          exact False.elim (hpPrime.ne_top (top_unique h1))
        | @insert q s hqs ih =>
          intro h1
          rw [Finset.prod_insert hqs, hpPrime.mul_le] at h1
          rcases h1 with hqp | hsp
          · exact ⟨q, Finset.mem_insert_self q s, hqp⟩
          · obtain ⟨q', hq's, hq'p⟩ := ih hsp
            exact ⟨q', Finset.mem_insert_of_mem hq's, hq'p⟩
      obtain ⟨q, hqT₂, hqp⟩ := hex_prod T₂ hprod
      have hqT : q ∈ T := (Finset.mem_filter.mp hqT₂).1
      have hqp_eq : q = p := (Finset.mem_filter.mp hqT).2 p hpS hqp
      subst hqp_eq
      exact (Finset.mem_filter.mp hqT₂).2 (Finset.mem_filter.mp hpT₁).2
  have hb_ex : ∃ b ∈ J, ∀ p ∈ T₁, b ∉ p := by
    by_contra h
    push_neg at h
    have hsub : (J : Set R) ⊆ ⋃ p ∈ T₁, (p : Set R) := by
      intro b hb
      obtain ⟨p, hp, hbp⟩ := h b hb
      exact Set.mem_biUnion hp hbp
    obtain ⟨p, hpT₁, hJp⟩ := (Ideal.subset_union_prime (f := id) (⊥ : Ideal R) (⊥ : Ideal R)
      (fun p hp _ _ => ((hS_mem p).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)).mp hsub
    exact hJ_not_T₁ p hpT₁ hJp
  obtain ⟨b, hbJ, hbT₁⟩ := hb_ex
  refine ⟨a + b, I.add_mem haI (Submodule.smul_le_right (hJ_mI hbJ)), ?_, ?_⟩
  · intro hab
    have : a = (a + b) - b := by ring
    rw [this] at ha_not_mI
    exact ha_not_mI ((IsLocalRing.maximalIdeal R • I).sub_mem hab (hJ_mI hbJ))
  · have hnotmem : a + b ∉ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
      intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨p, hpAss, habp⟩ := hmem
      obtain ⟨q, hqT, hpq⟩ := hT_max p ((hS_mem p).mpr hpAss)
      have habq : a + b ∈ q := hpq habp
      by_cases haq : a ∈ q
      · have hqT₁ : q ∈ T₁ := Finset.mem_filter.mpr ⟨hqT, haq⟩
        have hbq : b ∈ q := by
          have : b = (a + b) - a := by ring
          rw [this]; exact q.sub_mem habq haq
        exact hbT₁ q hqT₁ hbq
      · have hqT₂ : q ∈ T₂ := Finset.mem_filter.mpr ⟨hqT, haq⟩
        have hbq : b ∈ q := hJ_T₂ q hqT₂ hbJ
        have haq' : a ∈ q := by
          have : a = (a + b) - b := by ring
          rw [this]; exact q.sub_mem habq hbq
        exact haq haq'
    rw [biUnion_associatedPrimes_eq_compl_regular R R] at hnotmem
    exact Set.not_mem_compl_iff.mp hnotmem

end Block5

section Block6

private abbrev ModSpan {R : Type} [CommRing R] (x : R) (M : Type)
    [AddCommGroup M] [Module R M] : Type :=
  M ⧸ (Ideal.span {x} • (⊤ : Submodule R M))

private lemma mem_span_singleton_smul_top {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (x : R) (m : M) :
    m ∈ Ideal.span {x} • (⊤ : Submodule R M) ↔ ∃ u : M, x • u = m := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr u _
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      exact ⟨c • u, by rw [smul_smul]⟩
    · rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
      exact ⟨u₁ + u₂, smul_add x u₁ u₂⟩
  · rintro ⟨u, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

private lemma hasFinFreeRes_mod_regular {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (x : R) (hxR : IsSMulRegular R x)
    {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) :
    IsSMulRegular M x →
      HasFinFreeRes (R ⧸ Ideal.span {x}) (ModSpan x M) n chi := by
  let Rbar := R ⧸ Ideal.span {x}
  let mkx := Ideal.Quotient.mk (Ideal.span {x})
  induction h with
  | base M m e =>
    intro _
    let φ : M →ₗ[R] (Fin m → Rbar) :=
      { toFun := fun v i => mkx (e v i)
        map_add' := fun v w => by ext i; simp
        map_smul' := fun r v => by ext i; simp [mkx]; rfl }
    have hker : Ideal.span {x} • (⊤ : Submodule R M) ≤ LinearMap.ker φ := by
      intro v hv
      rw [mem_span_singleton_smul_top] at hv
      obtain ⟨u, rfl⟩ := hv
      rw [LinearMap.mem_ker]
      ext i
      change mkx (e (x • u) i) = 0
      rw [map_smul, Pi.smul_apply, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let ψR : ModSpan x M →ₗ[R] (Fin m → Rbar) := Submodule.liftQ _ φ hker
    let ψ : ModSpan x M →ₗ[Rbar] (Fin m → Rbar) := linearMapExtendQuot (Ideal.span {x}) ψR
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro z₁ z₂ h12
        obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
        obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
        rw [Submodule.Quotient.eq, mem_span_singleton_smul_top]
        have hdiff : ∀ i : Fin m, ∃ c : R, e (v₁ - v₂) i = x * c := by
          intro i
          have hi : mkx (e v₁ i) = mkx (e v₂ i) := congrFun h12 i
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hi
          obtain ⟨c, hc⟩ := hi
          exact ⟨c, by rw [map_sub, Pi.sub_apply, hc]⟩
        choose c hc using hdiff
        refine ⟨e.symm c, ?_⟩
        apply e.injective
        ext i
        rw [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, hc i]
      · intro y
        have hlift : ∀ i : Fin m, ∃ c : R, mkx c = y i :=
          fun i => Ideal.Quotient.mk_surjective (y i)
        choose c hc using hlift
        refine ⟨Submodule.Quotient.mk (e.symm c), ?_⟩
        ext i
        change mkx (e (e.symm c) i) = y i
        rw [LinearEquiv.apply_symm_apply, hc i]
    exact HasFinFreeRes.base _ m (LinearEquiv.ofBijective ψ hψ_bij)
  | step M n chi m f hf hk ih =>
    intro hxM
    have hxF : IsSMulRegular (Fin m → R) x := by
      intro u v huv
      ext i
      exact hxR (congrFun huv i)
    have hxK : IsSMulRegular (LinearMap.ker f) x :=
      IsSMulRegular.submodule (LinearMap.ker f) x hxF
    have ihK : HasFinFreeRes Rbar (ModSpan x (LinearMap.ker f)) n chi := ih hxK
    let φF : (Fin m → R) →ₗ[R] (Fin m → Rbar) :=
      { toFun := fun u i => mkx (u i)
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; rfl }
    have hkerF : Ideal.span {x} • (⊤ : Submodule R (Fin m → R)) ≤ LinearMap.ker φF := by
      intro u hu
      rw [mem_span_singleton_smul_top] at hu
      obtain ⟨w, rfl⟩ := hu
      rw [LinearMap.mem_ker]; ext i
      change mkx (x * w i) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    let ψFR : ModSpan x (Fin m → R) →ₗ[R] (Fin m → Rbar) := Submodule.liftQ _ φF hkerF
    let ψF : ModSpan x (Fin m → R) →ₗ[Rbar] (Fin m → Rbar) :=
      linearMapExtendQuot (Ideal.span {x}) ψFR
    have hψF_bij : Function.Bijective ψF := by
      constructor
      · intro z₁ z₂ h12
        obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
        obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
        rw [Submodule.Quotient.eq, mem_span_singleton_smul_top]
        have hdiff : ∀ i, ∃ c : R, u₁ i - u₂ i = x * c := fun i =>
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun h12 i))
        choose c hc using hdiff
        exact ⟨c, by ext i; exact (hc i).symm⟩
      · intro y
        choose c hc using fun i => Ideal.Quotient.mk_surjective (y i)
        exact ⟨Submodule.Quotient.mk c, by ext i; exact hc i⟩
    let eF : ModSpan x (Fin m → R) ≃ₗ[Rbar] (Fin m → Rbar) := LinearEquiv.ofBijective ψF hψF_bij
    let fbarR : ModSpan x (Fin m → R) →ₗ[R] ModSpan x M :=
      Submodule.mapQ _ _ f (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top)
    let fbar : ModSpan x (Fin m → R) →ₗ[Rbar] ModSpan x M :=
      linearMapExtendQuot (Ideal.span {x}) fbarR
    let g : (Fin m → Rbar) →ₗ[Rbar] ModSpan x M := fbar.comp eF.symm.toLinearMap
    have hg : Function.Surjective g := by
      intro z
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨u, rfl⟩ := hf v
      exact ⟨eF (Submodule.Quotient.mk u), by simp [g, fbar, linearMapExtendQuot, fbarR]⟩
    let ιbarR : ModSpan x (LinearMap.ker f) →ₗ[R] ModSpan x (Fin m → R) :=
      Submodule.mapQ _ _ (LinearMap.ker f).subtype (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top)
    let ιbar : ModSpan x (LinearMap.ker f) →ₗ[Rbar] ModSpan x (Fin m → R) :=
      linearMapExtendQuot (Ideal.span {x}) ιbarR
    have hιbar_inj : Function.Injective ιbar := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change Submodule.Quotient.mk k.1 = (0 : ModSpan x (Fin m → R)) at hz
      rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top] at hz
      obtain ⟨u, hu⟩ := hz
      have hfu : f u = 0 := by
        apply hxM
        change x • f u = x • (0 : M)
        rw [smul_zero, ← map_smul, hu]
        exact k.2
      rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top]
      exact ⟨⟨u, hfu⟩, Subtype.ext hu⟩
    have hrange_eq : LinearMap.range (eF.toLinearMap.comp ιbar) = LinearMap.ker g := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, g,
        LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨z, rfl⟩
        rw [LinearEquiv.symm_apply_apply]
        obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change Submodule.Quotient.mk (f k.1) = (0 : ModSpan x M)
        rw [LinearMap.mem_ker.mp k.2, Submodule.Quotient.mk_zero]
      · intro hy
        obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (eF.symm y)
        rw [← hu] at hy
        change Submodule.Quotient.mk (f u) = (0 : ModSpan x M) at hy
        rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top] at hy
        obtain ⟨w, hw⟩ := hy
        obtain ⟨v, rfl⟩ := hf w
        have hmem : u - x • v ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub, map_smul, hw, sub_self]
        refine ⟨Submodule.Quotient.mk ⟨u - x • v, hmem⟩, ?_⟩
        apply eF.symm.injective
        rw [LinearEquiv.symm_apply_apply, ← hu]
        change Submodule.Quotient.mk (u - x • v) = (Submodule.Quotient.mk u : ModSpan x (Fin m → R))
        rw [Submodule.Quotient.eq, mem_span_singleton_smul_top]
        exact ⟨-v, by rw [smul_neg]; abel⟩
    let φK : ModSpan x (LinearMap.ker f) →ₗ[Rbar] LinearMap.ker g :=
      (eF.toLinearMap.comp ιbar).codRestrict (LinearMap.ker g) (fun z => by
        rw [← hrange_eq]; exact LinearMap.mem_range_self _ z)
    have hφK_bij : Function.Bijective φK := by
      constructor
      · intro z₁ z₂ h12
        have h12' : eF (ιbar z₁) = eF (ιbar z₂) := by
          simpa [φK] using congrArg Subtype.val h12
        exact hιbar_inj (eF.injective h12')
      · rintro ⟨y, hy⟩
        rw [← hrange_eq] at hy
        obtain ⟨z, hz⟩ := hy
        exact ⟨z, Subtype.ext hz⟩
    let ek : LinearMap.ker g ≃ₗ[Rbar] ModSpan x (LinearMap.ker f) :=
      (LinearEquiv.ofBijective φK hφK_bij).symm
    exact HasFinFreeRes.step _ n chi m g hg (hasFinFreeRes_of_equiv ihK ek)

end Block6

section Block7

private lemma exists_cotangent_unit_proj {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (hItop : I ≠ ⊤) (k : ℕ)
    (hfree : Module.Free (R ⧸ I) I.Cotangent)
    (hrank : Module.finrank (R ⧸ I) I.Cotangent = k + 1)
    (x : R) (hxI : x ∈ I) (hx_not_mI : x ∉ IsLocalRing.maximalIdeal R • I) :
    ∃ (b : Basis (Fin (k + 1)) (R ⧸ I) I.Cotangent) (i₀ : Fin (k + 1))
      (u₀ : (R ⧸ I)ˣ), b.repr (I.toCotangent ⟨x, hxI⟩) i₀ = (u₀ : R ⧸ I) := by
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial hItop
  haveI : Module.Finite R I := inferInstance
  haveI : Module.Finite R I.Cotangent :=
    Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
  haveI : Module.Finite (R ⧸ I) I.Cotangent :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ I) _
  let b : Basis (Fin (k + 1)) (R ⧸ I) I.Cotangent :=
    Module.finBasisOfFinrankEq (R ⧸ I) I.Cotangent hrank
  let v : I.Cotangent := I.toCotangent ⟨x, hxI⟩
  have hunit_ex : ∃ i₀ : Fin (k + 1), IsUnit (b.repr v i₀) := by
    by_contra hnu
    push_neg at hnu
    have hlift_c : ∀ i : Fin (k + 1), ∃ r : R, Ideal.Quotient.mk I r = b.repr v i :=
      fun i => Ideal.Quotient.mk_surjective _
    choose c hc using hlift_c
    have hcm : ∀ i : Fin (k + 1), c i ∈ IsLocalRing.maximalIdeal R := by
      intro i hu
      apply hnu i
      rw [← hc i]
      exact hu.map (Ideal.Quotient.mk I)
    have hlift_b : ∀ i : Fin (k + 1), ∃ y : I, I.toCotangent y = b i :=
      fun i => I.toCotangent_surjective _
    choose y hy using hlift_b
    let s : I := ∑ i : Fin (k + 1), c i • y i
    have hs_cot : I.toCotangent s = v := by
      rw [map_sum, ← b.sum_repr v]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hy i, ← hc i]
      exact (algebraMap_smul (R ⧸ I) (c i) (b i)).symm
    have hdiff : x - s.1 ∈ I ^ 2 := by
      have h0 : I.toCotangent (⟨x, hxI⟩ - s) = 0 := by rw [map_sub, hs_cot, sub_self]
      exact (I.toCotangent_eq_zero _).mp h0
    have hdiff_mI : x - s.1 ∈ IsLocalRing.maximalIdeal R • I := by
      have hle : I ^ 2 ≤ IsLocalRing.maximalIdeal R • I := by
        rw [pow_two, ← Ideal.smul_eq_mul]
        exact Submodule.smul_mono_left (IsLocalRing.le_maximalIdeal hItop)
      exact hle hdiff
    have hs_mI : s.1 ∈ IsLocalRing.maximalIdeal R • I := by
      have hval : s.1 = ∑ i : Fin (k + 1), c i • (y i).1 := by
        simp [s]
      rw [hval]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hcm i) (y i).2
    have hx_mI : x ∈ IsLocalRing.maximalIdeal R • I := by
      have : x = (x - s.1) + s.1 := by ring
      rw [this]
      exact (IsLocalRing.maximalIdeal R • I).add_mem hdiff_mI hs_mI
    exact hx_not_mI hx_mI
  obtain ⟨i₀, hu₀⟩ := hunit_ex
  exact ⟨b, i₀, hu₀.unit, hu₀.unit_spec.symm⟩

private lemma step_mod_regular_cotangent {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hItop : I ≠ ⊤) (k : ℕ)
    (x : R) (hxI : x ∈ I)
    (b : Basis (Fin (k + 1)) (R ⧸ I) I.Cotangent) (i₀ : Fin (k + 1))
    (u₀ : (R ⧸ I)ˣ) (hu₀ : b.repr (I.toCotangent ⟨x, hxI⟩) i₀ = (u₀ : R ⧸ I)) :
    let Rbar := R ⧸ Ideal.span {x}
    let mkx := Ideal.Quotient.mk (Ideal.span {x})
    let Ibar := I.map mkx
    Ibar ≠ ⊤ ∧
      Module.Free (Rbar ⧸ Ibar) Ibar.Cotangent ∧
      Module.finrank (Rbar ⧸ Ibar) Ibar.Cotangent = k := by
  intro Rbar mkx Ibar
  have hsp_le : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hxI
  have hIbar_ne_top : Ibar ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Ibar.comap mkx := by rw [htop]; trivial
    rw [Ideal.comap_map_of_surjective mkx Ideal.Quotient.mk_surjective] at h1
    have hker : Ideal.comap mkx ⊥ = Ideal.span {x} := Ideal.mk_ker
    rw [hker, sup_eq_left.mpr hsp_le] at h1
    exact hItop ((Ideal.eq_top_iff_one I).mpr h1)
  haveI : Nontrivial (Rbar ⧸ Ibar) := Ideal.Quotient.nontrivial hIbar_ne_top
  let v : I.Cotangent := I.toCotangent ⟨x, hxI⟩
  let u₀inv : R ⧸ I := ↑(u₀⁻¹)
  let π : I.Cotangent →ₗ[R ⧸ I] (R ⧸ I) :=
    u₀inv • ((Finsupp.lapply i₀).comp b.repr.toLinearMap)
  let eQ : (Rbar ⧸ Ibar) ≃+* (R ⧸ I) :=
    (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {x}) I).trans
      (Ideal.quotEquivOfEq (sup_eq_right.mpr hsp_le))
  have heQ_mk : ∀ r : R, eQ (Ideal.Quotient.mk Ibar (mkx r)) = Ideal.Quotient.mk I r := fun _ => rfl
  let φ : I.Cotangent →ₗ[R] Ibar.Cotangent :=
    Ideal.mapCotangent I Ibar (Ideal.Quotient.mkₐ R (Ideal.span {x}))
      (fun a ha => Ideal.mem_map_of_mem mkx ha)
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨a, ha⟩, rfl⟩ := Ibar.toCotangent_surjective z
    dsimp only [Ibar] at ha
    rw [Ideal.map_eq_submodule_map] at ha
    obtain ⟨r, hrI, rfl⟩ := ha
    exact ⟨I.toCotangent ⟨r, hrI⟩, rfl⟩
  have hφv : φ v = 0 := by
    change Ibar.toCotangent ⟨mkx x, _⟩ = 0
    have h0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [show (⟨mkx x, Ideal.mem_map_of_mem mkx hxI⟩ : Ibar) = 0 from Subtype.ext h0, map_zero]
  have hφ_ker : ∀ w : I.Cotangent, φ w = 0 → ∃ t : R ⧸ I, w = t • v := by
    intro w hw
    obtain ⟨⟨a, ha⟩, rfl⟩ := I.toCotangent_surjective w
    change Ibar.toCotangent ⟨mkx a, _⟩ = 0 at hw
    rw [Ibar.toCotangent_eq_zero] at hw
    dsimp only [Ibar] at hw
    rw [← Ideal.map_pow, Ideal.map_eq_submodule_map] at hw
    obtain ⟨b', hbI2, hba⟩ := hw
    have hab : a - b' ∈ Ideal.span {x} := Ideal.Quotient.eq.mp hba.symm
    rw [Ideal.mem_span_singleton] at hab
    obtain ⟨r, hr⟩ := hab
    refine ⟨Ideal.Quotient.mk I r, ?_⟩
    have h1 : (Ideal.Quotient.mk I r) • v = I.toCotangent ⟨r * x, I.mul_mem_left r hxI⟩ := by
      change algebraMap R (R ⧸ I) r • v = _
      rw [algebraMap_smul (R ⧸ I) r v, ← map_smul]
      rfl
    rw [h1, I.toCotangent_eq]
    have hsub : a - r * x = b' := by linear_combination hr
    change a - r * x ∈ I ^ 2
    rw [hsub]; exact hbI2
  have hφ_smul : ∀ (c : Rbar ⧸ Ibar) (w : I.Cotangent), φ (eQ c • w) = c • φ w := by
    intro c w
    obtain ⟨cbar, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective cbar
    rw [heQ_mk r]
    change φ (algebraMap R (R ⧸ I) r • w) = algebraMap Rbar (Rbar ⧸ Ibar) (mkx r) • φ w
    rw [algebraMap_smul (R ⧸ I) r w, map_smul, algebraMap_smul (Rbar ⧸ Ibar) (mkx r) (φ w)]
    rfl
  let w : Fin k → Ibar.Cotangent := fun j => φ (b (i₀.succAbove j))
  have hw_li : LinearIndependent (Rbar ⧸ Ibar) w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hsum0 : φ (∑ l : Fin k, eQ (g l) • b (i₀.succAbove l)) = 0 := by
      rw [map_sum]
      calc ∑ l : Fin k, φ (eQ (g l) • b (i₀.succAbove l))
          = ∑ l : Fin k, g l • φ (b (i₀.succAbove l)) :=
            Finset.sum_congr rfl fun l _ => hφ_smul (g l) _
        _ = 0 := hg
    obtain ⟨t, ht⟩ := hφ_ker _ hsum0
    have hi0 := congrArg (fun z => b.repr z i₀) ht
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at hi0
    have hlhs : ∑ l : Fin k, eQ (g l) * (if i₀.succAbove l = i₀ then (1 : R ⧸ I) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg (Fin.succAbove_ne i₀ l), mul_zero]
    rw [hlhs, hu₀] at hi0
    have ht0 : t = 0 := by
      have hmul : t * (u₀ : R ⧸ I) = 0 := hi0.symm
      calc t = t * ((u₀ : R ⧸ I) * u₀inv) := by simp [u₀inv]
        _ = (t * (u₀ : R ⧸ I)) * u₀inv := by ring
        _ = 0 * u₀inv := by rw [hmul]
        _ = 0 := zero_mul _
    rw [ht0, zero_smul] at ht
    have hcoeff := congrArg (fun z => b.repr z (i₀.succAbove j)) ht
    simp only [map_sum, map_smul, map_zero, Finsupp.coe_finset_sum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
      Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at hcoeff
    have hsingle :
        ∑ l : Fin k, eQ (g l) * (if i₀.succAbove l = i₀.succAbove j then (1 : R ⧸ I) else 0) =
          eQ (g j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        rw [if_neg (fun heq => hlj (Fin.succAbove_right_injective heq)), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsingle] at hcoeff
    exact eQ.injective (by rw [hcoeff, map_zero])
  have hw_span : Submodule.span (Rbar ⧸ Ibar) (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨y, rfl⟩ := hφ_surj z
    let y' : I.Cotangent := y - π y • v
    have hφy' : φ y' = φ y := by
      rw [map_sub]
      have h1 : φ (π y • v) = eQ.symm (π y) • φ v := by
        rw [← hφ_smul, RingEquiv.apply_symm_apply]
      rw [h1, hφv, smul_zero, sub_zero]
    have hy'i0 : b.repr y' i₀ = 0 := by
      simp only [y', map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, π, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply, v, hu₀]
      calc b.repr y i₀ - u₀inv * b.repr y i₀ * (u₀ : R ⧸ I)
          = b.repr y i₀ - b.repr y i₀ * ((u₀ : R ⧸ I) * u₀inv) := by ring
        _ = 0 := by simp [u₀inv]
    have hy'sum : y' = ∑ j : Fin k, b.repr y' (i₀.succAbove j) • b (i₀.succAbove j) := by
      conv_lhs => rw [← b.sum_repr y']
      rw [Fin.sum_univ_succAbove _ i₀, hy'i0, zero_smul, zero_add]
    rw [← hφy', hy'sum, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hsm : φ (b.repr y' (i₀.succAbove j) • b (i₀.succAbove j)) =
        eQ.symm (b.repr y' (i₀.succAbove j)) • w j := by
      rw [← hφ_smul, RingEquiv.apply_symm_apply]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  let bbar : Basis (Fin k) (Rbar ⧸ Ibar) Ibar.Cotangent := Basis.mk hw_li hw_span.ge
  exact ⟨hIbar_ne_top, Module.Free.of_basis bbar, by
    rw [Module.finrank_eq_card_basis bbar, Fintype.card_fin]⟩

private lemma step_mod_regular_pd {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) {n : ℕ} (hpd : HasProjectiveDimensionLE (ModuleCat.of R I) n)
    (x : R) (hxI : x ∈ I) (hxR : IsSMulRegular R x)
    (π : I.Cotangent →ₗ[R ⧸ I] (R ⧸ I)) (hπv : π (I.toCotangent ⟨x, hxI⟩) = 1) :
    let Rbar := R ⧸ Ideal.span {x}
    let mkx := Ideal.Quotient.mk (Ideal.span {x})
    let Ibar := I.map mkx
    HasProjectiveDimensionLE (ModuleCat.of Rbar Ibar) n := by
  intro Rbar mkx Ibar
  have hmin : HasMinFreeRes R I n := hasMinFreeRes_of_hasProjectiveDimensionLE R n I hpd
  obtain ⟨chi, hres⟩ := hasFinFreeRes_of_hasMinFreeRes hmin
  have hxI_reg : IsSMulRegular I x := IsSMulRegular.submodule I x hxR
  have hres_mod : HasFinFreeRes Rbar (ModSpan x I) n chi :=
    hasFinFreeRes_mod_regular x hxR hres hxI_reg
  have hpd_mod : HasProjectiveDimensionLE (ModuleCat.of Rbar (ModSpan x I)) n :=
    hasProjectiveDimensionLE_of_hasFinFreeRes hres_mod
  let pR : ModSpan x I →ₗ[R] Ibar :=
    Submodule.liftQ _
      { toFun := fun a => ⟨mkx a.1, Ideal.mem_map_of_mem mkx a.2⟩
        map_add' := fun a b => Subtype.ext (map_add mkx a.1 b.1)
        map_smul' := fun r a => Subtype.ext (by
          change mkx (r * a.1) = mkx r * mkx a.1
          exact map_mul mkx r a.1) }
      (by
        intro a ha
        rw [mem_span_singleton_smul_top] at ha
        obtain ⟨u, rfl⟩ := ha
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change mkx (x * u.1) = 0
        rw [map_mul]
        have hx0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [hx0, zero_mul])
  let p : ModSpan x I →ₗ[Rbar] Ibar := linearMapExtendQuot (Ideal.span {x}) pR
  have hp_surj : Function.Surjective p := by
    rintro ⟨y, hy⟩
    dsimp only [Ibar] at hy
    rw [Ideal.map_eq_submodule_map] at hy
    obtain ⟨r, hrI, rfl⟩ := hy
    exact ⟨Submodule.Quotient.mk ⟨r, hrI⟩, rfl⟩
  let q : ModSpan x I →ₗ[R] I.Cotangent :=
    Submodule.liftQ _ I.toCotangent (by
      intro a ha
      rw [mem_span_singleton_smul_top] at ha
      obtain ⟨u, rfl⟩ := ha
      rw [LinearMap.mem_ker, I.toCotangent_eq_zero, pow_two]
      exact Ideal.mul_mem_mul hxI u.2)
  let ψ0 : R →ₗ[R] ModSpan x I :=
    { toFun := fun r => Submodule.Quotient.mk (⟨r * x, I.mul_mem_left r hxI⟩ : I)
      map_add' := fun r₁ r₂ => by
        dsimp only
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (by change (r₁ + r₂) * x = r₁ * x + r₂ * x; ring))
      map_smul' := fun r₁ r₂ => by
        dsimp only
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (by change (r₁ * r₂) * x = r₁ * (r₂ * x); ring)) }
  let ψ : (R ⧸ I) →ₗ[R] ModSpan x I :=
    Submodule.liftQ I ψ0 (by
      intro r hrI
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨r * x, I.mul_mem_left r hxI⟩ : I) = (0 : ModSpan x I)
      rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top]
      exact ⟨⟨r, hrI⟩, Subtype.ext (mul_comm x r)⟩)
  let hR : ModSpan x I →ₗ[R] ModSpan x I :=
    LinearMap.id - ψ.comp ((π.restrictScalars R).comp q)
  let h : ModSpan x I →ₗ[Rbar] ModSpan x I := linearMapExtendQuot (Ideal.span {x}) hR
  have hker_le : LinearMap.ker p ≤ LinearMap.ker h := by
    intro z hz
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [LinearMap.mem_ker] at hz ⊢
    have ha0 : mkx a = 0 := congrArg Subtype.val hz
    have hax : a ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp ha0
    rw [Ideal.mem_span_singleton] at hax
    obtain ⟨r, hr⟩ := hax
    have haeq : (⟨a, ha⟩ : I) = r • (⟨x, hxI⟩ : I) :=
      Subtype.ext (by change a = r * x; rw [hr, mul_comm])
    have hπa : π (I.toCotangent ⟨a, ha⟩) = Ideal.Quotient.mk I r := by
      rw [haeq, map_smul, ← algebraMap_smul (R ⧸ I) r (I.toCotangent ⟨x, hxI⟩),
        map_smul, hπv, smul_eq_mul, mul_one]
      rfl
    have hha : h (Submodule.Quotient.mk ⟨a, ha⟩) =
        Submodule.Quotient.mk ⟨a, ha⟩ - ψ (π (I.toCotangent ⟨a, ha⟩)) := rfl
    rw [hha, hπa]
    change Submodule.Quotient.mk (⟨a, ha⟩ : I) -
      Submodule.Quotient.mk (⟨r * x, I.mul_mem_left r hxI⟩ : I) = 0
    rw [sub_eq_zero]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by change a = r * x; rw [hr, mul_comm]))
  let s : Ibar →ₗ[Rbar] ModSpan x I :=
    (Submodule.liftQ (LinearMap.ker p) h hker_le).comp
      (p.quotKerEquivOfSurjective hp_surj).symm.toLinearMap
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := hp_surj y
    have hinv : (p.quotKerEquivOfSurjective hp_surj).symm (p z) = Submodule.Quotient.mk z := by
      apply (p.quotKerEquivOfSurjective hp_surj).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have hsz : s (p z) = h z := by
      change Submodule.liftQ (LinearMap.ker p) h hker_le
        ((p.quotKerEquivOfSurjective hp_surj).symm (p z)) = h z
      rw [hinv]; rfl
    change p (s (p z)) = p z
    rw [hsz]
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hha : h (Submodule.Quotient.mk ⟨a, ha⟩) =
        Submodule.Quotient.mk ⟨a, ha⟩ - ψ (π (I.toCotangent ⟨a, ha⟩)) := rfl
    rw [hha, map_sub, sub_eq_self]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (π (I.toCotangent ⟨a, ha⟩))
    rw [← hr]
    apply Subtype.ext
    change mkx (r * x) = 0
    rw [map_mul]
    have hx0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hx0, mul_zero]
  let ret : Retract (ModuleCat.of Rbar Ibar) (ModuleCat.of Rbar (ModSpan x I)) :=
    { i := ModuleCat.ofHom s
      r := ModuleCat.ofHom p
      retract := ModuleCat.hom_ext hps }
  exact ret.hasProjectiveDimensionLT (n + 1)

end Block7

section Block8

open scoped Pointwise

private lemma backward_main :
    ∀ (r : ℕ) (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      (I : Ideal R), I ≠ ⊤ →
      Module.Free (R ⧸ I) I.Cotangent →
      Module.finrank (R ⧸ I) I.Cotangent = r →
      (∃ n, HasProjectiveDimensionLE (ModuleCat.of R I) n) →
      ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧ Ideal.ofList rs = I
  | 0, R, _, _, _, I, hItop, hfree, hrank, _ => by
    haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial hItop
    haveI : Module.Finite R I := inferInstance
    haveI : Module.Finite R I.Cotangent :=
      Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
    haveI : Module.Finite (R ⧸ I) I.Cotangent :=
      Module.Finite.of_restrictScalars_finite R (R ⧸ I) _
    let b0 : Basis (Fin 0) (R ⧸ I) I.Cotangent :=
      Module.finBasisOfFinrankEq (R ⧸ I) I.Cotangent hrank
    haveI : Subsingleton I.Cotangent := b0.equivFun.toEquiv.subsingleton
    have hidem : IsIdempotentElem I := I.cotangent_subsingleton_iff.mp inferInstance
    have hle : I ≤ IsLocalRing.maximalIdeal R • I := by
      calc I = I * I := hidem.symm
        _ = I • I := (Ideal.smul_eq_mul I I).symm
        _ ≤ IsLocalRing.maximalIdeal R • I :=
          Submodule.smul_mono_left (IsLocalRing.le_maximalIdeal hItop)
    have hIbot : I = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I (IsNoetherian.noetherian I) hle
        (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    refine ⟨[], ?_, by rw [Ideal.ofList_nil, hIbot]⟩
    refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil R R, ?_⟩
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    exact top_ne_bot
  | k + 1, R, _, _, _, I, hItop, hfree, hrank, ⟨n, hpd⟩ => by
    have hI0 : I ≠ ⊥ := by
      intro hbot
      subst hbot
      haveI : Nontrivial (R ⧸ (⊥ : Ideal R)) := Ideal.Quotient.nontrivial hItop
      haveI : Subsingleton (⊥ : Ideal R).Cotangent :=
        (⊥ : Ideal R).cotangent_subsingleton_iff.mpr (by simp [IsIdempotentElem])
      have : Module.finrank (R ⧸ (⊥ : Ideal R)) (⊥ : Ideal R).Cotangent = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    have hmin : HasMinFreeRes R I n := hasMinFreeRes_of_hasProjectiveDimensionLE R n I hpd
    obtain ⟨chi, hres⟩ := hasFinFreeRes_of_hasMinFreeRes hmin
    obtain ⟨x, hxI, hx_not_mI, hxR⟩ := exists_regular_not_mem_max_smul I hI0 hItop hres
    obtain ⟨b, i₀, u₀, hu₀⟩ := exists_cotangent_unit_proj I hItop k hfree hrank x hxI hx_not_mI
    let u₀inv : R ⧸ I := ↑(u₀⁻¹)
    let π : I.Cotangent →ₗ[R ⧸ I] (R ⧸ I) :=
      u₀inv • ((Finsupp.lapply i₀).comp b.repr.toLinearMap)
    have hπv : π (I.toCotangent ⟨x, hxI⟩) = 1 := by
      simp [π, hu₀, u₀inv]
    let Rbar := R ⧸ Ideal.span {x}
    let mkx := Ideal.Quotient.mk (Ideal.span {x})
    let Ibar := I.map mkx
    have hsp_le : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hxI
    haveI : Nontrivial Rbar := Ideal.Quotient.nontrivial (fun htop =>
      hItop (top_unique (htop ▸ hsp_le)))
    haveI : IsLocalHom mkx := IsLocalHom.of_surjective mkx Ideal.Quotient.mk_surjective
    haveI : IsLocalRing Rbar := IsLocalRing.of_surjective mkx Ideal.Quotient.mk_surjective
    obtain ⟨hIbar_ne_top, hfree_bar, hrank_bar⟩ :=
      step_mod_regular_cotangent I hItop k x hxI b i₀ u₀ hu₀
    have hpd_bar : HasProjectiveDimensionLE (ModuleCat.of Rbar Ibar) n :=
      step_mod_regular_pd I hpd x hxI hxR π hπv
    obtain ⟨rs_bar, hrs_bar_reg, hrs_bar_eq⟩ :=
      backward_main k Rbar Ibar hIbar_ne_top hfree_bar hrank_bar ⟨n, hpd_bar⟩
    choose lift hlift using (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
    let rs : List R := rs_bar.map lift
    have hrs_map : rs.map mkx = rs_bar := by
      rw [List.map_map]
      simp [Function.comp_def, mkx, hlift]
    refine ⟨x :: rs, ?_, ?_⟩
    · rw [RingTheory.Sequence.isRegular_cons_iff']
      refine ⟨hxR, ?_⟩
      rw [hrs_map]
      have heq_sub : Ideal.span {x} = x • (⊤ : Submodule R R) := by
        rw [← Submodule.ideal_span_singleton_smul]
        ext r
        rw [mem_span_singleton_smul_top, Ideal.mem_span_singleton]
        exact ⟨fun h => by obtain ⟨c, rfl⟩ := h; exact ⟨c, rfl⟩,
          fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
      let eR : Rbar ≃ₗ[R] QuotSMulTop x R := Submodule.quotEquivOfEq _ _ heq_sub
      let eRbar : Rbar ≃ₗ[Rbar] QuotSMulTop x R :=
        LinearEquiv.ofBijective (linearMapExtendQuot (Ideal.span {x}) eR.toLinearMap) eR.bijective
      exact (eRbar.isRegular_congr rs_bar).mp hrs_bar_reg
    · have hmap_eq : (Ideal.ofList (x :: rs)).map mkx = I.map mkx := by
        rw [Ideal.ofList_cons, Ideal.map_sup, Ideal.map_ofList, hrs_map, hrs_bar_eq]
        have hx0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hsp0 : (Ideal.span {x}).map mkx = ⊥ := by
          rw [Ideal.map_span, Set.image_singleton, hx0, Ideal.span_singleton_eq_bot]
        rw [hsp0, bot_sup_eq]
      have hcomap := congrArg (Ideal.comap mkx) hmap_eq
      rw [Ideal.comap_map_of_surjective mkx Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective mkx Ideal.Quotient.mk_surjective] at hcomap
      have hker : Ideal.comap mkx ⊥ = Ideal.span {x} := Ideal.mk_ker
      rw [hker] at hcomap
      have h1 : Ideal.span {x} ≤ Ideal.ofList (x :: rs) := by
        rw [Ideal.ofList_cons]; exact le_sup_left
      rw [sup_eq_left.mpr h1, sup_eq_left.mpr hsp_le] at hcomap
      exact hcomap

end Block8

end FerrandVasconcelos

/--
Let \( A \) be a local Noetherian ring, \( I \subset A \) an ideal. Show that
\( I \) is generated by a regular sequence if and only if \( I/I^2 \) is free over \( A/I \) and
\( \operatorname{pd}_A I < \infty \).
-/
theorem generated_by_regular_sequence_iff (R : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (netop : I ≠ ⊤) :
    ∃ (rs : List R), (RingTheory.Sequence.IsRegular R rs) ∧ Ideal.ofList rs = I ↔
    Module.Free (R ⧸ I) I.Cotangent ∧
    (∃ n, CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R I) n) := by
  by_cases h : Module.Free (R ⧸ I) I.Cotangent ∧
      (∃ n, CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R I) n)
  · obtain ⟨rs, hrs⟩ := backward_main (Module.finrank (R ⧸ I) I.Cotangent) R I netop h.1 rfl h.2
    exact ⟨rs, ⟨fun _ => h, fun _ => hrs⟩⟩
  · refine ⟨[0], ⟨fun hreg => False.elim ?_, fun h' => False.elim (h h')⟩⟩
    have h0 : IsSMulRegular R (0 : R) :=
      ((RingTheory.Sequence.isRegular_cons_iff R (0 : R) []).mp hreg.1).1
    have h10 : (1 : R) = 0 := h0 (by simp)
    exact netop ((Ideal.eq_top_iff_one I).mpr (h10 ▸ I.zero_mem))
