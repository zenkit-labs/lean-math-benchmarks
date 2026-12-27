import Mathlib

section FATEH90Helpers

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

section CategoricalPD

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]

private noncomputable def singleHomologyNatIso [HasDerivedCategory.{w} C] :
    DerivedCategory.singleFunctor C 0 ⋙ DerivedCategory.homologyFunctor C 0 ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun A =>
      (DerivedCategory.homologyFunctorFactorsh C 0).app
          ((HomotopyCategory.singleFunctor C 0).obj A) ≪≫
        (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0).app
          ((CochainComplex.singleFunctor C 0).obj A) ≪≫
        HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A)
    (fun {A B} f => by
      dsimp
      rw [Category.assoc, Category.assoc]
      have h1 := (DerivedCategory.homologyFunctorFactorsh C 0).hom.naturality
        ((HomotopyCategory.singleFunctor C 0).map f)
      have h2 := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0).hom.naturality
        ((CochainComplex.singleFunctor C 0).map f)
      have h3 := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
        (ComplexShape.up ℤ) (0 : ℤ) f
      dsimp at h1 h2 h3
      erw [reassoc_of% h1, reassoc_of% h2, h3])

private noncomputable def extZeroToHom [HasExt.{w} C] {X Y : C} (x : Ext.{w} X Y 0) : X ⟶ Y :=
  letI := HasDerivedCategory.standard C
  (singleHomologyNatIso (C := C)).inv.app X ≫
    (DerivedCategory.homologyFunctor C 0).map
      (x.hom ≫ (shiftFunctorZero' (DerivedCategory C) (0 : ℤ) rfl).hom.app
        ((DerivedCategory.singleFunctor C 0).obj Y)) ≫
    (singleHomologyNatIso (C := C)).hom.app Y

private lemma extZeroToHom_zero [HasExt.{w} C] {X Y : C} :
    extZeroToHom (C := C) (0 : Ext.{w} X Y 0) = 0 := by
  letI := HasDerivedCategory.standard C
  dsimp [extZeroToHom]
  rw [Ext.zero_hom, Limits.zero_comp, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]

private lemma extZeroToHom_mk₀ [HasExt.{w} C] {X Y : C} (f : X ⟶ Y) :
    extZeroToHom (C := C) (Ext.mk₀ f : Ext.{w} X Y 0) = f := by
  letI := HasDerivedCategory.standard C
  dsimp [extZeroToHom]
  rw [Ext.mk₀_hom]
  dsimp [ShiftedHom.mk₀]
  rw [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  have hnat := (singleHomologyNatIso (C := C)).hom.naturality f
  dsimp at hnat
  rw [hnat, Iso.inv_hom_id_app_assoc]

private lemma extZeroToHom_comp_mk₀ [HasExt.{w} C] {X Y Z : C}
    (x : Ext.{w} X Y 0) (g : Y ⟶ Z) :
    extZeroToHom (C := C) (x.comp (Ext.mk₀ g) (add_zero 0)) =
      extZeroToHom (C := C) x ≫ g := by
  letI := HasDerivedCategory.standard C
  dsimp [extZeroToHom]
  rw [← Ext.hom_comp_singleFunctor_map_shift, Category.assoc]
  have hshift := (shiftFunctorZero' (DerivedCategory C) (0 : ℤ) rfl).hom.naturality
    ((DerivedCategory.singleFunctor C 0).map g)
  dsimp at hshift
  erw [hshift]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  have hnat := (singleHomologyNatIso (C := C)).hom.naturality g
  dsimp at hnat
  rw [hnat, ← Functor.map_comp_assoc]
  simp only [Category.assoc]

private lemma isZero_of_hasProjectiveDimensionLT_zero {X : C}
    [HasProjectiveDimensionLT X 0] : IsZero X := by
  letI := HasExt.standard C
  have h0 : Ext.mk₀ (𝟙 X) = 0 := Ext.eq_zero_of_hasProjectiveDimensionLT _ 0 le_rfl
  have hid : 𝟙 X = 0 := by
    rw [← extZeroToHom_mk₀ (𝟙 X), h0, extZeroToHom_zero]
  exact (IsZero.iff_id_eq_zero X).mpr hid

private lemma projective_of_hasProjectiveDimensionLT_one [EnoughProjectives C] {X : C}
    [HasProjectiveDimensionLT X 1] : Projective X := by
  letI := HasExt.standard C
  let π : Projective.over X ⟶ X := Projective.π X
  let S : ShortComplex C := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π))
      (inferInstance : Mono (kernel.ι π)) (inferInstance : Epi π)
  have hcls : hS.extClass = 0 := Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 le_rfl
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ (𝟙 X)) (zero_add 1) (by
    rw [hcls, Ext.comp_zero])
  let s : X ⟶ Projective.over X := extZeroToHom x₂
  have hsπ : s ≫ π = 𝟙 X := by
    change extZeroToHom x₂ ≫ S.g = 𝟙 X
    rw [← extZeroToHom_comp_mk₀ x₂ S.g, hx₂, extZeroToHom_mk₀]
  exact ⟨fun {E Y} f e _ => ⟨s ≫ Projective.factorThru (π ≫ f) e, by
    rw [Category.assoc, Projective.factorThru_comp, reassoc_of% hsπ]⟩⟩

private lemma hasProjectiveDimensionLT_one_of_projective {P : C} [Projective P] :
    HasProjectiveDimensionLT P 1 := by
  letI := HasDerivedCategory.standard C
  letI := HasExt.standard C
  rw [hasProjectiveDimensionLT_iff]
  intro i hi Y e
  apply Ext.ext
  rw [Ext.zero_hom]
  let W := (HomotopyCategory.subcategoryAcyclic C).W
  let Xh : HomotopyCategory C (ComplexShape.up ℤ) := (HomotopyCategory.singleFunctor C 0).obj P
  let Yh : HomotopyCategory C (ComplexShape.up ℤ) :=
    ((HomotopyCategory.singleFunctor C 0).obj Y)⟦(i : ℤ)⟧
  let eY : ((DerivedCategory.singleFunctor C 0).obj Y)⟦(i : ℤ)⟧ ≅ DerivedCategory.Qh.obj Yh :=
    ((DerivedCategory.Qh (C := C)).commShiftIso (i : ℤ)).symm.app
      ((HomotopyCategory.singleFunctor C 0).obj Y)
  let u : DerivedCategory.Qh.obj Xh ⟶ DerivedCategory.Qh.obj Yh := e.hom ≫ eY.hom
  suffices hu : u = 0 by
    have : e.hom ≫ eY.hom = 0 := hu
    simpa using congrArg (· ≫ eY.inv) this
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction (DerivedCategory.Qh (C := C)) W u
  haveI : IsIso (DerivedCategory.Qh.map φ.s) :=
    Localization.inverts (DerivedCategory.Qh (C := C)) W φ.s φ.hs
  have hY0 : IsZero ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).obj Yh) := by
    let e1 : Yh ≅ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
        (((CochainComplex.singleFunctor C 0).obj Y)⟦(i : ℤ)⟧) :=
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).commShiftIso (i : ℤ)).symm.app
        ((CochainComplex.singleFunctor C 0).obj Y)
    let iso1 :=
      ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).mapIso e1) ≪≫
      ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0).app
        (((CochainComplex.singleFunctor C 0).obj Y)⟦(i : ℤ)⟧))
    refine IsZero.of_iso ?_ iso1
    have hX0 : IsZero ((((CochainComplex.singleFunctor C 0).obj Y)⟦(i : ℤ)⟧).X 0) := by
      have hne : (0 : ℤ) + (i : ℤ) ≠ 0 := by omega
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Y ((0 : ℤ) + i) hne
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ 0).mp
      (ShortComplex.exact_of_isZero_X₂ _ hX0)
  have hL0_iso :
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).obj Yh ≅
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).obj φ.Y' :=
    ((DerivedCategory.homologyFunctorFactorsh C 0).symm.app Yh) ≪≫
    ((DerivedCategory.homologyFunctor C 0).mapIso (asIso (DerivedCategory.Qh.map φ.s))) ≪≫
    ((DerivedCategory.homologyFunctorFactorsh C 0).app φ.Y')
  let L : CochainComplex C ℤ := φ.Y'.as
  have hL_hom0 : IsZero (L.homology 0) := by
    have h1 : IsZero ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).obj φ.Y') :=
      IsZero.of_iso hY0 hL0_iso.symm
    exact IsZero.of_iso h1
      ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0).symm.app L)
  have hL_exact0 : L.ExactAt 0 :=
    (HomologicalComplex.exactAt_iff_isZero_homology L 0).mpr hL_hom0
  let g : (CochainComplex.singleFunctor C 0).obj P ⟶ L := φ.f.out
  have hg_eq : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g = φ.f :=
    HomotopyCategory.quotient_map_out φ.f
  have hsc : (L.sc' (-1) 0 1).Exact :=
    (L.exactAt_iff' (-1) 0 1 (by simp) (by simp)).mp hL_exact0
  haveI : Projective (((CochainComplex.singleFunctor C 0).obj P).X 0) :=
    Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P).symm ‹_›
  have hg0 : g.f 0 ≫ L.d 0 1 = 0 := by
    have hc := g.comm 0 1
    have hd0 : ((CochainComplex.singleFunctor C 0).obj P).d 0 1 = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 P 1 (by decide)).eq_of_tgt _ _
    rw [hd0, Limits.zero_comp] at hc
    exact hc
  let h0 : ((CochainComplex.singleFunctor C 0).obj P).X 0 ⟶ L.X (-1) :=
    hsc.liftFromProjective (g.f 0) hg0
  have hh0 : h0 ≫ L.d (-1) 0 = g.f 0 := hsc.liftFromProjective_comp (g.f 0) hg0
  let H : Homotopy g 0 :=
    { hom := fun a b =>
        if ha : a = 0 then
          if hb : b = -1 then eqToHom (by rw [ha]) ≫ h0 ≫ eqToHom (by rw [hb]) else 0
        else 0
      zero := fun a b hrel => by
        dsimp
        split_ifs with ha hb
        · exfalso
          apply hrel
          simp [ha, hb]
        · rfl
        · rfl
      comm := fun k => by
        by_cases hk : k = 0
        · subst hk
          have hdnext : dNext (0 : ℤ)
              (fun a b => if ha : a = 0 then
                if hb : b = -1 then eqToHom (by rw [ha]) ≫ h0 ≫ eqToHom (by rw [hb]) else 0
              else 0) = 0 := by
            dsimp [dNext]
            have : ((CochainComplex.singleFunctor C 0).obj P).d 0 ((ComplexShape.up ℤ).next 0) = 0 :=
              (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 P
                ((ComplexShape.up ℤ).next 0) (by simp)).eq_of_tgt _ _
            rw [this, Limits.zero_comp]
          have hprev : prevD (0 : ℤ)
              (fun a b => if ha : a = 0 then
                if hb : b = -1 then eqToHom (by rw [ha]) ≫ h0 ≫ eqToHom (by rw [hb]) else 0
              else 0) = g.f 0 := by
            dsimp [prevD]
            have hp : (ComplexShape.up ℤ).prev 0 = -1 := by simp
            rw [hp]
            simp [hh0]
          rw [hdnext, hprev, zero_add]
          simp
        · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 P k hk).eq_of_src _ _ }
  have hφf0 : φ.f = 0 := by
    rw [← hg_eq, HomotopyCategory.eq_of_homotopy g 0 H, Functor.map_zero]
  have hcomp : u ≫ DerivedCategory.Qh.map φ.s = 0 := by
    rw [hφ, MorphismProperty.LeftFraction.map_comp_map_s, hφf0, Functor.map_zero]
  simpa using congrArg (· ≫ inv (DerivedCategory.Qh.map φ.s)) hcomp

end CategoricalPD

section ModuleAlgebra

private lemma shortExact_of_linearMaps {R M₁ M₂ M₃ : Type} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx : f x ∈ LinearMap.ker g := hfg ▸ ⟨x, rfl⟩
      exact hx)).ShortExact := by
  let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : f x ∈ LinearMap.ker g := hfg ▸ ⟨x, rfl⟩
    exact hx)
  have hex : S.Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mpr hfg
  haveI : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr hf
  haveI : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr hg
  exact ShortComplex.ShortExact.mk hex

private def ModX (R : Type) [CommRing R] (x : R) (M : Type)
    [AddCommGroup M] [Module R M] : Type :=
  M ⧸ (Ideal.span {x} • (⊤ : Submodule R M))

private instance instAddCommGroupModX (R : Type) [CommRing R] (x : R) (M : Type)
    [AddCommGroup M] [Module R M] : AddCommGroup (ModX R x M) := by
  delta ModX; infer_instance

private instance instModuleRModX (R : Type) [CommRing R] (x : R) (M : Type)
    [AddCommGroup M] [Module R M] : Module R (ModX R x M) := by
  delta ModX; infer_instance

private instance instModuleQuotModX (R : Type) [CommRing R] (x : R) (M : Type)
    [AddCommGroup M] [Module R M] : Module (R ⧸ Ideal.span {x}) (ModX R x M) := by
  delta ModX; infer_instance

private instance instIsScalarTowerModX (R : Type) [CommRing R] (x : R) (M : Type)
    [AddCommGroup M] [Module R M] : IsScalarTower R (R ⧸ Ideal.span {x}) (ModX R x M) := by
  delta ModX; infer_instance

private lemma mem_span_singleton_smul_top_iff {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (x : R) (m : M) :
    m ∈ (Ideal.span {x} • (⊤ : Submodule R M)) ↔ ∃ y : M, x • y = m := by
  rw [Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩

private def ModX.mk {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : R) :
    M →ₗ[R] ModX R x M :=
  Submodule.mkQ (Ideal.span {x} • (⊤ : Submodule R M))

private lemma ModX.mk_surjective {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : R) :
    Function.Surjective (ModX.mk (R := R) (M := M) x) :=
  Submodule.mkQ_surjective _

private lemma ModX.mk_eq_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : R)
    (m : M) : ModX.mk x m = 0 ↔ ∃ y : M, x • y = m := by
  change Submodule.Quotient.mk m = (0 : M ⧸ (Ideal.span {x} • (⊤ : Submodule R M))) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top_iff]

private lemma ModX.mk_smul_quot {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : R)
    (r : R) (m : M) :
    (Ideal.Quotient.mk (Ideal.span {x}) r) • ModX.mk x m = ModX.mk x (r • m) := rfl

private def ModX.lift {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) [AddCommGroup N] [Module (R ⧸ Ideal.span {x}) N]
    (f : M →+ N) (hf_smul : ∀ (r : R) (m : M), f (r • m) = Ideal.Quotient.mk (Ideal.span {x}) r • f m) :
    ModX R x M →ₗ[R ⧸ Ideal.span {x}] N := by
  letI : Module R N := Module.compHom N (Ideal.Quotient.mk (Ideal.span {x}))
  let fR : M →ₗ[R] N :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := hf_smul }
  have hker : Ideal.span {x} • (⊤ : Submodule R M) ≤ LinearMap.ker fR := by
    intro m hm
    rw [mem_span_singleton_smul_top_iff] at hm
    rcases hm with ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    change f (x • y) = 0
    rw [hf_smul]
    have hx0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
    rw [hx0, zero_smul]
  let gR : ModX R x M →ₗ[R] N := Submodule.liftQ _ fR hker
  exact
    { toFun := gR
      map_add' := gR.map_add
      map_smul' := fun s u => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
        obtain ⟨m, rfl⟩ := ModX.mk_surjective x u
        rw [ModX.mk_smul_quot]
        change f (r • m) = Ideal.Quotient.mk (Ideal.span {x}) r • f m
        exact hf_smul r m }

private lemma ModX.lift_mk {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) [AddCommGroup N] [Module (R ⧸ Ideal.span {x}) N]
    (f : M →+ N) (hf_smul) (m : M) :
    ModX.lift x f hf_smul (ModX.mk x m) = f m := rfl

private def mapModX {R M₁ M₂ : Type} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (x : R) (f : M₁ →ₗ[R] M₂) : ModX R x M₁ →ₗ[R ⧸ Ideal.span {x}] ModX R x M₂ :=
  ModX.lift x ((ModX.mk x).comp f).toAddMonoidHom (fun r m => by
    change ModX.mk x (f (r • m)) = Ideal.Quotient.mk (Ideal.span {x}) r • ModX.mk x (f m)
    rw [map_smul, ModX.mk_smul_quot])

private lemma mapModX_apply_mk {R M₁ M₂ : Type} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (x : R) (f : M₁ →ₗ[R] M₂) (m : M₁) :
    mapModX x f (ModX.mk x m) = ModX.mk x (f m) := rfl

private noncomputable def equivFinsuppModX {R α : Type} [CommRing R] (x : R) :
    ModX R x (α →₀ R) ≃ₗ[R ⧸ Ideal.span {x}] (α →₀ (R ⧸ Ideal.span {x})) := by
  let R' := R ⧸ Ideal.span {x}
  let π : R →+* R' := Ideal.Quotient.mk (Ideal.span {x})
  let fwd0 : (α →₀ R) →+ (α →₀ R') := Finsupp.mapRange.addMonoidHom π.toAddMonoidHom
  let fwd : ModX R x (α →₀ R) →ₗ[R'] (α →₀ R') :=
    ModX.lift x fwd0 (fun r u => by
      ext a
      change π (r * u a) = π r * π (u a)
      exact map_mul π r (u a))
  let bwd : (α →₀ R') →ₗ[R'] ModX R x (α →₀ R) :=
    Finsupp.linearCombination R' (fun a : α => ModX.mk x (Finsupp.single a (1 : R)))
  refine LinearEquiv.ofLinear fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro g
    induction g using Finsupp.induction_linear with
    | h0 => simp
    | hadd f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | hsingle a s =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
      change fwd (Finsupp.linearCombination R' (fun a : α => ModX.mk x (Finsupp.single a (1 : R)))
        (Finsupp.single a (π r))) = Finsupp.single a (π r)
      rw [Finsupp.linearCombination_single]
      change fwd ((Ideal.Quotient.mk (Ideal.span {x}) r) • ModX.mk x (Finsupp.single a (1 : R))) = _
      rw [ModX.mk_smul_quot, Finsupp.smul_single, smul_eq_mul, mul_one]
      change fwd0 (Finsupp.single a r) = Finsupp.single a (π r)
      ext b
      simp [fwd0, Finsupp.single_apply, apply_ite π]
  · apply LinearMap.ext
    intro u
    obtain ⟨u, rfl⟩ := ModX.mk_surjective x u
    induction u using Finsupp.induction_linear with
    | h0 => simp
    | hadd f₁ f₂ h₁ h₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | hsingle a r =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      have h1 : fwd (ModX.mk x (Finsupp.single a r)) = Finsupp.single a (π r) := by
        change fwd0 (Finsupp.single a r) = Finsupp.single a (π r)
        ext b
        simp [fwd0, Finsupp.single_apply, apply_ite π]
      rw [h1]
      change Finsupp.linearCombination R' (fun a : α => ModX.mk x (Finsupp.single a (1 : R)))
        (Finsupp.single a (π r)) = ModX.mk x (Finsupp.single a r)
      rw [Finsupp.linearCombination_single]
      change (Ideal.Quotient.mk (Ideal.span {x}) r) • ModX.mk x (Finsupp.single a (1 : R)) = _
      rw [ModX.mk_smul_quot, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma projective_modX {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : R)
    [Projective (ModuleCat.of R M)] :
    Projective (ModuleCat.of (R ⧸ Ideal.span {x}) (ModX R x M)) := by
  let R' := R ⧸ Ideal.span {x}
  letI : Module.Projective R M := (IsProjective.iff_projective (R := R) (P := M)).mpr ‹_›
  let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hπ_surj : Function.Surjective π := fun m => ⟨Finsupp.single m 1, by simp [π]⟩
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  haveI : Projective (ModuleCat.of R' (M →₀ R')) :=
    (IsProjective.iff_projective (R := R') (P := M →₀ R')).mp
      (Module.Projective.of_basis Finsupp.basisSingleOne)
  let e := equivFinsuppModX (R := R) (α := M) x
  let sQ : ModuleCat.of R' (ModX R x M) ⟶ ModuleCat.of R' (M →₀ R') :=
    ModuleCat.ofHom (e.toLinearMap.comp (mapModX x sec))
  let pQ : ModuleCat.of R' (M →₀ R') ⟶ ModuleCat.of R' (ModX R x M) :=
    ModuleCat.ofHom ((mapModX x π).comp e.symm.toLinearMap)
  have hsp : sQ ≫ pQ = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    obtain ⟨m, rfl⟩ := ModX.mk_surjective x u
    change mapModX x π (e.symm (e (mapModX x sec (ModX.mk x m)))) = ModX.mk x m
    rw [e.symm_apply_apply, mapModX_apply_mk, mapModX_apply_mk]
    have hm : π (sec m) = m := LinearMap.congr_fun hsec m
    rw [hm]
  exact ⟨fun {E Y} f g _ => ⟨sQ ≫ Projective.factorThru (pQ ≫ f) g, by
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hsp, Category.id_comp]⟩⟩

private lemma hasProjectiveDimensionLT_modX (k : ℕ) :
    ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : R),
      IsSMulRegular R x → IsSMulRegular M x →
      HasProjectiveDimensionLT (ModuleCat.of R M) k →
      HasProjectiveDimensionLT (ModuleCat.of (R ⧸ Ideal.span {x}) (ModX R x M)) k := by
  induction k with
  | zero =>
    intro R M _ _ _ x _ _ hpd
    have hz : IsZero (ModuleCat.of R M) := isZero_of_hasProjectiveDimensionLT_zero
    have hsubM : Subsingleton M := by
      refine ⟨fun a b => ?_⟩
      have h10 : (𝟙 (ModuleCat.of R M) : _ ⟶ _) = 0 := hz.eq_of_src _ _
      have ha := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h10) a
      have hb := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h10) b
      exact ha.trans hb.symm
    have hsubQ : Subsingleton (ModX R x M) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨a, rfl⟩ := ModX.mk_surjective x a
      obtain ⟨b, rfl⟩ := ModX.mk_surjective x b
      rw [Subsingleton.elim a b]
    have hzQ : IsZero (ModuleCat.of (R ⧸ Ideal.span {x}) (ModX R x M)) :=
      (IsZero.iff_id_eq_zero _).mpr (ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
    exact hzQ.hasProjectiveDimensionLT_zero
  | succ k ih =>
    cases k with
    | zero =>
      intro R M _ _ _ x _ _ hpd
      haveI : Projective (ModuleCat.of R M) := projective_of_hasProjectiveDimensionLT_one
      haveI : Projective (ModuleCat.of (R ⧸ Ideal.span {x}) (ModX R x M)) := projective_modX x
      exact hasProjectiveDimensionLT_one_of_projective
    | succ k =>
      intro R M _ _ _ x hxR hxM hpd
      let F := M →₀ R
      let π : F →ₗ[R] M := Finsupp.linearCombination R id
      have hπ_surj : Function.Surjective π := fun m =>
        ⟨Finsupp.single m 1, by
          change Finsupp.linearCombination R id (Finsupp.single m (1 : R)) = m
          rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
      let K := LinearMap.ker π
      let ι : K →ₗ[R] F := Submodule.subtype K
      haveI : Projective (ModuleCat.of R F) :=
        (IsProjective.iff_projective (R := R) (P := F)).mp
          (Module.Projective.of_basis Finsupp.basisSingleOne)
      have hF_pd : HasProjectiveDimensionLT (ModuleCat.of R F) 1 :=
        hasProjectiveDimensionLT_one_of_projective
      have hS := shortExact_of_linearMaps ι π (Submodule.injective_subtype K) hπ_surj (by simp [ι, K])
      have hK_pd : HasProjectiveDimensionLT (ModuleCat.of R K) (k + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff k hF_pd).mp hpd
      have hxF : IsSMulRegular F x := by
        intro u v huv
        ext m
        exact hxR (congrArg (fun w : F => w m) huv)
      have hxK : IsSMulRegular K x := by
        intro u v huv
        exact Subtype.ext (hxF (congrArg Subtype.val huv))
      have hKQ_pd : HasProjectiveDimensionLT (ModuleCat.of (R ⧸ Ideal.span {x}) (ModX R x K)) (k + 1) :=
        ih x hxR hxK hK_pd
      haveI : Projective (ModuleCat.of (R ⧸ Ideal.span {x}) (ModX R x F)) := projective_modX x
      have hFQ_pd : HasProjectiveDimensionLT (ModuleCat.of (R ⧸ Ideal.span {x}) (ModX R x F)) 1 :=
        hasProjectiveDimensionLT_one_of_projective
      let ιQ := mapModX x ι
      let πQ := mapModX x π
      have hιQ_inj : Function.Injective ιQ := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        obtain ⟨a, rfl⟩ := ModX.mk_surjective x a
        rw [mapModX_apply_mk, ModX.mk_eq_zero] at ha
        rw [ModX.mk_eq_zero]
        rcases ha with ⟨u, hu⟩
        have hπu : x • π u = 0 := by
          rw [← map_smul, hu]
          exact a.2
        have huK : u ∈ K := hxM (by simpa [smul_zero] using hπu)
        exact ⟨⟨u, huK⟩, Subtype.ext hu⟩
      have hπQ_surj : Function.Surjective πQ := by
        intro m
        obtain ⟨m, rfl⟩ := ModX.mk_surjective x m
        obtain ⟨u, rfl⟩ := hπ_surj m
        exact ⟨ModX.mk x u, rfl⟩
      have hexQ : LinearMap.range ιQ = LinearMap.ker πQ := by
        ext z
        obtain ⟨u, rfl⟩ := ModX.mk_surjective x z
        constructor
        · rintro ⟨a, ha⟩
          obtain ⟨a, rfl⟩ := ModX.mk_surjective x a
          rw [LinearMap.mem_ker, ← ha, mapModX_apply_mk, mapModX_apply_mk]
          rw [show π (ι a) = 0 from a.2, map_zero]
        · intro hu
          rw [LinearMap.mem_ker, mapModX_apply_mk, ModX.mk_eq_zero] at hu
          rcases hu with ⟨m, hm⟩
          obtain ⟨v, rfl⟩ := hπ_surj m
          have hmemK : u - x • v ∈ K := by
            rw [LinearMap.mem_ker, map_sub, map_smul, hm, sub_self]
          refine ⟨ModX.mk x ⟨u - x • v, hmemK⟩, ?_⟩
          rw [mapModX_apply_mk]
          show ModX.mk x (u - x • v) = ModX.mk x u
          rw [← sub_eq_zero, ← map_sub, ModX.mk_eq_zero]
          exact ⟨-v, by rw [smul_neg]; abel⟩
      have hSQ := shortExact_of_linearMaps ιQ πQ hιQ_inj hπQ_surj hexQ
      exact (hSQ.hasProjectiveDimensionLT_X₃_iff k hFQ_pd).mpr hKQ_pd

private lemma associatedPrimes_finite {R : Type} [CommRing R] [IsNoetherianRing R] :
    (associatedPrimes R R).Finite := by
  let S : Set (Submodule R R) := { N | (associatedPrimes R N).Finite }
  have hS_bot : (⊥ : Submodule R R) ∈ S := by
    haveI : Subsingleton (⊥ : Submodule R R) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    simp [S, associatedPrimes.eq_empty_of_subsingleton]
  obtain ⟨N, hN_mem, hN_max⟩ :=
    set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing R› S ⟨⊥, hS_bot⟩
  have hN_top : N = ⊤ := by
    by_contra hne
    haveI : Nontrivial (R ⧸ N) := Submodule.Quotient.nontrivial_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    obtain ⟨P, hP_prime, y, hP_eq⟩ := associatedPrimes.nonempty R (R ⧸ N)
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective N y
    let N' : Submodule R R := N ⊔ Submodule.span R {a}
    have hN_lt : N < N' := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro hEq
      have haN : a ∈ N :=
        hEq.symm ▸ (le_sup_right : Submodule.span R {a} ≤ N') (Submodule.mem_span_singleton_self a)
      have hy0 : (Submodule.Quotient.mk a : R ⧸ N) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr haN
      apply hP_prime.ne_top
      rw [hP_eq, hy0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
    have hN'_mem : N' ∈ S := by
      suffices hsub : associatedPrimes R N' ⊆ insert P (associatedPrimes R N) from
        (hN_mem.insert P).subset hsub
      intro Q ⟨hQ_prime, ⟨x, hxN'⟩, hQ_eq⟩
      by_cases h_inter : ∃ r : R, r • (⟨x, hxN'⟩ : N') ≠ 0 ∧ (r • x) ∈ N
      · right
        rcases h_inter with ⟨r, hr_ne, hrN⟩
        have hr_nmem : r ∉ Q := by
          intro hrQ
          rw [hQ_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hrQ
          exact hr_ne hrQ
        refine ⟨hQ_prime, ⟨r • x, hrN⟩, ?_⟩
        ext s
        simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        constructor
        · intro hsQ
          rw [hQ_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hsQ
          have h0 : s • x = 0 := congrArg Subtype.val hsQ
          exact Subtype.ext (show s • (r • x) = 0 by rw [smul_comm, h0, smul_zero])
        · intro hs0
          have hsr : (s * r) • (⟨x, hxN'⟩ : N') = 0 :=
            Subtype.ext (show (s * r) • x = 0 by rw [mul_smul]; exact congrArg Subtype.val hs0)
          have hsrQ : s * r ∈ Q := by
            rw [hQ_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
            exact hsr
          exact (hQ_prime.mem_or_mem hsrQ).resolve_right hr_nmem
      · left
        push_neg at h_inter
        have hx_nmem_N : x ∉ N := by
          intro hxN
          apply h_inter 1
          · intro h0
            apply hQ_prime.ne_top
            rw [hQ_eq, Ideal.eq_top_iff_one, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
            exact h0
          · simpa using hxN
        rw [Submodule.mem_sup] at hxN'
        rcases hxN' with ⟨n, hnN, b, hb, rfl⟩
        rw [Submodule.mem_span_singleton] at hb
        rcases hb with ⟨c, rfl⟩
        have hc_nmem_P : c ∉ P := by
          intro hcP
          rw [hP_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hcP
          have hcaN : c • a ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hcP
          exact hx_nmem_N (N.add_mem hnN hcaN)
        ext r
        rw [hQ_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        constructor
        · intro hr0
          have hr_mem_N : r • (n + c • a) ∈ N := by
            have : r • (n + c • a) = 0 := congrArg Subtype.val hr0
            rw [this]; exact N.zero_mem
          have hrcaN : (r * c) • a ∈ N := by
            rw [smul_add] at hr_mem_N
            rw [mul_smul]
            have := N.sub_mem hr_mem_N (N.smul_mem r hnN)
            simpa using this
          have hrcP : r * c ∈ P := by
            rw [hP_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
            exact (Submodule.Quotient.mk_eq_zero N).mpr hrcaN
          exact (hP_prime.mem_or_mem hrcP).resolve_right hc_nmem_P
        · intro hrP
          by_contra hr_ne
          have hrcaN : (r * c) • a ∈ N := by
            have hrcP : r * c ∈ P := P.mul_mem_right c hrP
            rw [hP_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hrcP
            exact (Submodule.Quotient.mk_eq_zero N).mp hrcP
          have hr_in_N : r • (n + c • a) ∈ N := by
            rw [smul_add, ← mul_smul]
            exact N.add_mem (N.smul_mem r hnN) hrcaN
          exact h_inter r hr_ne hr_in_N
    exact absurd hN_lt (hN_max N' hN'_mem)
  have eTop : (⊤ : Submodule R R) ≃ₗ[R] R := Submodule.topEquiv
  rw [← LinearEquiv.AssociatedPrimes.eq eTop, ← hN_top]
  exact hN_mem

private lemma exists_regular_or_exists_ann {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hfield : ¬ IsField R) :
    (∃ x ∈ IsLocalRing.maximalIdeal R,
      x ∉ (IsLocalRing.maximalIdeal R) ^ 2 ∧ IsSMulRegular R x) ∨
    (∃ z : R, z ≠ 0 ∧ ∀ r ∈ IsLocalRing.maximalIdeal R, r * z = 0) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  by_cases hreg : ∃ x ∈ m, x ∉ m ^ 2 ∧ IsSMulRegular R x
  · exact Or.inl hreg
  · right
    push_neg at hreg
    have hfin : (associatedPrimes R R).Finite := associatedPrimes_finite
    let s : Finset (Ideal R) := insert (m ^ 2) hfin.toFinset
    have hsub : (m : Set R) ⊆ ⋃ I ∈ (s : Set (Ideal R)), (I : Set R) := by
      intro x hx
      by_cases hx2 : x ∈ m ^ 2
      · exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hx2
      · have hnotreg : ¬ IsSMulRegular R x := hreg x hx hx2
        have hzd : ∃ z : R, z ≠ 0 ∧ x • z = 0 := by
          by_contra h
          push_neg at h
          apply hnotreg
          intro a b hab
          dsimp at hab
          have h0 : x • (a - b) = 0 := by rw [smul_eq_mul, mul_sub, hab, sub_self]
          by_contra hne
          exact h (a - b) (sub_ne_zero.mpr hne) h0
        have hx_union : x ∈ ⋃ P ∈ associatedPrimes R R, (P : Set R) := by
          rw [biUnion_associatedPrimes_eq_zero_divisors]
          exact hzd
        rcases Set.mem_iUnion₂.mp hx_union with ⟨P, hP, hxP⟩
        exact Set.mem_biUnion
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hP))) hxP
    have hprimes : ∀ I ∈ s, I ≠ m ^ 2 → I ≠ m ^ 2 → I.IsPrime := by
      intro I hI hne _
      have hI' : I ∈ associatedPrimes R R :=
        hfin.mem_toFinset.mp ((Finset.mem_insert.mp hI).resolve_left hne)
      exact hI'.1
    obtain ⟨I, hI_mem, hm_le⟩ := (Ideal.subset_union_prime (m ^ 2) (m ^ 2) hprimes).mp hsub
    rcases Finset.mem_insert.mp hI_mem with rfl | hI_ass
    · exfalso
      have hidem : IsIdempotentElem m := by
        rw [IsIdempotentElem, ← pow_two]
        exact le_antisymm (Ideal.pow_le_self two_ne_zero) hm_le
      have hm_bot : m = ⊥ :=
        ((Ideal.isIdempotentElem_iff_eq_bot_or_top_of_isLocalRing m).mp hidem).resolve_right
          (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      exact hfield (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm_bot)
    · have hI_ass' : IsAssociatedPrime I R := hfin.mem_toFinset.mp hI_ass
      have hm_eq : m = I :=
        (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hI_ass'.1.ne_top hm_le
      rcases hI_ass'.2 with ⟨z, hz_eq⟩
      refine ⟨z, ?_, ?_⟩
      · intro hz0
        apply hI_ass'.1.ne_top
        rw [hz_eq, hz0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
      · intro r hr
        have hrI : r ∈ I := hm_eq ▸ hr
        rw [hz_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hrI
        exact hrI

private lemma exists_minimal_free_cover {R M : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (r : ℕ) (π : (Fin r → R) →ₗ[R] M), Function.Surjective π ∧
      LinearMap.ker π ≤ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R (Fin r → R)) := by
  let m := IsLocalRing.maximalIdeal R
  let κ := IsLocalRing.ResidueField R
  let Q := M ⧸ (m • (⊤ : Submodule R M))
  letI : Module κ Q := inferInstanceAs (Module (R ⧸ m) (M ⧸ (m • (⊤ : Submodule R M))))
  letI : IsScalarTower R κ Q :=
    inferInstanceAs (IsScalarTower R (R ⧸ m) (M ⧸ (m • (⊤ : Submodule R M))))
  let mk : M →ₗ[R] Q := Submodule.mkQ (m • (⊤ : Submodule R M))
  haveI : Module.Finite R Q := Module.Finite.of_surjective mk (Submodule.mkQ_surjective _)
  haveI : Module.Finite κ Q := Module.Finite.of_restrictScalars_finite R κ Q
  let b := Module.finBasis κ Q
  let r := Module.finrank κ Q
  have hv : ∀ i : Fin r, ∃ v : M, mk v = b i := fun i => Submodule.mkQ_surjective _ (b i)
  choose v hv using hv
  let π : (Fin r → R) →ₗ[R] M :=
    { toFun := fun c => ∑ i : Fin r, c i • v i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, mul_smul] }
  refine ⟨r, π, ?_, ?_⟩
  · have hmap_top : (LinearMap.range π).map mk = ⊤ := by
      rw [eq_top_iff]
      intro q _
      have hq : q = ∑ i : Fin r, b.repr q i • b i := (b.sum_repr q).symm
      have hc : ∀ i : Fin r, ∃ c : R, Ideal.Quotient.mk m c = b.repr q i :=
        fun i => Ideal.Quotient.mk_surjective _
      choose c hc using hc
      refine ⟨π c, ⟨c, rfl⟩, ?_⟩
      rw [hq]
      change mk (∑ i : Fin r, c i • v i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hv i, ← hc i]
      rfl
    have hrange_top : LinearMap.range π = ⊤ :=
      (IsLocalRing.map_mkQ_eq_top (N := LinearMap.range π)).mp hmap_top
    exact LinearMap.range_eq_top.mp hrange_top
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    have hQ0 : ∑ i : Fin r, (Ideal.Quotient.mk m (c i)) • b i = 0 := by
      have h1 : mk (π c) = 0 := by rw [hc, map_zero]
      change mk (∑ i : Fin r, c i • v i) = 0 at h1
      rw [map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hv i]
      rfl
    have hci : ∀ i : Fin r, c i ∈ m := by
      intro i
      have h0 : Ideal.Quotient.mk m (c i) = 0 :=
        Fintype.linearIndependent_iff.mp b.linearIndependent
          (fun j => Ideal.Quotient.mk m (c j)) hQ0 i
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hc_eq : c = ∑ i : Fin r, c i • (Pi.single i (1 : R) : Fin r → R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hci i) Submodule.mem_top

private lemma false_of_hasProjectiveDimensionLT_of_ann (k : ℕ) :
    ∀ {R M : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] {z : R},
      z ≠ 0 → (∀ r ∈ IsLocalRing.maximalIdeal R, r * z = 0) →
      (∃ (s : ℕ) (f : M →ₗ[R] (Fin s → R)), Function.Injective f ∧
        LinearMap.range f ≤ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R (Fin s → R))) →
      ¬ HasProjectiveDimensionLT (ModuleCat.of R M) k := by
  have hfree_contra : ∀ {R M : Type} [CommRing R] [IsLocalRing R]
      [AddCommGroup M] [Module R M] [Nontrivial M] {z : R} (r : ℕ)
      (π : (Fin r → R) ≃ₗ[R] M),
      z ≠ 0 → (∀ a ∈ IsLocalRing.maximalIdeal R, a * z = 0) →
      (∃ (s : ℕ) (f : M →ₗ[R] (Fin s → R)), Function.Injective f ∧
        LinearMap.range f ≤ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R (Fin s → R))) →
      False := by
    rintro R M _ _ _ _ _ z r π hz hzm ⟨s, f, hf_inj, hf_range⟩
    have hr : 0 < r := by
      by_contra hr0
      have hr' : r = 0 := by omega
      subst hr'
      haveI : Subsingleton (Fin 0 → R) := inferInstance
      obtain ⟨x, y, hxy⟩ := exists_pair_ne M
      exact hxy (by rw [← π.apply_symm_apply x, ← π.apply_symm_apply y,
        Subsingleton.elim (π.symm x) (π.symm y)])
    let e0 : Fin r → R := Pi.single ⟨0, hr⟩ 1
    have hze0 : z • e0 ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hr⟩
      simp [e0] at this
      exact hz this
    have hzπ : z • π e0 ≠ 0 := by
      intro h0
      rw [← map_smul] at h0
      exact hze0 (π.injective (by simpa using h0))
    have hfz0 : f (z • π e0) = 0 := by
      rw [map_smul]
      have hmem : f (π e0) ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R (Fin s → R)) :=
        hf_range ⟨π e0, rfl⟩
      refine Submodule.smul_induction_on hmem ?_ ?_
      · intro a ha v _
        rw [smul_smul, mul_comm z a, hzm a ha, zero_smul]
      · intro u v hu hv
        rw [smul_add, hu, hv, add_zero]
    exact hzπ (hf_inj (by simpa using hfz0))
  induction k with
  | zero =>
    intro R M _ _ _ _ _ _ _ z _ _ _ hpd
    have hz : IsZero (ModuleCat.of R M) := isZero_of_hasProjectiveDimensionLT_zero
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    have h10 : (𝟙 (ModuleCat.of R M) : _ ⟶ _) = 0 := hz.eq_of_src _ _
    have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h10) x
    have hy := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h10) y
    exact hxy (hx.trans hy.symm)
  | succ k ih =>
    cases k with
    | zero =>
      intro R M _ _ _ _ _ _ _ z hz hzm hEmbed hpd
      let m := IsLocalRing.maximalIdeal R
      haveI : Projective (ModuleCat.of R M) := projective_of_hasProjectiveDimensionLT_one
      haveI : Module.Projective R M := (IsProjective.iff_projective (R := R) (P := M)).mpr ‹_›
      obtain ⟨r, π, hπ_surj, hπ_ker⟩ := exists_minimal_free_cover (R := R) (M := M)
      obtain ⟨sec, hsec⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
      have hker_le : LinearMap.ker π ≤ m • LinearMap.ker π := by
        intro v hv
        have hvm : v ∈ m • (⊤ : Submodule R (Fin r → R)) := hπ_ker hv
        let p : (Fin r → R) →ₗ[R] (Fin r → R) := LinearMap.id - sec.comp π
        have hp_mem : ∀ w : Fin r → R, p w ∈ LinearMap.ker π := by
          intro w
          rw [LinearMap.mem_ker]
          simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
          have := LinearMap.congr_fun hsec (π w)
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
          rw [this, sub_self]
        have hp_v : p v = v := by
          simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            LinearMap.mem_ker.mp hv, map_zero, sub_zero]
        rw [← hp_v]
        refine Submodule.smul_induction_on hvm ?_ ?_
        · intro a ha w _
          rw [map_smul]
          exact Submodule.smul_mem_smul ha (hp_mem w)
        · intro u w hu hw
          rw [map_add]
          exact Submodule.add_mem _ hu hw
      have hker_fg : (LinearMap.ker π).FG := IsNoetherian.noetherian _
      have hker_bot : LinearMap.ker π = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m _ hker_fg hker_le
          (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
      have hπ_inj : Function.Injective π := LinearMap.ker_eq_bot.mp hker_bot
      exact hfree_contra r (LinearEquiv.ofBijective π ⟨hπ_inj, hπ_surj⟩) hz hzm hEmbed
    | succ k =>
      intro R M _ _ _ _ _ _ _ z hz hzm hEmbed hpd
      let m := IsLocalRing.maximalIdeal R
      obtain ⟨r, π, hπ_surj, hπ_ker⟩ := exists_minimal_free_cover (R := R) (M := M)
      by_cases hker : LinearMap.ker π = ⊥
      · exact hfree_contra r (LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.mp hker, hπ_surj⟩)
          hz hzm hEmbed
      · let K := LinearMap.ker π
        haveI : Nontrivial K := by
          have : ∃ x ∈ K, x ≠ 0 := by
            by_contra h
            push_neg at h
            exact hker (eq_bot_iff.mpr h)
          rcases this with ⟨x, hx, hx0⟩
          exact ⟨⟨x, hx⟩, 0, fun hEq => hx0 (congrArg Subtype.val hEq)⟩
        haveI : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
        haveI : Projective (ModuleCat.of R (Fin r → R)) :=
          (IsProjective.iff_projective (R := R) (P := Fin r → R)).mp
            (Module.Projective.of_basis (Pi.basisFun R (Fin r)))
        have hF_pd : HasProjectiveDimensionLT (ModuleCat.of R (Fin r → R)) 1 :=
          hasProjectiveDimensionLT_one_of_projective
        have hS := shortExact_of_linearMaps (Submodule.subtype K) π
          (Submodule.injective_subtype K) hπ_surj (by simp [K])
        have hK_pd : HasProjectiveDimensionLT (ModuleCat.of R K) (k + 1) :=
          (hS.hasProjectiveDimensionLT_X₃_iff k hF_pd).mp hpd
        exact ih (M := K) hz hzm
          ⟨r, Submodule.subtype K, Submodule.injective_subtype K, by simpa [K] using hπ_ker⟩ hK_pd

private lemma cotangentSpace_finrank_quot {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hx2 : x ∉ (IsLocalRing.maximalIdeal R) ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    Module.finrank (IsLocalRing.ResidueField (R ⧸ Ideal.span {x}))
      (IsLocalRing.CotangentSpace (R ⧸ Ideal.span {x})) + 1 =
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) := by
  let I : Ideal R := Ideal.span {x}
  let m := IsLocalRing.maximalIdeal R
  let R' := R ⧸ I
  let m' := IsLocalRing.maximalIdeal R'
  let π : R →+* R' := Ideal.Quotient.mk I
  have hI_le : I ≤ m := (Ideal.span_singleton_le_iff_mem _).mpr hx
  have hunit_iff : ∀ a : R, IsUnit (π a) ↔ IsUnit a := by
    intro a
    refine ⟨fun h => ?_, fun h => h.map π⟩
    rcases h.exists_right_inv with ⟨b', hb'⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
    have hab : a * b - 1 ∈ I := Ideal.Quotient.eq.mp (by simpa [π, map_mul] using hb')
    rw [← IsLocalRing.not_mem_maximalIdeal]
    intro ham
    have h1m : (1 : R) ∈ m := by
      have := m.sub_mem (m.mul_mem_right b ham) (hI_le hab)
      simp at this
      exact this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  have hmem_m' : ∀ a : R, π a ∈ m' ↔ a ∈ m := by
    intro a
    rw [← not_iff_not, IsLocalRing.not_mem_maximalIdeal, IsLocalRing.not_mem_maximalIdeal, hunit_iff]
  have hm'_eq : m' = Ideal.map π m := by
    apply le_antisymm
    · intro y hy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.mem_map_of_mem π ((hmem_m' a).mp hy)
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact (hmem_m' a).mpr ha
  have hle_comap : m ≤ m'.comap (Ideal.Quotient.mkₐ R I) := fun a ha => (hmem_m' a).mpr ha
  let Ψ : IsLocalRing.CotangentSpace R →ₗ[R] IsLocalRing.CotangentSpace R' :=
    Ideal.mapCotangent m m' (Ideal.Quotient.mkₐ R I) hle_comap
  have hΨ_surj : Function.Surjective Ψ := by
    intro w
    obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ w
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.toCotangent m ⟨a, (hmem_m' a).mp hy⟩, rfl⟩
  have hΨ_smul : ∀ (r : R) (v : IsLocalRing.CotangentSpace R),
      Ψ (IsLocalRing.residue R r • v) = IsLocalRing.residue R' (π r) • Ψ v := by
    intro r v
    have h1 : IsLocalRing.residue R r • v = r • v := rfl
    have h2 : IsLocalRing.residue R' (π r) • Ψ v = r • Ψ v := rfl
    rw [h1, h2, map_smul]
  let v0 : IsLocalRing.CotangentSpace R := Ideal.toCotangent m ⟨x, hx⟩
  have hv0_ne : v0 ≠ 0 := by
    rw [ne_eq, Ideal.toCotangent_eq_zero]
    exact hx2
  let L : Submodule (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) :=
    Submodule.span (IsLocalRing.ResidueField R) {v0}
  have hΨ_zero_iff : ∀ v : IsLocalRing.CotangentSpace R, Ψ v = 0 ↔ v ∈ L := by
    intro v
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective m v
    constructor
    · intro ha
      have ha' : Ideal.toCotangent m' ⟨π a.1, hle_comap a.2⟩ = 0 := ha
      rw [Ideal.toCotangent_eq_zero] at ha'
      change π a.1 ∈ m' ^ 2 at ha'
      rw [hm'_eq, ← Ideal.map_pow] at ha'
      have ha_mem : a.1 ∈ m ^ 2 ⊔ I := by
        have hcomap : (Ideal.map π (m ^ 2)).comap π = m ^ 2 ⊔ RingHom.ker π :=
          Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective _
        have hkerπ : RingHom.ker π = I := Ideal.mk_ker
        rw [← hkerπ, ← hcomap]
        exact ha'
      rw [Submodule.mem_sup] at ha_mem
      rcases ha_mem with ⟨b, hb2, c, hcI, habc⟩
      rw [Ideal.mem_span_singleton] at hcI
      rcases hcI with ⟨r, rfl⟩
      have hb_m : b ∈ m := Ideal.pow_le_self two_ne_zero hb2
      have ha_eq : Ideal.toCotangent m a = IsLocalRing.residue R r • v0 := by
        have hsub_eq : a = ⟨b, hb_m⟩ + r • ⟨x, hx⟩ := by
          apply Subtype.ext
          change a.1 = b + r * x
          rw [← habc, mul_comm]
        rw [hsub_eq, map_add, (Ideal.toCotangent_eq_zero m _).mpr hb2, zero_add]
        exact map_smul (Ideal.toCotangent m) r ⟨x, hx⟩
      rw [ha_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v0)
    · intro ha
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, hc⟩
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      rw [← hc, hΨ_smul]
      have hv0_ker : Ψ v0 = 0 := by
        change Ideal.toCotangent m' ⟨π x, _⟩ = 0
        rw [Ideal.toCotangent_eq_zero]
        have hx0 : π x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
        change π x ∈ m' ^ 2
        rw [hx0]
        exact Submodule.zero_mem _
      rw [hv0_ker, smul_zero]
  let b := Module.finBasis (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R ⧸ L)
  let d := Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R ⧸ L)
  have hu_ex : ∀ i : Fin d, ∃ u : IsLocalRing.CotangentSpace R, Submodule.Quotient.mk u = b i :=
    fun i => Submodule.Quotient.mk_surjective L (b i)
  choose u hu using hu_ex
  let w : Fin d → IsLocalRing.CotangentSpace R' := fun i => Ψ (u i)
  have hli : LinearIndependent (IsLocalRing.ResidueField R') w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hr_ex : ∀ j : Fin d, ∃ r : R, IsLocalRing.residue R' (π r) = c j := by
      intro j
      obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (c j)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨r, hy⟩
    choose r hr using hr_ex
    have hsum_mem : ∑ j : Fin d, IsLocalRing.residue R (r j) • u j ∈ L := by
      rw [← hΨ_zero_iff, map_sum]
      rw [← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hΨ_smul, hr j]
    have hsum_q : ∑ j : Fin d, IsLocalRing.residue R (r j) • b j = 0 := by
      have h0 : (Submodule.Quotient.mk (∑ j : Fin d, IsLocalRing.residue R (r j) • u j) :
          IsLocalRing.CotangentSpace R ⧸ L) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hsum_mem
      rw [← h0]
      change ∑ j : Fin d, IsLocalRing.residue R (r j) • b j =
        Submodule.mkQ L (∑ j : Fin d, IsLocalRing.residue R (r j) • u j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      exact congrArg (IsLocalRing.residue R (r j) • ·) (hu j).symm
    have hri0 : IsLocalRing.residue R (r i) = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => IsLocalRing.residue R (r j)) hsum_q i
    have hrim : r i ∈ m := (IsLocalRing.residue_eq_zero_iff (r i)).mp hri0
    rw [← hr i, IsLocalRing.residue_eq_zero_iff]
    exact (hmem_m' (r i)).mpr hrim
  have hsp : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField R') (Set.range w) := by
    intro y _
    obtain ⟨v, rfl⟩ := hΨ_surj y
    have hv_q : (Submodule.Quotient.mk v : IsLocalRing.CotangentSpace R ⧸ L) =
        ∑ j : Fin d, b.repr (Submodule.Quotient.mk v) j • b j :=
      (b.sum_repr _).symm
    have hr_ex : ∀ j : Fin d, ∃ r : R, IsLocalRing.residue R r = b.repr (Submodule.Quotient.mk v) j :=
      fun j => IsLocalRing.residue_surjective _
    choose r hr using hr_ex
    have hdiff_mem : v - ∑ j : Fin d, IsLocalRing.residue R (r j) • u j ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, hv_q]
      change ∑ j : Fin d, b.repr (Submodule.Quotient.mk v) j • b j =
        Submodule.mkQ L (∑ j : Fin d, IsLocalRing.residue R (r j) • u j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hr j]
      exact congrArg (b.repr (Submodule.Quotient.mk v) j • ·) (hu j).symm
    have hΨ_eq : Ψ v = ∑ j : Fin d, IsLocalRing.residue R' (π (r j)) • w j := by
      have h0 : Ψ (v - ∑ j : Fin d, IsLocalRing.residue R (r j) • u j) = 0 :=
        (hΨ_zero_iff _).mpr hdiff_mem
      rw [map_sub, sub_eq_zero, map_sum] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun j _ => hΨ_smul (r j) (u j)
    rw [hΨ_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hrank_eq : Module.finrank (IsLocalRing.ResidueField R') (IsLocalRing.CotangentSpace R') = d := by
    rw [Module.finrank_eq_card_basis (Basis.mk hli hsp), Fintype.card_fin]
  have hker_rank : Module.finrank (IsLocalRing.ResidueField R) L = 1 :=
    finrank_span_singleton hv0_ne
  rw [hrank_eq, ← hker_rank]
  exact Submodule.finrank_quotient_add_finrank L

private noncomputable def retract_residueField_modX_maximalIdeal {R : Type} [CommRing R]
    [IsLocalRing R] {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hx2 : x ∉ (IsLocalRing.maximalIdeal R) ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    Retract (ModuleCat.of (R ⧸ Ideal.span {x}) (IsLocalRing.ResidueField (R ⧸ Ideal.span {x})))
      (ModuleCat.of (R ⧸ Ideal.span {x}) (ModX R x (IsLocalRing.maximalIdeal R))) := by
  let I : Ideal R := Ideal.span {x}
  let m := IsLocalRing.maximalIdeal R
  have hI_le : I ≤ m := (Ideal.span_singleton_le_iff_mem _).mpr hx
  let R' := R ⧸ I
  let π : R →+* R' := Ideal.Quotient.mk I
  have hunit_iff : ∀ a : R, IsUnit (π a) ↔ IsUnit a := by
    intro a
    refine ⟨fun h => ?_, fun h => h.map π⟩
    rcases h.exists_right_inv with ⟨b', hb'⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
    have hab : a * b - 1 ∈ I := Ideal.Quotient.eq.mp (by simpa [π, map_mul] using hb')
    rw [← IsLocalRing.not_mem_maximalIdeal]
    intro ham
    have h1m : (1 : R) ∈ m := by
      have := m.sub_mem (m.mul_mem_right b ham) (hI_le hab)
      simp at this
      exact this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  have hmem_m' : ∀ a : R, π a ∈ IsLocalRing.maximalIdeal R' ↔ a ∈ m := by
    intro a
    rw [← not_iff_not, IsLocalRing.not_mem_maximalIdeal, IsLocalRing.not_mem_maximalIdeal, hunit_iff]
  haveI : IsLocalHom π := ⟨fun a ha => (hunit_iff a).mp ha⟩
  let fκ : IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField R' :=
    IsLocalRing.ResidueField.map π
  let i0 : R' →ₗ[R'] ModX R x m :=
    LinearMap.toSpanSingleton R' (ModX R x m) (ModX.mk x ⟨x, hx⟩)
  have hi0_ker : IsLocalRing.maximalIdeal R' ≤ LinearMap.ker i0 := by
    intro s hs
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    have ham : a ∈ m := (hmem_m' a).mp hs
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    change (π a) • ModX.mk x (⟨x, hx⟩ : m) = 0
    rw [ModX.mk_smul_quot, ModX.mk_eq_zero]
    exact ⟨⟨a, ham⟩, Subtype.ext (mul_comm x a)⟩
  let iMap : IsLocalRing.ResidueField R' →ₗ[R'] ModX R x m :=
    Submodule.liftQ (IsLocalRing.maximalIdeal R') i0 hi0_ker
  let v0 : IsLocalRing.CotangentSpace R := Ideal.toCotangent m ⟨x, hx⟩
  have hv0_ne : v0 ≠ 0 := by
    rw [ne_eq, Ideal.toCotangent_eq_zero]
    exact hx2
  let B := Basis.ofVectorSpace (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R)
  have hB_ex : ∃ j, B.repr v0 j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv0_ne (B.repr.injective (by ext j; simp [h j]))
  let j0 := hB_ex.choose
  have hj0 : B.repr v0 j0 ≠ 0 := hB_ex.choose_spec
  let φ : IsLocalRing.CotangentSpace R →ₗ[IsLocalRing.ResidueField R] IsLocalRing.ResidueField R :=
    (B.repr v0 j0)⁻¹ • B.coord j0
  have hφ_v0 : φ v0 = 1 := by
    simp [φ, inv_mul_cancel₀ hj0]
  let r0 : m →+ IsLocalRing.ResidueField R' :=
    { toFun := fun a => fκ (φ (Ideal.toCotangent m a))
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add] }
  let rMap : ModX R x m →ₗ[R'] IsLocalRing.ResidueField R' :=
    ModX.lift x r0 (fun c a => by
      change fκ (φ (Ideal.toCotangent m (c • a))) =
        IsLocalRing.residue R' (π c) * fκ (φ (Ideal.toCotangent m a))
      have h1 : Ideal.toCotangent m (c • a) = (IsLocalRing.residue R c) • Ideal.toCotangent m a :=
        map_smul (Ideal.toCotangent m) c a
      rw [h1, map_smul, smul_eq_mul, map_mul]
      rfl)
  refine
    { i := ModuleCat.ofHom iMap
      r := ModuleCat.ofHom rMap
      retract := ?_ }
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨y', rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y'
  change rMap (iMap (IsLocalRing.residue R' (π c))) = IsLocalRing.residue R' (π c)
  have h1 : iMap (IsLocalRing.residue R' (π c)) = (π c) • ModX.mk x ⟨x, hx⟩ := rfl
  rw [h1, map_smul]
  have h2 : rMap (ModX.mk x ⟨x, hx⟩) = 1 := by
    rw [ModX.lift_mk]
    change fκ (φ v0) = 1
    rw [hφ_v0, map_one]
  rw [h2]
  change IsLocalRing.residue R' (π c) * 1 = IsLocalRing.residue R' (π c)
  rw [mul_one]

private lemma finrank_cotangentSpace_lt_of_hasProjectiveDimensionLT (n : ℕ) :
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      HasProjectiveDimensionLT (ModuleCat.of R (IsLocalRing.ResidueField R)) n →
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) < n := by
  induction n with
  | zero =>
    intro R _ _ _ hpd
    exfalso
    have hz : IsZero (ModuleCat.of R (IsLocalRing.ResidueField R)) :=
      isZero_of_hasProjectiveDimensionLT_zero
    have h10 : (𝟙 (ModuleCat.of R (IsLocalRing.ResidueField R)) : _ ⟶ _) = 0 := hz.eq_of_src _ _
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h10) (1 : IsLocalRing.ResidueField R)
    exact one_ne_zero h1
  | succ n ih =>
    cases n with
    | zero =>
      intro R _ _ _ hpd
      haveI : Projective (ModuleCat.of R (IsLocalRing.ResidueField R)) :=
        projective_of_hasProjectiveDimensionLT_one
      haveI : Module.Projective R (IsLocalRing.ResidueField R) :=
        (IsProjective.iff_projective (R := R) (P := IsLocalRing.ResidueField R)).mpr ‹_›
      let mkQ : R →ₗ[R] IsLocalRing.ResidueField R := Submodule.mkQ (IsLocalRing.maximalIdeal R)
      obtain ⟨sec, hsec⟩ := Module.projective_lifting_property mkQ LinearMap.id
        (Submodule.mkQ_surjective _)
      let e : R := 1 - sec 1
      have hem : e ∈ IsLocalRing.maximalIdeal R := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change mkQ (1 - sec 1) = 0
        rw [map_sub]
        have h1 : mkQ (sec 1) = 1 := LinearMap.congr_fun hsec 1
        rw [h1]
        exact sub_self _
      have he_ann : ∀ a ∈ IsLocalRing.maximalIdeal R, a * sec 1 = 0 := by
        intro a ha
        have hma : a • (1 : IsLocalRing.ResidueField R) = 0 := by
          change IsLocalRing.residue R a * 1 = 0
          rw [mul_one, IsLocalRing.residue_eq_zero_iff]
          exact ha
        calc
          a * sec 1 = sec (a • (1 : IsLocalRing.ResidueField R)) := (map_smul sec a 1).symm
          _ = sec 0 := by rw [hma]
          _ = 0 := map_zero sec
      have hm_bot : IsLocalRing.maximalIdeal R = ⊥ := by
        rw [eq_bot_iff]
        intro a ha
        have hae : a * sec 1 = 0 := he_ann a ha
        have hsec1_unit : IsUnit (sec 1) := by
          rw [← IsLocalRing.not_mem_maximalIdeal]
          intro hs
          have h1m : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
            have := (IsLocalRing.maximalIdeal R).add_mem hem hs
            simp [e] at this
          exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
            (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
        rcases hsec1_unit with ⟨u, hu⟩
        rw [← hu] at hae
        have : a = 0 := by
          calc
            a = a * (u : R) * (↑u⁻¹ : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
            _ = 0 * (↑u⁻¹ : R) := by rw [hae]
            _ = 0 := zero_mul _
        exact this
      have hfield : IsField R := (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hm_bot
      rw [IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mpr hfield]
      omega
    | succ n =>
      intro R _ _ _ hpd
      by_cases hfield : IsField R
      · rw [IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mpr hfield]
        omega
      · let m := IsLocalRing.maximalIdeal R
        haveI : Projective (ModuleCat.of R R) :=
          (IsProjective.iff_projective (R := R) (P := R)).mp
            (Module.Projective.of_basis (Basis.singleton Unit R))
        have hR_pd : HasProjectiveDimensionLT (ModuleCat.of R R) 1 :=
          hasProjectiveDimensionLT_one_of_projective
        have hS_m := shortExact_of_linearMaps (Submodule.subtype m) (Submodule.mkQ m)
          (Submodule.injective_subtype m) (Submodule.mkQ_surjective m) (by simp)
        have hm_pd : HasProjectiveDimensionLT (ModuleCat.of R m) (n + 1) :=
          (hS_m.hasProjectiveDimensionLT_X₃_iff n hR_pd).mp hpd
        rcases exists_regular_or_exists_ann hfield with ⟨x, hx, hx2, hx_reg⟩ | ⟨z, hz, hzm⟩
        · have hx_m : IsSMulRegular m x := fun a b hab =>
            Subtype.ext (hx_reg (congrArg Subtype.val hab))
          let I : Ideal R := Ideal.span {x}
          have hI_le : I ≤ m := (Ideal.span_singleton_le_iff_mem _).mpr hx
          have hI_ne : I ≠ ⊤ := fun htop =>
            (IsLocalRing.maximalIdeal.isMaximal R).ne_top (eq_top_iff.mpr (htop ▸ hI_le))
          haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial hI_ne
          haveI : IsLocalRing (R ⧸ I) :=
            IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
          have hmodX_pd :
              HasProjectiveDimensionLT (ModuleCat.of (R ⧸ I) (ModX R x m)) (n + 1) :=
            hasProjectiveDimensionLT_modX (n + 1) x hx_reg hx_m hm_pd
          have hret := retract_residueField_modX_maximalIdeal hx hx2
          have hres'_pd :
              HasProjectiveDimensionLT
                (ModuleCat.of (R ⧸ I) (IsLocalRing.ResidueField (R ⧸ I))) (n + 1) :=
            hret.hasProjectiveDimensionLT (n + 1)
          have hlt' := ih (R := R ⧸ I) hres'_pd
          have hdrop := cotangentSpace_finrank_quot hx hx2
          dsimp only [I] at hlt'
          omega
        · exfalso
          have hm_ne_bot : m ≠ ⊥ := by
            intro hbot
            exact hfield ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr hbot)
          haveI : Nontrivial m := by
            have : ∃ a ∈ m, a ≠ 0 := by
              by_contra h
              push_neg at h
              exact hm_ne_bot (eq_bot_iff.mpr h)
            rcases this with ⟨a, ha, ha0⟩
            exact ⟨⟨a, ha⟩, 0, fun hEq => ha0 (congrArg Subtype.val hEq)⟩
          haveI : Module.Finite R m := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
          let f : m →ₗ[R] (Fin 1 → R) :=
            { toFun := fun a _ => a.1
              map_add' := fun a b => by ext _; rfl
              map_smul' := fun r a => by ext _; rfl }
          have hf_inj : Function.Injective f := fun a b hab =>
            Subtype.ext (congrFun hab 0)
          have hf_range : LinearMap.range f ≤ m • (⊤ : Submodule R (Fin 1 → R)) := by
            rintro _ ⟨a, rfl⟩
            have : f a = a.1 • (fun _ : Fin 1 => (1 : R)) := by ext _; simp [f]
            rw [this]
            exact Submodule.smul_mem_smul a.2 Submodule.mem_top
          exact false_of_hasProjectiveDimensionLT_of_ann (n + 1) hz hzm ⟨1, f, hf_inj, hf_range⟩ hm_pd

end ModuleAlgebra

end FATEH90Helpers

/--
Suppose that \( R \) is a Noetherian local ring with maximal ideal \( \mathfrak{m} \) and residue field \( \kappa \).
In this case the projective dimension of \( \kappa \) is \( \geq \dim_{\kappa} \mathfrak{m} / \mathfrak{m}^{2} \).-/
theorem not_hasProjectiveDimensionLT_finrank_cotangentSpace {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
      ¬ CategoryTheory.HasProjectiveDimensionLT
        (ModuleCat.of R (IsLocalRing.ResidueField R))
          (Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R)) := by
  intro h
  exact lt_irrefl _ (finrank_cotangentSpace_lt_of_hasProjectiveDimensionLT _ h)
