import Mathlib

open IsLocalRing ModuleCat CategoryTheory Polynomial

instance (R : Type) [CommRing R] : CategoryTheory.HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)

/-- A Noetherian local ring $R$ is a Gorenstein ring if $\mathrm{inj}.\dim_R R < +\infty$. -/
class IsGorensteinLocalRing (R : Type) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R where
  injDim_le_infity :
    ∃ n : ℕ, ∀ i : ℕ, n ≤ i →
    Subsingleton (Abelian.Ext.{0} (of.{0} R (ResidueField R)) (of.{0} R R) i)

/-- A Noetherian ring is a Gorenstein ring if its localization at every maximal ideal is a
  Gorenstein local ring. -/
class IsGorensteinRing (R : Type) [CommRing R] : Prop extends IsNoetherianRing R where
  localization_maximal_isGorensteinLocalRing :
    ∀ m : Ideal R, (_ : m.IsMaximal) → IsGorensteinLocalRing (Localization.AtPrime m)

namespace FateX65

open CategoryTheory Abelian

/-! ### Module 1: Elementary `Abelian.Ext` toolkit in `ModuleCat.{0} R` -/

private def mkSES {R : Type} [CommRing R]
    {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hfg : g.comp f = 0) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.moduleCatMk f g hfg

private lemma mkSES_shortExact {R : Type} [CommRing R]
    {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : LinearMap.range f = LinearMap.ker g) :
    (mkSES f g (by
      ext x
      have hx : f x ∈ LinearMap.ker g := by rw [← hker]; exact ⟨x, rfl⟩
      exact hx)).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact hker
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

private lemma ext_subsingleton_of_iso_left {R : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (Y : ModuleCat.{0} R) (i : ℕ)
    (h : Subsingleton (Abelian.Ext.{0} (of.{0} R M) Y i)) :
    Subsingleton (Abelian.Ext.{0} (of.{0} R N) Y i) := by
  refine ⟨fun x y => ?_⟩
  have h1 : (Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp x (zero_add i) =
      (Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp y (zero_add i) := h.elim _ _
  have h2 := congrArg (fun z => (Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)).comp z (zero_add i)) h1
  simp only [Ext.mk₀_comp_mk₀_assoc] at h2
  have hid : ModuleCat.ofHom e.symm.toLinearMap ≫ ModuleCat.ofHom e.toLinearMap = 𝟙 _ := by
    ext z; simp
  simpa [hid] using h2

private lemma ext_subsingleton_of_iso_right {R : Type} [CommRing R]
    (X : ModuleCat.{0} R)
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (i : ℕ)
    (h : Subsingleton (Abelian.Ext.{0} X (of.{0} R M) i)) :
    Subsingleton (Abelian.Ext.{0} X (of.{0} R N) i) := by
  refine ⟨fun x y => ?_⟩
  have h1 : x.comp (Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)) (add_zero i) =
      y.comp (Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)) (add_zero i) := h.elim _ _
  have h2 := congrArg (fun z => z.comp (Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)) (add_zero i)) h1
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀] at h2
  have hid : ModuleCat.ofHom e.symm.toLinearMap ≫ ModuleCat.ofHom e.toLinearMap = 𝟙 _ := by
    ext z; simp
  simpa [hid] using h2

private lemma ext_subsingleton_of_ses {R : Type} [CommRing R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    (Y : ModuleCat.{0} R) (i : ℕ)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₁ Y i))
    (h3 : Subsingleton (Abelian.Ext.{0} S.X₃ Y i)) :
    Subsingleton (Abelian.Ext.{0} S.X₂ Y i) := by
  refine ⟨fun a b => ?_⟩
  suffices h0 : ∀ x : Abelian.Ext.{0} S.X₂ Y i, x = 0 by rw [h0 a, h0 b]
  intro x
  have hfx : (Ext.mk₀ S.f).comp x (zero_add i) = 0 := h1.elim _ _
  obtain ⟨x₃, hx₃⟩ := Ext.contravariant_sequence_exact₂ hS Y x hfx
  have hx₃0 : x₃ = 0 := h3.elim _ _
  rw [← hx₃, hx₃0, Ext.comp_zero]

private lemma ext_dimShift_succ_subsingleton {R : Type} [CommRing R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{0} R) (i : ℕ) (hi : 1 ≤ i) :
    Subsingleton (Abelian.Ext.{0} S.X₃ Y (i + 1)) ↔ Subsingleton (Abelian.Ext.{0} S.X₁ Y i) := by
  constructor
  · intro h3
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ x : Abelian.Ext.{0} S.X₁ Y i, x = 0 by rw [h0 a, h0 b]
    intro x
    have hx : hS.extClass.comp x (add_comm 1 i) = 0 := h3.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y x (add_comm 1 i) hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hx₂0 : x₂ = 0 := Ext.eq_zero_of_projective x₂
    rw [← hx₂, hx₂0, Ext.comp_zero]
  · intro h1
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ x : Abelian.Ext.{0} S.X₃ Y (i + 1), x = 0 by rw [h0 a, h0 b]
    intro x
    have hgx : (Ext.mk₀ S.g).comp x (zero_add (i + 1)) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS Y x hgx (add_comm 1 i)
    have hx₁0 : x₁ = 0 := h1.elim _ _
    rw [← hx₁, hx₁0, Ext.comp_zero]

private lemma ext1_subsingleton_iff {R : Type} [CommRing R]
    {M₁ M₂ M₃ Y : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup Y]
    [Module R M₁] [Module R M₂] [Module R M₃] [Module R Y]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : LinearMap.range f = LinearMap.ker g)
    [hP : Projective (of.{0} R M₂)] :
    Subsingleton (Abelian.Ext.{0} (of.{0} R M₃) (of.{0} R Y) 1) ↔
      ∀ φ : M₁ →ₗ[R] Y, ∃ ψ : M₂ →ₗ[R] Y, ψ.comp f = φ := by
  let S := mkSES f g (by
    ext x
    have hx : f x ∈ LinearMap.ker g := by rw [← hker]; exact ⟨x, rfl⟩
    exact hx)
  haveI : Projective S.X₂ := hP
  have hS : S.ShortExact := mkSES_shortExact f g hf hg hker
  constructor
  · intro h1 φ
    have h0 : hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1) = 0 := h1.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS (of.{0} R Y)
      (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1) h0
    let ψ : M₂ →ₗ[R] Y := (Ext.homEquiv₀ x₂).hom
    refine ⟨ψ, ?_⟩
    have hmk : Ext.mk₀ (ModuleCat.ofHom ψ) = x₂ := Ext.mk₀_homEquiv₀_apply x₂
    rw [← hmk, Ext.mk₀_comp_mk₀] at hx₂
    have heq := (Ext.mk₀_bijective (of.{0} R M₁) (of.{0} R Y)).1 hx₂
    exact congrArg ModuleCat.Hom.hom heq
  · intro hlift
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ x : Abelian.Ext.{0} (of.{0} R M₃) (of.{0} R Y) 1, x = 0 by rw [h0 a, h0 b]
    intro x
    have hgx : (Ext.mk₀ S.g).comp x (zero_add 1) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS (of.{0} R Y) x hgx (add_zero 1)
    obtain ⟨ψ, hψ⟩ := hlift (Ext.homEquiv₀ x₁).hom
    have hfac : (Ext.mk₀ S.f).comp (Ext.mk₀ (ModuleCat.ofHom ψ)) (zero_add 0) = x₁ := by
      rw [Ext.mk₀_comp_mk₀]
      have : S.f ≫ ModuleCat.ofHom ψ = Ext.homEquiv₀ x₁ := by
        ext z; exact congrArg (fun l => l z) hψ
      rw [this, Ext.mk₀_homEquiv₀_apply]
    rw [← hx₁, ← hfac, ShortComplex.ShortExact.extClass_comp_assoc]

/-! ### Module 1b: `R`-module structure on `Ext` and commutativity of scalar multiplication -/

private noncomputable def extRightModule {R : Type} [CommRing R]
    (X Y : ModuleCat.{0} R) (i : ℕ) : Module R (Abelian.Ext.{0} X Y i) where
  smul r e := e.comp (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero i)
  one_smul e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom ((1 : R) • LinearMap.id))) (add_zero i) = e
    have h1 : ModuleCat.ofHom ((1 : R) • (LinearMap.id : Y →ₗ[R] Y)) = 𝟙 Y := by ext z; simp
    rw [h1, Ext.comp_mk₀_id]
  mul_smul r s e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom ((r * s) • LinearMap.id))) (add_zero i) =
      (e.comp (Ext.mk₀ (ModuleCat.ofHom (s • LinearMap.id))) (add_zero i)).comp
        (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero i)
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    congr 2
    ext z
    change (r * s) • z = r • (s • z)
    exact mul_smul r s z
  smul_zero r := by
    change (0 : Abelian.Ext.{0} X Y i).comp _ _ = 0
    exact Ext.zero_comp X i _ i (add_zero i)
  smul_add r e₁ e₂ := by
    change (e₁ + e₂).comp _ _ = e₁.comp _ _ + e₂.comp _ _
    exact Ext.add_comp _ _ _ _
  add_smul r s e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom ((r + s) • LinearMap.id))) (add_zero i) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero i) +
      e.comp (Ext.mk₀ (ModuleCat.ofHom (s • LinearMap.id))) (add_zero i)
    have hadd : ModuleCat.ofHom ((r + s) • (LinearMap.id : Y →ₗ[R] Y)) =
        ModuleCat.ofHom (r • LinearMap.id) + ModuleCat.ofHom (s • LinearMap.id) := by
      ext z; simp [add_smul]
    rw [hadd, Ext.mk₀_add, Ext.comp_add]
  zero_smul e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom ((0 : R) • LinearMap.id))) (add_zero i) = 0
    have h0 : ModuleCat.ofHom ((0 : R) • (LinearMap.id : Y →ₗ[R] Y)) = 0 := by ext z; simp
    rw [h0, Ext.mk₀_zero, Ext.comp_zero]

private lemma ext_smul_comm {R : Type} [CommRing R] (x : R)
    (X Y : ModuleCat.{0} R) (i : ℕ) (e : Abelian.Ext.{0} X Y i) :
    (Ext.mk₀ (ModuleCat.ofHom (x • LinearMap.id))).comp e (zero_add i) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (x • LinearMap.id))) (add_zero i) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  apply Ext.ext
  rw [Ext.comp_hom, Ext.comp_hom, Ext.mk₀_hom, Ext.mk₀_hom,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  -- Represent e.hom via DerivedCategory.right_fac_of_isStrictlyLE on shift -(i:ℤ)
  let sX := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj X
  let sY := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj Y
  let μC (K : CochainComplex (ModuleCat.{0} R) ℤ) : K ⟶ K :=
    { f := fun n => ModuleCat.ofHom (x • LinearMap.id)
      comm' := fun n m _ => by ext z; simp }
  have hμ_nat : ∀ {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L),
      μC K ≫ f = f ≫ μC L := fun f => by
    ext n z; simp [μC]
  have hμ_shift : ∀ (K : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ),
      (μC K)⟦a⟧' = μC (K⟦a⟧) := fun K a => by
    ext n z; rfl
  -- Obtain a roof representing the shifted morphism in DerivedCategory
  let φ : DerivedCategory.Q.obj sX ⟶ DerivedCategory.Q.obj (sY⟦(i : ℤ)⟧) :=
    (((SingleFunctors.evaluation _ _ 0).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{0} R))).inv.app X) ≫
    e.hom ≫
    (((SingleFunctors.evaluation _ _ 0).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{0} R))).hom.app Y)⟦(i : ℤ)⟧' ≫
    (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY
  obtain ⟨K, _, π, hπ, g, hφ⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE (C := ModuleCat.{0} R) φ 0
  have hμ_inv : DerivedCategory.Q.map (μC sX) ≫ inv (DerivedCategory.Q.map π) =
      inv (DerivedCategory.Q.map π) ≫ DerivedCategory.Q.map (μC K) := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← Functor.map_comp, hμ_nat, Functor.map_comp,
      IsIso.inv_hom_id_assoc]
  have hμ_φ : DerivedCategory.Q.map (μC sX) ≫ φ = φ ≫ DerivedCategory.Q.map (μC (sY⟦(i : ℤ)⟧)) := by
    rw [hφ, Category.assoc, ← Category.assoc (DerivedCategory.Q.map (μC sX)), hμ_inv,
      Category.assoc, ← Functor.map_comp, hμ_nat, Functor.map_comp]
  -- Transport back through the singleFunctorsPostcompQIso and commShiftIso
  let eIso := (SingleFunctors.evaluation (ModuleCat.{0} R) (DerivedCategory (ModuleCat.{0} R)) 0).mapIso
    (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{0} R))
  have hμ_sX : DerivedCategory.Q.map (μC sX) =
      eIso.inv.app X ≫
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
      eIso.hom.app X := by
    have h := eIso.hom.naturality (ModuleCat.ofHom (x • LinearMap.id) : X ⟶ X)
    have hmap : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (ModuleCat.ofHom (x • LinearMap.id) : X ⟶ X) = μC sX := by
      ext n z
      by_cases hn : n = 0
      · subst hn; rfl
      · have hzero : Limits.IsZero (sX.X n) := by
          dsimp [sX]; exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
        exact congrArg (fun (f : sX.X n ⟶ sX.X n) => f z) (hzero.eq_of_tgt _ _)
    rw [← hmap]
    have h' : (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
        eIso.hom.app X =
        eIso.hom.app X ≫ DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (ModuleCat.ofHom (x • LinearMap.id))) := h
    rw [← Category.assoc]
    have hinv : eIso.inv.app X ≫ (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map
        (ModuleCat.ofHom (x • LinearMap.id)) ≫ eIso.hom.app X =
        eIso.inv.app X ≫ eIso.hom.app X ≫ DerivedCategory.Q.map
          ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id))) := by
      rw [h']
    rw [Category.assoc, hinv, Iso.inv_hom_id_app_assoc]
  have hμ_sY : DerivedCategory.Q.map (μC (sY⟦(i : ℤ)⟧)) =
      (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
      (eIso.inv.app Y ≫
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
      eIso.hom.app Y)⟦(i : ℤ)⟧' ≫
      (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY := by
    have h1 := eIso.hom.naturality (ModuleCat.ofHom (x • LinearMap.id) : Y ⟶ Y)
    have hmap : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (ModuleCat.ofHom (x • LinearMap.id) : Y ⟶ Y) = μC sY := by
      ext n z
      by_cases hn : n = 0
      · subst hn; rfl
      · have hzero : Limits.IsZero (sY.X n) := by
          dsimp [sY]; exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
        exact congrArg (fun (f : sY.X n ⟶ sY.X n) => f z) (hzero.eq_of_tgt _ _)
    have h2 : DerivedCategory.Q.map (μC sY) =
        eIso.inv.app Y ≫
        (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
        eIso.hom.app Y := by
      rw [← hmap]
      have h1' : (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
          eIso.hom.app Y =
          eIso.hom.app Y ≫ DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
            (ModuleCat.ofHom (x • LinearMap.id))) := h1
      rw [h1', Iso.inv_hom_id_app_assoc]
    rw [← h2, ← hμ_shift sY (i : ℤ)]
    have hcomm := (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.naturality (μC sY)
    have hcomm' : DerivedCategory.Q.map ((μC sY)⟦(i : ℤ)⟧') ≫
        (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY =
        (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
        (DerivedCategory.Q.map (μC sY))⟦(i : ℤ)⟧' := hcomm
    calc
      DerivedCategory.Q.map ((μC sY)⟦(i : ℤ)⟧')
          = DerivedCategory.Q.map ((μC sY)⟦(i : ℤ)⟧') ≫
            ((DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
            (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY) := by
              rw [Iso.hom_inv_id_app]; exact (Category.comp_id _).symm
      _ = (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
            (DerivedCategory.Q.map (μC sY))⟦(i : ℤ)⟧' ≫
            (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY := by
              rw [← Category.assoc, hcomm', Category.assoc]
  have hμ_φ' : eIso.inv.app X ≫
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
      e.hom ≫ (eIso.hom.app Y)⟦(i : ℤ)⟧' ≫ (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY =
      eIso.inv.app X ≫ e.hom ≫
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)))⟦(i : ℤ)⟧' ≫
      (eIso.hom.app Y)⟦(i : ℤ)⟧' ≫ (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY := by
    rw [hμ_sX, hμ_sY] at hμ_φ
    calc
      eIso.inv.app X ≫
        (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
        e.hom ≫ (eIso.hom.app Y)⟦(i : ℤ)⟧' ≫ (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY
          = (eIso.inv.app X ≫
              (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
              eIso.hom.app X) ≫ φ := by
            dsimp only [φ, eIso]
            simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
      _ = φ ≫
            ((DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
              (eIso.inv.app Y ≫
                (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
                eIso.hom.app Y)⟦(i : ℤ)⟧' ≫
              (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY) := hμ_φ
      _ = eIso.inv.app X ≫ e.hom ≫
          ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)))⟦(i : ℤ)⟧' ≫
          (eIso.hom.app Y)⟦(i : ℤ)⟧' ≫ (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY := by
            dsimp only [φ, eIso]
            simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
            rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
              Iso.hom_inv_id_app_assoc, Functor.map_comp_assoc]
  have h1 := (cancel_epi (eIso.inv.app X)).mp hμ_φ'
  have h2 := (cancel_mono ((DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY)).mp
    (by simpa only [← Category.assoc] using h1)
  have h3 := (cancel_mono ((eIso.hom.app Y)⟦(i : ℤ)⟧')).mp
    (by simpa only [← Category.assoc] using h2)
  exact h3

/-! ### Module 2: Vanishing of `Ext^i_A(M, A)` for f.g. `M` over a Gorenstein local ring -/

private lemma ext_fg_of_noetherian {A : Type} [CommRing A] [IsNoetherianRing A] :
    ∀ (i : ℕ), 1 ≤ i →
      ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
        @Module.Finite A (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) i) _ _
          (extRightModule (of.{0} A M) (of.{0} A A) i) := by
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  induction k with
  | zero =>
    intro M _ _ _
    letI : Module A (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) 1) :=
      extRightModule (of.{0} A M) (of.{0} A A) 1
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := A) (M := M)
    let g : (Fin n → A) →ₗ[A] M := Fintype.linearCombination A f
    have hg : Function.Surjective g := by
      intro m
      have hm : m ∈ Submodule.span A (Set.range f) := hf ▸ trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      rcases hm with ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      simp [g, Fintype.linearCombination_apply, Finsupp.sum_fintype]
    let K := LinearMap.ker g
    let S := mkSES K.subtype g (by ext x; exact x.2)
    have hS : S.ShortExact := mkSES_shortExact K.subtype g Subtype.val_injective hg
      (by simp [K])
    haveI : Projective S.X₂ := ModuleCat.projective_of_free (Pi.basisFun A (Fin n))
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    -- Hom_A(K, A) is finitely generated over A
    have hHomFG : Module.Finite A (K →ₗ[A] A) := by
      obtain ⟨m, u, hu⟩ := Module.Finite.exists_fin (R := A) (M := K)
      let p : (Fin m → A) →ₗ[A] K := Fintype.linearCombination A u
      have hp : Function.Surjective p := by
        intro x
        have hx : x ∈ Submodule.span A (Set.range u) := hu ▸ trivial
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
        rcases hx with ⟨c, rfl⟩
        exact ⟨c, by simp [p, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
      let inj : (K →ₗ[A] A) →ₗ[A] ((Fin m → A) →ₗ[A] A) := LinearMap.lcomp A A p
      have hinj : Function.Injective inj := fun φ₁ φ₂ h => by
        ext x; obtain ⟨y, rfl⟩ := hp x; exact congrArg (fun l => l y) h
      haveI : Module.Finite A ((Fin m → A) →ₗ[A] A) := Module.Finite.linearMap A A (Fin m → A) A
      exact Module.Finite.of_injective inj hinj
    -- Surjective A-linear map (K →ₗ[A] A) → Ext (of A M) (of A A) 1
    let δ : (K →ₗ[A] A) →ₗ[A] Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) 1 :=
      { toFun := fun φ => hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1)
        map_add' := fun φ₁ φ₂ => by
          have hadd : ModuleCat.ofHom (φ₁ + φ₂) = ModuleCat.ofHom φ₁ + ModuleCat.ofHom φ₂ := rfl
          rw [hadd, Ext.mk₀_add, Ext.comp_add]
        map_smul' := fun r φ => by
          change hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (r • φ))) (add_zero 1) =
            (hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1)).comp
              (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero 1)
          rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
          congr 2 }
    have hδ_surj : Function.Surjective δ := by
      intro e
      have hge : (Ext.mk₀ S.g).comp e (zero_add 1) = 0 := Ext.eq_zero_of_projective _
      obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS (of.{0} A A) e hge (add_zero 1)
      refine ⟨(Ext.homEquiv₀ x₁).hom, ?_⟩
      change hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (Ext.homEquiv₀ x₁).hom)) (add_zero 1) = e
      rw [ModuleCat.ofHom_hom, Ext.mk₀_homEquiv₀_apply, hx₁]
    exact Module.Finite.of_surjective δ hδ_surj
  | succ k ih =>
    intro M _ _ _
    letI : Module A (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) (k + 2)) :=
      extRightModule (of.{0} A M) (of.{0} A A) (k + 2)
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := A) (M := M)
    let g : (Fin n → A) →ₗ[A] M := Fintype.linearCombination A f
    have hg : Function.Surjective g := by
      intro m
      have hm : m ∈ Submodule.span A (Set.range f) := hf ▸ trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      rcases hm with ⟨c, rfl⟩
      exact ⟨c, by simp [g, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
    let K := LinearMap.ker g
    let S := mkSES K.subtype g (by ext x; exact x.2)
    have hS : S.ShortExact := mkSES_shortExact K.subtype g Subtype.val_injective hg (by simp [K])
    haveI : Projective S.X₂ := ModuleCat.projective_of_free (Pi.basisFun A (Fin n))
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    letI : Module A (Abelian.Ext.{0} (of.{0} A K) (of.{0} A A) (k + 1)) :=
      extRightModule (of.{0} A K) (of.{0} A A) (k + 1)
    haveI : Module.Finite A (Abelian.Ext.{0} (of.{0} A K) (of.{0} A A) (k + 1)) :=
      ih (Nat.succ_pos k) K
    let δ : Abelian.Ext.{0} (of.{0} A K) (of.{0} A A) (k + 1) →ₗ[A]
        Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) (k + 2) :=
      { toFun := fun e => hS.extClass.comp e (add_comm 1 (k + 1))
        map_add' := fun e₁ e₂ => Ext.comp_add _ _ _ _
        map_smul' := fun r e => by
          change hS.extClass.comp (e.comp (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero _))
            (add_comm 1 (k + 1)) =
            (hS.extClass.comp e (add_comm 1 (k + 1))).comp
              (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero _)
          rw [Ext.comp_assoc_of_third_deg_zero] }
    have hδ_surj : Function.Surjective δ := by
      intro e
      have hge : (Ext.mk₀ S.g).comp e (zero_add (k + 2)) = 0 := Ext.eq_zero_of_projective _
      exact Ext.contravariant_sequence_exact₃ hS (of.{0} A A) e hge (add_comm 1 (k + 1))
    exact Module.Finite.of_surjective δ hδ_surj

private lemma prime_filtration_ext {A : Type} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (i : ℕ)
    (hP : ∀ q : Ideal A, q.IsPrime → I ≤ q →
      Subsingleton (Abelian.Ext.{0} (of.{0} A (A ⧸ q)) (of.{0} A A) i))
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hI : ∀ a ∈ I, ∀ m : M, a • m = 0) :
    Subsingleton (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) i) := by
  haveI : IsNoetherian A M := isNoetherian_of_isNoetherianRing_of_finite A M
  have hquot : ∀ N : Submodule A M,
      Subsingleton (Abelian.Ext.{0} (of.{0} A (M ⧸ N)) (of.{0} A A) i) := by
    intro N
    induction N using WellFoundedGT.induction with
    | ind N ih =>
      by_cases htop : N = ⊤
      · subst htop
        have hzero : Subsingleton (M ⧸ (⊤ : Submodule A M)) :=
          (Submodule.Quotient.subsingleton_iff _).mpr (fun _ => trivial)
        refine ⟨fun a b => ?_⟩
        have h0 : (0 : ModuleCat.of.{0} A (M ⧸ (⊤ : Submodule A M)) ⟶
            ModuleCat.of.{0} A (M ⧸ (⊤ : Submodule A M))) = 𝟙 _ := by
          ext z; exact Subsingleton.elim _ _
        have ha : a = 0 := by rw [← Ext.mk₀_id_comp a, ← h0, Ext.mk₀_zero, Ext.zero_comp]
        have hb : b = 0 := by rw [← Ext.mk₀_id_comp b, ← h0, Ext.mk₀_zero, Ext.zero_comp]
        rw [ha, hb]
      · haveI : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_of_lt_top N (lt_top_iff_ne_top.mpr htop)
        obtain ⟨q, hq⟩ := associatedPrimes.nonempty A (M ⧸ N)
        rcases hq with ⟨hq_prime, y, hq_eq⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
        have hIq : I ≤ q := by
          intro a ha
          rw [hq_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          rw [← Submodule.Quotient.mk_smul, hI a ha x, Submodule.Quotient.mk_zero]
        let N' : Submodule A M := N ⊔ Submodule.span A {x}
        have hNlt : N < N' := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro heq
          have hxN : x ∈ N := by
            rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
          have hy0 : Submodule.Quotient.mk (p := N) x = 0 :=
            (Submodule.Quotient.mk_eq_zero N).mpr hxN
          have hqtop : q = ⊤ := by
            rw [hq_eq, hy0, eq_top_iff]
            intro a _
            rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_zero]
          exact hq_prime.ne_top hqtop
        -- Short exact sequence 0 → A/q → M/N → M/N' → 0
        let f : (A ⧸ q) →ₗ[A] (M ⧸ N) :=
          Submodule.liftQ q (LinearMap.toSpanSingleton A (M ⧸ N) (Submodule.Quotient.mk x)) (by
            intro a ha
            rw [hq_eq] at ha
            exact ha)
        have hf_inj : Function.Injective f := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro z hz
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective q z
          have ha : a • Submodule.Quotient.mk (p := N) x = 0 := hz
          have haq : a ∈ q := by rw [hq_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]; exact ha
          exact (Submodule.Quotient.mk_eq_zero q).mpr haq
        let g : (M ⧸ N) →ₗ[A] (M ⧸ N') := Submodule.factor le_sup_left
        have hg_surj : Function.Surjective g := Submodule.factor_surjective le_sup_left
        have hker : LinearMap.range f = LinearMap.ker g := by
          ext z
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N z
          have hgmk : g (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := rfl
          rw [LinearMap.mem_range, LinearMap.mem_ker, hgmk, Submodule.Quotient.mk_eq_zero]
          simp only [N', Submodule.mem_sup, Submodule.mem_span_singleton]
          constructor
          · rintro ⟨w, hw⟩
            obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective q w
            have heq : a • Submodule.Quotient.mk (p := N) x = Submodule.Quotient.mk m := hw
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at heq
            exact ⟨m - a • x, by simpa using N.neg_mem heq, a • x, ⟨a, rfl⟩, by abel⟩
          · rintro ⟨n, hn, _, ⟨a, rfl⟩, hsum⟩
            refine ⟨Submodule.Quotient.mk a, ?_⟩
            change a • Submodule.Quotient.mk (p := N) x = Submodule.Quotient.mk m
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
            have : a • x - m = -n := by rw [← hsum]; abel
            rw [this]; exact N.neg_mem hn
        let S := mkSES f g (LinearMap.ext fun z => by
          have hz : f z ∈ LinearMap.ker g := by rw [← hker]; exact ⟨z, rfl⟩
          exact hz)
        have hS : S.ShortExact := mkSES_shortExact f g hf_inj hg_surj hker
        exact ext_subsingleton_of_ses hS (of.{0} A A) i (hP q hq_prime hIq) (ih N' hNlt)
  exact ext_subsingleton_of_iso_left (Submodule.quotEquivOfEqBot ⊥ rfl) (of.{0} A A) i (hquot ⊥)

private lemma gorensteinLocal_ext_fg_vanish {A : Type} [CommRing A] [hA : IsGorensteinLocalRing A] :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      ∀ i : ℕ, n ≤ i → Subsingleton (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) i) := by
  obtain ⟨n₀, hn₀⟩ := IsGorensteinLocalRing.injDim_le_infity (R := A)
  refine ⟨max n₀ 1, le_max_right _ _, ?_⟩
  have hprime : ∀ p : Ideal A, p.IsPrime →
      ∀ i : ℕ, max n₀ 1 ≤ i → Subsingleton (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i) := by
    intro p
    induction p using WellFoundedGT.induction with
    | ind p ih =>
      intro hp i hi
      by_cases hmax : p = IsLocalRing.maximalIdeal A
      · subst hmax
        exact hn₀ i (le_trans (le_max_left _ _) hi)
      · have hlt : p < IsLocalRing.maximalIdeal A :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) hmax
        obtain ⟨x, hx_m, hx_p⟩ := SetLike.exists_of_lt hlt
        let J : Ideal A := p ⊔ Ideal.span {x}
        have hpltJ : p < J :=
          lt_of_le_of_ne le_sup_left fun heq =>
            hx_p (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
        have hJ_vanish : ∀ j : ℕ, max n₀ 1 ≤ j →
            Subsingleton (Abelian.Ext.{0} (of.{0} A (A ⧸ J)) (of.{0} A A) j) := by
          intro j hj
          refine prime_filtration_ext J j (fun q hq hJq => ih q (lt_of_lt_of_le hpltJ hJq) hq j hj)
            (A ⧸ J) (fun a ha m => ?_)
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective J m
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact J.mul_mem_right b ha
        -- Short exact sequence 0 → A/p --(· x)--> A/p → A/J → 0
        let mulX : (A ⧸ p) →ₗ[A] (A ⧸ p) := x • LinearMap.id
        have hmulX_inj : Function.Injective mulX := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro z hz
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p z
          have hxa : x * a ∈ p := by
            have : x • Submodule.Quotient.mk (p := p) a = 0 := hz
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
            exact this
          have hap : a ∈ p := (hp.mem_or_mem hxa).resolve_left hx_p
          exact (Submodule.Quotient.mk_eq_zero p).mpr hap
        let proj : (A ⧸ p) →ₗ[A] (A ⧸ J) := Submodule.factor le_sup_left
        have hproj_surj : Function.Surjective proj := Submodule.factor_surjective le_sup_left
        have hker : LinearMap.range mulX = LinearMap.ker proj := by
          ext z
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p z
          have hpmk : proj (Submodule.Quotient.mk a) = Submodule.Quotient.mk a := rfl
          rw [LinearMap.mem_range, LinearMap.mem_ker, hpmk, Submodule.Quotient.mk_eq_zero]
          simp only [J, Submodule.mem_sup, Ideal.mem_span_singleton]
          constructor
          · rintro ⟨w, hw⟩
            obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective p w
            have heq : x • Submodule.Quotient.mk (p := p) b = Submodule.Quotient.mk a := hw
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at heq
            exact ⟨a - x * b, by simpa using p.neg_mem heq, x * b, ⟨b, rfl⟩, by ring⟩
          · rintro ⟨u, hu, _, ⟨b, rfl⟩, hsum⟩
            refine ⟨Submodule.Quotient.mk b, ?_⟩
            change x • Submodule.Quotient.mk (p := p) b = Submodule.Quotient.mk a
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
            have : x • b - a = -u := by rw [smul_eq_mul, ← hsum]; ring
            rw [this]; exact p.neg_mem hu
        let S := mkSES mulX proj (LinearMap.ext fun z => by
          have hz : mulX z ∈ LinearMap.ker proj := by rw [← hker]; exact ⟨z, rfl⟩
          exact hz)
        have hS : S.ShortExact := mkSES_shortExact mulX proj hmulX_inj hproj_surj hker
        -- Apply Nakayama to E = Ext^i_A(A/p, A)
        letI : Module A (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i) :=
          extRightModule (of.{0} A (A ⧸ p)) (of.{0} A A) i
        haveI : Module.Finite A (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i) :=
          ext_fg_of_noetherian i (le_trans (le_max_right _ _) hi) (A ⧸ p)
        have hsurj_x : ∀ e : Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i,
            ∃ e', x • e' = e := by
          intro e
          have h0 : hS.extClass.comp e (add_comm 1 i) = 0 :=
            (hJ_vanish (i + 1) (by omega)).elim _ _
          obtain ⟨e', he'⟩ := Ext.contravariant_sequence_exact₁ hS (of.{0} A A) e (add_comm 1 i) h0
          refine ⟨e', ?_⟩
          change e'.comp (Ext.mk₀ (ModuleCat.ofHom (x • LinearMap.id))) (add_zero i) = e
          rw [← ext_smul_comm]
          exact he'
        have htop_le : (⊤ : Submodule A (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i)) ≤
            IsLocalRing.maximalIdeal A • ⊤ := by
          intro e _
          obtain ⟨e', rfl⟩ := hsurj_x e
          exact Submodule.smul_mem_smul hx_m trivial
        have hbot : (⊤ : Submodule A (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i)) = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal A) ⊤
            (Module.Finite.fg_top) htop_le (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
        refine ⟨fun a b => ?_⟩
        have ha : a = 0 := by
          have : a ∈ (⊥ : Submodule A _) := hbot ▸ trivial
          exact this
        have hb : b = 0 := by
          have : b ∈ (⊥ : Submodule A _) := hbot ▸ trivial
          exact this
        rw [ha, hb]
  intro M _ _ _ i hi
  exact prime_filtration_ext ⊥ i (fun q hq _ => hprime q hq i hi) M (fun a ha m => by
    rw [Ideal.mem_bot.mp ha, zero_smul])

/-! ### Module 3: Localization of a Gorenstein local ring at any prime ideal -/

private noncomputable def localizedFinFreeEquiv {A : Type} [CommRing A]
    (S : Submonoid A) (r : ℕ) :
    LocalizedModule S (Fin r → A) ≃ₗ[Localization S] (Fin r → Localization S) := by
  let As := Localization S
  let f : (Fin r → A) →ₗ[A] (Fin r → As) :=
    { toFun := fun v j => algebraMap A As (v j)
      map_add' := fun u v => by ext j; simp
      map_smul' := fun a v => by ext j; simp [Algebra.smul_def] }
  have hunit : ∀ s : S, IsUnit ((algebraMap A (Module.End A (Fin r → As))) (s : A)) := fun s => by
    rw [Module.End.isUnit_iff]
    constructor
    · intro u v huv
      ext j
      have h := congrFun huv j
      simp only [Module.algebraMap_end_apply, Pi.smul_apply, Algebra.smul_def] at h
      exact (IsLocalization.map_units As s).mul_left_cancel h
    · intro w
      refine ⟨fun j => IsLocalization.mk' As 1 s * w j, ?_⟩
      ext j
      simp only [Module.algebraMap_end_apply, Pi.smul_apply, Algebra.smul_def]
      rw [← mul_assoc, IsLocalization.mk'_spec', map_one, one_mul]
  let fwd : LocalizedModule S (Fin r → A) →ₗ[As] (Fin r → As) :=
    (IsLocalizedModule.lift S (LocalizedModule.mkLinearMap S (Fin r → A)) f hunit)
      |>.extendScalarsOfIsLocalization S As
  let bwd : (Fin r → As) →ₗ[As] LocalizedModule S (Fin r → A) :=
    { toFun := fun w => ∑ j : Fin r, w j • LocalizedModule.mk (Pi.single j (1 : A)) 1
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_smul, Finset.smul_sum] }
  refine LinearEquiv.ofLinear fwd bwd ?_ ?_
  · ext w j
    have h1 : ∀ i : Fin r, fwd (LocalizedModule.mk (Pi.single i (1 : A)) 1) =
        (Pi.single i (1 : As) : Fin r → As) := by
      intro i
      have hmk : fwd (LocalizedModule.mk (Pi.single i (1 : A)) 1) = f (Pi.single i (1 : A)) :=
        IsLocalizedModule.lift_apply S (LocalizedModule.mkLinearMap S (Fin r → A)) f hunit _
      rw [hmk]
      ext t
      by_cases ht : t = i
      · subst ht; simp [f, Pi.single_eq_same]
      · simp [f, Pi.single_eq_of_ne ht]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [h1 j, Pi.single_eq_same, mul_one]
    · intro i _ hij; rw [h1 i, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · ext x
    refine LocalizedModule.induction_on (fun v s => ?_) x
    have hmk : fwd (LocalizedModule.mk v s) = (IsLocalization.mk' As 1 s) • f v := by
      have hs : (algebraMap A As (s : A)) • fwd (LocalizedModule.mk v s) = f v := by
        rw [← map_smul]
        have hsm : (algebraMap A As (s : A)) • LocalizedModule.mk v s = LocalizedModule.mk v 1 := by
          rw [show algebraMap A As (s : A) = Localization.mk (s : A) 1 from rfl,
            LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
          exact ⟨1, by simp [Submonoid.smul_def]⟩
        rw [hsm]
        exact IsLocalizedModule.lift_apply S (LocalizedModule.mkLinearMap S (Fin r → A)) f hunit v
      ext j
      have hj := congrFun hs j
      simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
      apply (IsLocalization.map_units As s).mul_left_cancel
      rw [hj, ← mul_assoc, IsLocalization.mk'_spec', map_one, one_mul]
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [hmk]
    simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, f]
    have hsum : ∑ j : Fin r,
        (IsLocalization.mk' As 1 s * algebraMap A As (v j)) •
          (LocalizedModule.mk (Pi.single j (1 : A)) (1 : S) : LocalizedModule S (Fin r → A)) =
        (IsLocalization.mk' As 1 s) •
          (LocalizedModule.mk (∑ j : Fin r, v j • (Pi.single j (1 : A) : Fin r → A)) (1 : S) :
            LocalizedModule S (Fin r → A)) := by
      have hmksum : (LocalizedModule.mk (∑ j : Fin r, v j • (Pi.single j (1 : A) : Fin r → A)) (1 : S) :
          LocalizedModule S (Fin r → A)) =
          ∑ j : Fin r, LocalizedModule.mk (v j • (Pi.single j (1 : A) : Fin r → A)) (1 : S) :=
        map_sum (LocalizedModule.mkLinearMap S (Fin r → A)) _ _
      rw [hmksum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul, show algebraMap A As (v j) = Localization.mk (v j) 1 from rfl,
        LocalizedModule.mk_smul_mk, one_mul]
    rw [hsum]
    have hv : ∑ j : Fin r, v j • (Pi.single j (1 : A) : Fin r → A) = v := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hij; rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hv, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_smul, mul_one]

private lemma localizedMap_mk {A : Type} [CommRing A] (S : Submonoid A)
    {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [Module A M₁] [Module A M₂]
    (g : M₁ →ₗ[A] M₂) (x : M₁) (s : S) :
    (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) (Localization S) g) (LocalizedModule.mk x s) =
      LocalizedModule.mk (g x) s := by
  let fS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
    (LocalizedModule.mkLinearMap S M₂) (Localization S) g
  have h1 : (algebraMap A (Localization S) (s : A)) • fS (LocalizedModule.mk x s) =
      LocalizedModule.mk (g x) 1 := by
    rw [← map_smul]
    have hsm : (algebraMap A (Localization S) (s : A)) • LocalizedModule.mk x s =
        LocalizedModule.mk x 1 := by
      rw [show algebraMap A (Localization S) (s : A) = Localization.mk (s : A) 1 from rfl,
        LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
      exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [hsm]
    exact IsLocalizedModule.map_apply S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) g x
  have h2 : (IsLocalization.mk' (Localization S) 1 s) •
      ((algebraMap A (Localization S) (s : A)) • fS (LocalizedModule.mk x s)) =
      (IsLocalization.mk' (Localization S) 1 s) • LocalizedModule.mk (g x) 1 := congrArg _ h1
  rw [← mul_smul, mul_comm, IsLocalization.mk'_spec', map_one, one_smul] at h2
  rw [h2, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_smul, mul_one]

private lemma localizedMap_inj {A : Type} [CommRing A] (S : Submonoid A)
    {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [Module A M₁] [Module A M₂]
    (g : M₁ →ₗ[A] M₂) (hg : Function.Injective g) :
    Function.Injective (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) (Localization S) g) := by
  intro x y hxy
  rw [← sub_eq_zero] at hxy ⊢
  rw [← map_sub] at hxy
  revert hxy
  refine LocalizedModule.induction_on (fun m s h => ?_) (x - y)
  rw [localizedMap_mk] at h
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h ⊢
  rcases h with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  simp only [one_smul, smul_zero] at hu ⊢
  apply hg
  simpa [map_smul, map_zero] using hu

private lemma localizedMap_surj {A : Type} [CommRing A] (S : Submonoid A)
    {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [Module A M₁] [Module A M₂]
    (g : M₁ →ₗ[A] M₂) (hg : Function.Surjective g) :
    Function.Surjective (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) (Localization S) g) := by
  intro y
  refine LocalizedModule.induction_on (fun m s => ?_) y
  obtain ⟨v, rfl⟩ := hg m
  exact ⟨LocalizedModule.mk v s, localizedMap_mk S g v s⟩

private lemma localizedMap_range_eq_ker {A : Type} [CommRing A] (S : Submonoid A)
    {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module A M₁] [Module A M₂] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃) (hfg : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) (Localization S) f) =
    LinearMap.ker (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₂)
      (LocalizedModule.mkLinearMap S M₃) (Localization S) g) := by
  have hex := LocalizedModule.map_exact S f g (LinearMap.exact_iff.mpr hfg.symm)
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  exact (hex y).symm

private lemma ext1_localized_vanish_core {A : Type} [CommRing A] [IsNoetherianRing A]
    (S : Submonoid A) (r : ℕ) (K M : Type)
    [AddCommGroup K] [Module A K] [Module.Finite A K]
    [AddCommGroup M] [Module A M]
    (f : K →ₗ[A] (Fin r → A)) (g : (Fin r → A) →ₗ[A] M)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : LinearMap.range f = LinearMap.ker g)
    (hM : Subsingleton (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) 1)) :
    Subsingleton (Abelian.Ext.{0} (of.{0} (Localization S) (LocalizedModule S M))
      (of.{0} (Localization S) (Localization S)) 1) := by
  let As := Localization S
  haveI : Projective (of.{0} A (Fin r → A)) := ModuleCat.projective_of_free (Pi.basisFun A (Fin r))
  have hliftA : ∀ φ : K →ₗ[A] A, ∃ ψ : (Fin r → A) →ₗ[A] A, ψ.comp f = φ :=
    (ext1_subsingleton_iff f g hf hg hker).mp hM
  let fS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S K)
    (LocalizedModule.mkLinearMap S (Fin r → A)) (Localization S) f
  let gS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
    (LocalizedModule.mkLinearMap S M) (Localization S) g
  have hfS_inj : Function.Injective fS := localizedMap_inj S f hf
  have hgS_surj : Function.Surjective gS := localizedMap_surj S g hg
  have hkerS : LinearMap.range fS = LinearMap.ker gS := localizedMap_range_eq_ker S f g hker
  haveI : Projective (of.{0} (Localization S) (LocalizedModule S (Fin r → A))) :=
    ModuleCat.projective_of_free ((Pi.basisFun (Localization S) (Fin r)).map
      (localizedFinFreeEquiv S r).symm)
  rw [ext1_subsingleton_iff (Y := Localization S) fS gS hfS_inj hgS_surj hkerS]
  intro Φ
  obtain ⟨m, genK, hgenK⟩ := Module.Finite.exists_fin (R := A) (M := K)
  let pK : (Fin m → A) →ₗ[A] K := Fintype.linearCombination A genK
  have hpK : Function.Surjective pK := by
    intro x
    have hx : x ∈ Submodule.span A (Set.range genK) := hgenK ▸ trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, rfl⟩
    exact ⟨c, by simp [pK, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
  haveI : Module.Finite A (LinearMap.ker pK) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker pK))
  obtain ⟨t, relK, hrelK⟩ := Module.Finite.exists_fin (R := A) (M := LinearMap.ker pK)
  have hmk_ex : ∀ j : Fin m, ∃ (a : A) (s : S),
      IsLocalization.mk' As a s = Φ (LocalizedModule.mk (genK j) 1) :=
    fun j => IsLocalization.mk'_surjective S _
  choose aJ sJ hsJ using hmk_ex
  let s₀ : S := ∏ j : Fin m, sJ j
  have hb_ex : ∀ j : Fin m, ∃ b : A,
      algebraMap A As b = algebraMap A As (s₀ : A) * Φ (LocalizedModule.mk (genK j) 1) := by
    intro j
    have hdvd : (sJ j : A) ∣ (s₀ : A) := by
      rw [Submonoid.coe_finset_prod]
      exact Finset.dvd_prod_of_mem (fun i => (sJ i : A)) (Finset.mem_univ j)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q * aJ j, ?_⟩
    calc
      algebraMap A As (q * aJ j)
          = algebraMap A As q * algebraMap A As (aJ j) := map_mul _ _ _
      _ = algebraMap A As q * (algebraMap A As (sJ j : A) * IsLocalization.mk' As (aJ j) (sJ j)) := by
            rw [IsLocalization.mk'_spec']
      _ = (algebraMap A As (sJ j : A) * algebraMap A As q) * Φ (LocalizedModule.mk (genK j) 1) := by
            rw [hsJ j]; ring
      _ = algebraMap A As (s₀ : A) * Φ (LocalizedModule.mk (genK j) 1) := by rw [← map_mul, ← hq]
  choose bJ hbJ using hb_ex
  have hrel_zero : ∀ l : Fin t, ∃ s' : S,
      (s' : A) * (∑ j : Fin m, (relK l).1 j * bJ j) = 0 := by
    intro l
    have hmap0 : algebraMap A As (∑ j : Fin m, (relK l).1 j * bJ j) = 0 := by
      rw [map_sum]
      have h1 : ∑ j : Fin m, algebraMap A As ((relK l).1 j * bJ j) =
          algebraMap A As (s₀ : A) * Φ (LocalizedModule.mk (pK (relK l).1) 1) := by
        rw [show pK (relK l).1 = ∑ j : Fin m, (relK l).1 j • genK j from
          Fintype.linearCombination_apply A genK (relK l).1]
        rw [show (LocalizedModule.mk (∑ j : Fin m, (relK l).1 j • genK j) (1 : S) :
            LocalizedModule S K) = ∑ j : Fin m, LocalizedModule.mk ((relK l).1 j • genK j) (1 : S)
          from map_sum (LocalizedModule.mkLinearMap S K) _ _, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hbJ j]
        have hsm : (LocalizedModule.mk ((relK l).1 j • genK j) (1 : S) : LocalizedModule S K) =
            (algebraMap A As ((relK l).1 j)) •
              (LocalizedModule.mk (genK j) (1 : S) : LocalizedModule S K) := by
          rw [show algebraMap A As ((relK l).1 j) = Localization.mk ((relK l).1 j) 1 from rfl,
            LocalizedModule.mk_smul_mk, one_mul]
        rw [hsm, map_smul, smul_eq_mul]
        ring
      rw [h1, (relK l).2, LocalizedModule.zero_mk, map_zero, mul_zero]
    exact (IsLocalization.map_eq_zero_iff S As _).mp hmap0
  choose s'L hs'L using hrel_zero
  let s₁ : S := ∏ l : Fin t, s'L l
  let sAll : S := s₁ * s₀
  let φ₀ : (Fin m → A) →ₗ[A] A :=
    { toFun := fun c => ∑ j : Fin m, c j * ((s₁ : A) * bJ j)
      map_add' := fun c₁ c₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hφ₀_ker : LinearMap.ker pK ≤ LinearMap.ker φ₀ := by
    intro c hc
    have hc_span : (⟨c, hc⟩ : LinearMap.ker pK) ∈ Submodule.span A (Set.range relK) :=
      hrelK ▸ trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hc_span
    rcases hc_span with ⟨d, hd⟩
    have hc_eq : c = ∑ l : Fin t, d l • (relK l).1 := by
      have := congrArg Subtype.val hd
      simpa [Finsupp.sum_fintype] using this.symm
    rw [LinearMap.mem_ker, hc_eq, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul]
    have hl0 : φ₀ (relK l).1 = 0 := by
      dsimp only [φ₀, LinearMap.coe_mk, AddHom.coe_mk]
      have hfac : ∑ j : Fin m, (relK l).1 j * ((s₁ : A) * bJ j) =
          (s₁ : A) * ∑ j : Fin m, (relK l).1 j * bJ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]
      have hdvd : (s'L l : A) ∣ (s₁ : A) := by
        rw [Submonoid.coe_finset_prod]
        exact Finset.dvd_prod_of_mem (fun i => (s'L i : A)) (Finset.mem_univ l)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, mul_comm (s'L l : A) q, mul_assoc, hs'L l, mul_zero]
    rw [hl0, smul_zero]
  let eK : ((Fin m → A) ⧸ LinearMap.ker pK) ≃ₗ[A] K :=
    LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker pK) pK le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
        fun x => by obtain ⟨c, rfl⟩ := hpK x; exact ⟨Submodule.Quotient.mk c, rfl⟩⟩
  let φ : K →ₗ[A] A := (Submodule.liftQ (LinearMap.ker pK) φ₀ hφ₀_ker).comp eK.symm.toLinearMap
  have hφ_comp : ∀ c : Fin m → A, φ (pK c) = φ₀ c := fun c => by
    have h1 : eK.symm (pK c) = Submodule.Quotient.mk c := (eK.symm_apply_eq).mpr rfl
    change Submodule.liftQ (LinearMap.ker pK) φ₀ hφ₀_ker (eK.symm (pK c)) = φ₀ c
    rw [h1]; rfl
  have hφ_eq : ∀ x : K, algebraMap A As (φ x) =
      algebraMap A As (sAll : A) * Φ (LocalizedModule.mk x 1) := by
    intro x
    obtain ⟨c, rfl⟩ := hpK x
    rw [hφ_comp c]
    dsimp only [φ₀, LinearMap.coe_mk, AddHom.coe_mk, sAll]
    rw [show pK c = ∑ j : Fin m, c j • genK j from by simp [pK, Fintype.linearCombination_apply]]
    rw [show (LocalizedModule.mk (∑ j : Fin m, c j • genK j) (1 : S) :
        LocalizedModule S K) = ∑ j : Fin m, LocalizedModule.mk (c j • genK j) (1 : S)
      from map_sum (LocalizedModule.mkLinearMap S K) _ _, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submonoid.coe_mul, map_mul, map_mul, map_mul, hbJ j]
    have hsm : (LocalizedModule.mk (c j • genK j) (1 : S) : LocalizedModule S K) =
        (algebraMap A As (c j)) •
          (LocalizedModule.mk (genK j) (1 : S) : LocalizedModule S K) := by
      rw [show algebraMap A As (c j) = Localization.mk (c j) 1 from rfl,
        LocalizedModule.mk_smul_mk, one_mul]
    rw [hsm, map_smul, smul_eq_mul]
    ring
  obtain ⟨ψ, hψ⟩ := hliftA φ
  let ψS : LocalizedModule S (Fin r → A) →ₗ[As] As :=
    (IsLocalization.mk' As 1 sAll) •
      (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
        (Algebra.linearMap A As) As ψ)
  refine ⟨ψS, ?_⟩
  ext z
  refine LocalizedModule.induction_on (fun x s => ?_) z
  simp only [LinearMap.comp_apply, ψS, fS, LinearMap.smul_apply, smul_eq_mul]
  rw [localizedMap_mk S f x s]
  have hmapψ : (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
      (Algebra.linearMap A As) As ψ) (LocalizedModule.mk (f x) s) =
      IsLocalization.mk' As (ψ (f x)) s := by
    apply (IsLocalization.map_units As s).mul_left_cancel
    rw [IsLocalization.mk'_spec']
    have hsm : algebraMap A As (s : A) *
        (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
          (Algebra.linearMap A As) As ψ) (LocalizedModule.mk (f x) s) =
        (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
          (Algebra.linearMap A As) As ψ) (LocalizedModule.mk (f x) 1) := by
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      rw [show algebraMap A As (s : A) = Localization.mk (s : A) 1 from rfl,
        LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
      exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [hsm]
    exact IsLocalizedModule.map_apply S (LocalizedModule.mkLinearMap S (Fin r → A))
      (Algebra.linearMap A As) ψ (f x)
  rw [LinearMap.smul_apply, smul_eq_mul, hmapψ, show ψ (f x) = φ x from congrArg (fun l => l x) hψ]
  apply (IsLocalization.map_units As (sAll * s)).mul_left_cancel
  have hΦs : algebraMap A As (s : A) * Φ (LocalizedModule.mk x s) =
      Φ (LocalizedModule.mk x 1) := by
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    rw [show algebraMap A As (s : A) = Localization.mk (s : A) 1 from rfl,
      LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def]⟩
  calc
    algebraMap A As ((sAll * s : S) : A) *
        (IsLocalization.mk' As 1 sAll * IsLocalization.mk' As (φ x) s)
        = (algebraMap A As (sAll : A) * IsLocalization.mk' As 1 sAll) *
          (algebraMap A As (s : A) * IsLocalization.mk' As (φ x) s) := by
          rw [Submonoid.coe_mul, map_mul]; ring
    _ = 1 * algebraMap A As (φ x) := by
          rw [IsLocalization.mk'_spec', map_one, IsLocalization.mk'_spec']
    _ = algebraMap A As (sAll : A) * Φ (LocalizedModule.mk x 1) := by rw [one_mul, hφ_eq x]
    _ = algebraMap A As (sAll : A) * (algebraMap A As (s : A) * Φ (LocalizedModule.mk x s)) := by
          rw [hΦs]
    _ = algebraMap A As ((sAll * s : S) : A) * Φ (LocalizedModule.mk x s) := by
          simp only [sAll, Submonoid.coe_mul, map_mul]; ring

private lemma ext_localized_step_core {A : Type} [CommRing A]
    (S : Submonoid A) (r k : ℕ) (K M : Type)
    [AddCommGroup K] [Module A K] [AddCommGroup M] [Module A M]
    (f : K →ₗ[A] (Fin r → A)) (g : (Fin r → A) →ₗ[A] M)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : LinearMap.range f = LinearMap.ker g)
    (hKS : Subsingleton (Abelian.Ext.{0} (of.{0} (Localization S) (LocalizedModule S K))
      (of.{0} (Localization S) (Localization S)) (k + 1))) :
    Subsingleton (Abelian.Ext.{0} (of.{0} (Localization S) (LocalizedModule S M))
      (of.{0} (Localization S) (Localization S)) (k + 2)) := by
  let fS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S K)
    (LocalizedModule.mkLinearMap S (Fin r → A)) (Localization S) f
  let gS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
    (LocalizedModule.mkLinearMap S M) (Localization S) g
  have hfS_inj : Function.Injective fS := localizedMap_inj S f hf
  have hgS_surj : Function.Surjective gS := localizedMap_surj S g hg
  have hkerS : LinearMap.range fS = LinearMap.ker gS := localizedMap_range_eq_ker S f g hker
  let SAs := mkSES fS gS (by
    ext z
    have hz : fS z ∈ LinearMap.ker gS := by rw [← hkerS]; exact ⟨z, rfl⟩
    exact hz)
  have hSAs : SAs.ShortExact := mkSES_shortExact fS gS hfS_inj hgS_surj hkerS
  haveI : Projective SAs.X₂ :=
    ModuleCat.projective_of_free ((Pi.basisFun (Localization S) (Fin r)).map
      (localizedFinFreeEquiv S r).symm)
  exact (ext_dimShift_succ_subsingleton hSAs (of.{0} (Localization S) (Localization S))
    (k + 1) (Nat.succ_pos k)).mpr hKS

private lemma ext_localized_vanish {A : Type} [CommRing A] [IsNoetherianRing A]
    (S : Submonoid A) :
    ∀ (k : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      Subsingleton (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) (k + 1)) →
      Subsingleton (Abelian.Ext.{0} (of.{0} (Localization S) (LocalizedModule S M))
        (of.{0} (Localization S) (Localization S)) (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro M _ _ _ hM
    obtain ⟨r, u, hu⟩ := Module.Finite.exists_fin (R := A) (M := M)
    let g : (Fin r → A) →ₗ[A] M := Fintype.linearCombination A u
    have hg : Function.Surjective g := by
      intro m
      have hm : m ∈ Submodule.span A (Set.range u) := hu ▸ trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      rcases hm with ⟨c, rfl⟩
      exact ⟨c, by simp [g, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
    let K := LinearMap.ker g
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    exact ext1_localized_vanish_core S r K M K.subtype g Subtype.val_injective hg (by simp [K]) hM
  | succ k ih =>
    intro M _ _ _ hM
    obtain ⟨r, u, hu⟩ := Module.Finite.exists_fin (R := A) (M := M)
    let g : (Fin r → A) →ₗ[A] M := Fintype.linearCombination A u
    have hg : Function.Surjective g := by
      intro m
      have hm : m ∈ Submodule.span A (Set.range u) := hu ▸ trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      rcases hm with ⟨c, rfl⟩
      exact ⟨c, by simp [g, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
    let K := LinearMap.ker g
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let SA := mkSES K.subtype g (by ext x; exact x.2)
    have hSA : SA.ShortExact := mkSES_shortExact K.subtype g Subtype.val_injective hg (by simp [K])
    haveI : Projective SA.X₂ := ModuleCat.projective_of_free (Pi.basisFun A (Fin r))
    have hK : Subsingleton (Abelian.Ext.{0} (of.{0} A K) (of.{0} A A) (k + 1)) :=
      (ext_dimShift_succ_subsingleton hSA (of.{0} A A) (k + 1) (Nat.succ_pos k)).mp hM
    have hKS := ih K hK
    exact ext_localized_step_core S r k K M K.subtype g Subtype.val_injective hg (by simp [K]) hKS

private lemma gorensteinLocal_localization {A : Type} [CommRing A] [IsGorensteinLocalRing A]
    (q : Ideal A) [q.IsPrime] :
    IsGorensteinLocalRing (Localization.AtPrime q) := by
  let Aq := Localization.AtPrime q
  haveI : IsNoetherianRing Aq := IsLocalization.isNoetherianRing q.primeCompl Aq inferInstance
  obtain ⟨n, hn1, hvanish⟩ := gorensteinLocal_ext_fg_vanish (A := A)
  have hresEquiv : LocalizedModule q.primeCompl (A ⧸ q) ≃ₗ[Aq] ResidueField Aq := by
    let f0 : A →ₗ[A] ResidueField Aq :=
      { toFun := fun a => IsLocalRing.residue Aq (algebraMap A Aq a)
        map_add' := fun a b => by simp
        map_smul' := fun r a => by
          simp only [smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
            IsScalarTower.algebraMap_apply A Aq (ResidueField Aq)]
          rfl }
    let f : (A ⧸ q) →ₗ[A] ResidueField Aq :=
      Submodule.liftQ q f0 (by
        intro a ha
        rw [LinearMap.mem_ker]
        change IsLocalRing.residue Aq (algebraMap A Aq a) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Aq q a).mpr ha)
    have hunit : ∀ s : q.primeCompl, IsUnit ((algebraMap A (Module.End A (ResidueField Aq))) (s : A)) := fun s => by
      rw [Module.End.isUnit_iff]
      have hs_unit : IsUnit (IsLocalRing.residue Aq (algebraMap A Aq (s : A))) :=
        (IsLocalization.map_units Aq s).map (IsLocalRing.residue Aq)
      constructor
      · intro x y hxy
        simp only [Module.algebraMap_end_apply, Algebra.smul_def] at hxy
        exact hs_unit.mul_left_cancel hxy
      · intro y
        obtain ⟨u, hu⟩ := hs_unit.exists_right_inv
        refine ⟨u * y, ?_⟩
        simp only [Module.algebraMap_end_apply, Algebra.smul_def]
        change IsLocalRing.residue Aq (algebraMap A Aq (s : A)) * (u * y) = y
        rw [← mul_assoc, hu, one_mul]
    let fwd : LocalizedModule q.primeCompl (A ⧸ q) →ₗ[Aq] ResidueField Aq :=
      (IsLocalizedModule.lift q.primeCompl (LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) f hunit)
        |>.extendScalarsOfIsLocalization q.primeCompl Aq
    let g0 : Aq →ₗ[Aq] LocalizedModule q.primeCompl (A ⧸ q) :=
      LinearMap.toSpanSingleton Aq _ (LocalizedModule.mk (Ideal.Quotient.mk q 1) 1)
    have hg0_ker : IsLocalRing.maximalIdeal Aq ≤ LinearMap.ker g0 := by
      intro z hz
      rw [LinearMap.mem_ker]
      obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      have haq : a ∈ q := by
        have h1 : algebraMap A Aq a = algebraMap A Aq (s : A) * IsLocalization.mk' Aq a s :=
          (IsLocalization.mk'_spec' Aq a s).symm
        have hmem : algebraMap A Aq a ∈ IsLocalRing.maximalIdeal Aq :=
          h1 ▸ Ideal.mul_mem_left _ _ hz
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Aq q a).mp hmem
      rw [LinearMap.toSpanSingleton_apply, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
      have ha0 : a • Ideal.Quotient.mk q 1 = 0 := by
        change Ideal.Quotient.mk q (a * 1) = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact haq
      rw [ha0, LocalizedModule.zero_mk]
    let bwd : ResidueField Aq →ₗ[Aq] LocalizedModule q.primeCompl (A ⧸ q) :=
      Submodule.liftQ (IsLocalRing.maximalIdeal Aq) g0 hg0_ker
    refine LinearEquiv.ofLinear fwd bwd ?_ ?_
    · ext z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl w
      change fwd (bwd (IsLocalRing.residue Aq (IsLocalization.mk' Aq a s))) =
        IsLocalRing.residue Aq (IsLocalization.mk' Aq a s)
      have hb : bwd (IsLocalRing.residue Aq (IsLocalization.mk' Aq a s)) =
          (IsLocalization.mk' Aq a s) • LocalizedModule.mk (Ideal.Quotient.mk q 1) 1 := rfl
      rw [hb, map_smul]
      have hf1 : fwd (LocalizedModule.mk (Ideal.Quotient.mk q 1) 1) = 1 := by
        have h := IsLocalizedModule.lift_apply q.primeCompl
          (LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) f hunit (Ideal.Quotient.mk q 1)
        change (IsLocalizedModule.lift q.primeCompl
          (LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) f hunit)
          ((LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) (Ideal.Quotient.mk q 1)) = 1
        rw [h]
        change IsLocalRing.residue Aq (algebraMap A Aq 1) = 1
        rw [map_one, map_one]
      rw [hf1, Algebra.smul_def, mul_one]; rfl
    · ext x
      refine LocalizedModule.induction_on (fun y s => ?_) x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hfw : fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) s) =
          IsLocalRing.residue Aq (IsLocalization.mk' Aq a s) := by
        have hs_unit : IsUnit (IsLocalRing.residue Aq (algebraMap A Aq (s : A))) :=
          (IsLocalization.map_units Aq s).map (IsLocalRing.residue Aq)
        apply hs_unit.mul_left_cancel
        rw [← map_mul, IsLocalization.mk'_spec']
        have hsm : IsLocalRing.residue Aq (algebraMap A Aq (s : A)) *
            fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) s) =
            fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) 1) := by
          have : (algebraMap A Aq (s : A)) • fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) s) =
              fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) 1) := by
            rw [← map_smul]
            congr 1
            rw [show algebraMap A Aq (s : A) = Localization.mk (s : A) 1 from rfl,
              LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
            exact ⟨1, by simp [Submonoid.smul_def]⟩
          exact this
        rw [hsm]
        exact IsLocalizedModule.lift_apply q.primeCompl
          (LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) f hunit (Ideal.Quotient.mk q a)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hfw]
      change g0 (IsLocalization.mk' Aq a s) = _
      rw [LinearMap.toSpanSingleton_apply, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
      have ha1 : a • Ideal.Quotient.mk q 1 = Ideal.Quotient.mk q a := by
        change Ideal.Quotient.mk q (a * 1) = Ideal.Quotient.mk q a; rw [mul_one]
      rw [ha1, mul_one]
  refine ⟨n, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have h1 := hvanish (A ⧸ q) (k + 1) hi
  have h2 := ext_localized_vanish q.primeCompl k (A ⧸ q) h1
  exact ext_subsingleton_of_iso_left hresEquiv (of.{0} Aq Aq) (k + 1) h2

/-! ### Module 4: RingEquiv transport, Rees's Lemma, Frobenius duality, and polynomial ring over local Gorenstein -/

private lemma ext_vanish_of_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    ∀ (k : ℕ) (MA MB : Type) [AddCommGroup MA] [Module A MA] [AddCommGroup MB] [Module B MB]
      (φ : MA ≃+ MB) (_hφ : ∀ (a : A) (x : MA), φ (a • x) = e a • φ x),
      Subsingleton (Abelian.Ext.{0} (of.{0} A MA) (of.{0} A A) (k + 1)) →
      Subsingleton (Abelian.Ext.{0} (of.{0} B MB) (of.{0} B B) (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro MA MB _ _ _ _ φ hφ hMA
    let gB : (MB →₀ B) →ₗ[B] MB := Finsupp.linearCombination B id
    have hgB : Function.Surjective gB := fun y =>
      ⟨Finsupp.single y 1, by simp [gB]⟩
    let gA : (MB →₀ A) →ₗ[A] MA := Finsupp.linearCombination A (fun y => φ.symm y)
    have hgA : Function.Surjective gA := fun x =>
      ⟨Finsupp.single (φ x) 1, by simp [gA]⟩
    let KB := LinearMap.ker gB
    let KA := LinearMap.ker gA
    let eF : (MB →₀ A) ≃+ (MB →₀ B) :=
      { toFun := fun c => c.mapRange e (map_zero e)
        invFun := fun c => c.mapRange e.symm (map_zero e.symm)
        left_inv := fun c => by ext y; simp
        right_inv := fun c => by ext y; simp
        map_add' := fun c₁ c₂ => by ext y; simp }
    have heF_smul : ∀ (a : A) (c : MB →₀ A), eF (a • c) = e a • eF c := fun a c => by
      ext y; simp [eF]
    have hcomm : ∀ c : MB →₀ A, gB (eF c) = φ (gA c) := fun c => by
      induction c using Finsupp.induction_linear with
      | zero => simp [eF]
      | add c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | single y a =>
        have h1 : eF (Finsupp.single y a) = Finsupp.single y (e a) := by
          ext z; by_cases hz : z = y <;> simp [eF, hz]
        rw [h1]
        simp [gB, gA, hφ]
    haveI : Projective (of.{0} A (MB →₀ A)) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis MB A (MB →₀ A))
    haveI : Projective (of.{0} B (MB →₀ B)) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis MB B (MB →₀ B))
    have hliftA := (ext1_subsingleton_iff (Y := A) KA.subtype gA Subtype.val_injective hgA
      (by simp [KA])).mp hMA
    rw [ext1_subsingleton_iff (Y := B) KB.subtype gB Subtype.val_injective hgB (by simp [KB])]
    intro ψB
    let φK : KA →ₗ[A] A :=
      { toFun := fun x => e.symm (ψB ⟨eF x.1, by
          rw [LinearMap.mem_ker, hcomm, x.2, map_zero]⟩)
        map_add' := fun x₁ x₂ => by
          have hadd : (⟨eF (x₁.1 + x₂.1), by rw [LinearMap.mem_ker, hcomm, map_add, x₁.2, x₂.2, add_zero, map_zero]⟩ : KB) =
              ⟨eF x₁.1, by rw [LinearMap.mem_ker, hcomm, x₁.2, map_zero]⟩ +
              ⟨eF x₂.1, by rw [LinearMap.mem_ker, hcomm, x₂.2, map_zero]⟩ :=
            Subtype.ext (map_add eF x₁.1 x₂.1)
          change e.symm (ψB ⟨eF (x₁.1 + x₂.1), _⟩) = e.symm (ψB _) + e.symm (ψB _)
          rw [hadd, map_add, map_add]
        map_smul' := fun r x => by
          have h1 : (⟨eF (r • x.1), by rw [LinearMap.mem_ker, hcomm, map_smul, x.2, smul_zero, map_zero]⟩ : KB) =
              e r • ⟨eF x.1, by rw [LinearMap.mem_ker, hcomm, x.2, map_zero]⟩ :=
            Subtype.ext (heF_smul r x.1)
          change e.symm (ψB ⟨eF (r • x.1), _⟩) = r * e.symm (ψB ⟨eF x.1, _⟩)
          rw [h1, map_smul, smul_eq_mul, map_mul, e.symm_apply_apply] }
    obtain ⟨ΨA, hΨA⟩ := hliftA φK
    let ΨB : (MB →₀ B) →ₗ[B] B :=
      { toFun := fun c => e (ΨA (eF.symm c))
        map_add' := fun c₁ c₂ => by simp [map_add]
        map_smul' := fun b c => by
          have h1 : eF.symm (b • c) = e.symm b • eF.symm c := by
            apply eF.injective
            rw [eF.apply_symm_apply, heF_smul, eF.apply_symm_apply, e.apply_symm_apply]
          simp only [h1, map_smul, smul_eq_mul, map_mul, e.apply_symm_apply, RingHom.id_apply] }
    refine ⟨ΨB, ?_⟩
    ext ⟨c, hc⟩
    have hcA : eF.symm c ∈ KA := by
      rw [LinearMap.mem_ker]
      apply φ.injective
      rw [← hcomm, eF.apply_symm_apply, hc, map_zero]
    have hval := congrArg (fun l => l ⟨eF.symm c, hcA⟩) hΨA
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hval ⊢
    change e (ΨA (eF.symm c)) = ψB ⟨c, hc⟩
    rw [hval]
    have hsub : (⟨eF (eF.symm c), by rw [LinearMap.mem_ker, hcomm, hcA, map_zero]⟩ : KB) = ⟨c, hc⟩ :=
      Subtype.ext (eF.apply_symm_apply c)
    change e (e.symm (ψB ⟨eF (eF.symm c), _⟩)) = ψB ⟨c, hc⟩
    rw [hsub, e.apply_symm_apply]
  | succ k ih =>
    intro MA MB _ _ _ _ φ hφ hMA
    let gB : (MB →₀ B) →ₗ[B] MB := Finsupp.linearCombination B id
    have hgB : Function.Surjective gB := fun y => ⟨Finsupp.single y 1, by simp [gB]⟩
    let gA : (MB →₀ A) →ₗ[A] MA := Finsupp.linearCombination A (fun y => φ.symm y)
    have hgA : Function.Surjective gA := fun x => ⟨Finsupp.single (φ x) 1, by simp [gA]⟩
    let KB := LinearMap.ker gB
    let KA := LinearMap.ker gA
    let eF : (MB →₀ A) ≃+ (MB →₀ B) :=
      { toFun := fun c => c.mapRange e (map_zero e)
        invFun := fun c => c.mapRange e.symm (map_zero e.symm)
        left_inv := fun c => by ext y; simp
        right_inv := fun c => by ext y; simp
        map_add' := fun c₁ c₂ => by ext y; simp }
    have heF_smul : ∀ (a : A) (c : MB →₀ A), eF (a • c) = e a • eF c := fun a c => by
      ext y; simp [eF]
    have hcomm : ∀ c : MB →₀ A, gB (eF c) = φ (gA c) := fun c => by
      induction c using Finsupp.induction_linear with
      | zero => simp [eF]
      | add c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | single y a =>
        have h1 : eF (Finsupp.single y a) = Finsupp.single y (e a) := by
          ext z; by_cases hz : z = y <;> simp [eF, hz]
        rw [h1]; simp [gB, gA, hφ]
    let eK : KA ≃+ KB :=
      { toFun := fun x => ⟨eF x.1, by rw [LinearMap.mem_ker, hcomm, x.2, map_zero]⟩
        invFun := fun y => ⟨eF.symm y.1, by
          rw [LinearMap.mem_ker]; apply φ.injective
          rw [← hcomm, eF.apply_symm_apply, y.2, map_zero]⟩
        left_inv := fun x => Subtype.ext (eF.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eF.apply_symm_apply y.1)
        map_add' := fun x₁ x₂ => Subtype.ext (map_add eF x₁.1 x₂.1) }
    have heK_smul : ∀ (a : A) (x : KA), eK (a • x) = e a • eK x := fun a x =>
      Subtype.ext (heF_smul a x.1)
    let SA := mkSES KA.subtype gA (by ext x; exact x.2)
    have hSA : SA.ShortExact := mkSES_shortExact KA.subtype gA Subtype.val_injective hgA (by simp [KA])
    haveI : Projective SA.X₂ :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis MB A (MB →₀ A))
    have hKA := (ext_dimShift_succ_subsingleton hSA (of.{0} A A) (k + 1) (Nat.succ_pos k)).mp hMA
    have hKB := ih KA KB eK heK_smul hKA
    let SB := mkSES KB.subtype gB (by ext x; exact x.2)
    have hSB : SB.ShortExact := mkSES_shortExact KB.subtype gB Subtype.val_injective hgB (by simp [KB])
    haveI : Projective SB.X₂ :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis MB B (MB →₀ B))
    exact (ext_dimShift_succ_subsingleton hSB (of.{0} B B) (k + 1) (Nat.succ_pos k)).mpr hKB

private lemma isGorensteinLocalRing_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    [IsGorensteinLocalRing A] (e : A ≃+* B) : IsGorensteinLocalRing B := by
  haveI : Nontrivial B := ⟨⟨e 0, e 1, fun h => zero_ne_one (e.injective h)⟩⟩
  haveI : IsLocalRing B := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun b => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e.symm b) with h | h
    · left; simpa using h.map e.toRingHom
    · right; simpa [map_sub, map_one] using h.map e.toRingHom
  haveI : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  have hm_map : ∀ a : A, a ∈ IsLocalRing.maximalIdeal A ↔ e a ∈ IsLocalRing.maximalIdeal B := by
    intro a
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    constructor <;> intro h hu
    · exact h (by simpa using hu.map e.symm.toRingHom)
    · exact h (hu.map e.toRingHom)
  let fwdR : ResidueField A →+* ResidueField B :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal A)
      ((IsLocalRing.residue B).comp e.toRingHom) (fun a ha => by
        change IsLocalRing.residue B (e a) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (hm_map a).mp ha)
  let bwdR : ResidueField B →+* ResidueField A :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal B)
      ((IsLocalRing.residue A).comp e.symm.toRingHom) (fun b hb => by
        change IsLocalRing.residue A (e.symm b) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (hm_map (e.symm b)).mpr (by simpa using hb))
  let φ : ResidueField A ≃+ ResidueField B :=
    { toFun := fwdR
      invFun := bwdR
      left_inv := fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change bwdR (IsLocalRing.residue B (e a)) = IsLocalRing.residue A a
        change IsLocalRing.residue A (e.symm (e a)) = IsLocalRing.residue A a
        simp
      right_inv := fun y => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change fwdR (IsLocalRing.residue A (e.symm b)) = IsLocalRing.residue B b
        change IsLocalRing.residue B (e (e.symm b)) = IsLocalRing.residue B b
        simp
      map_add' := map_add fwdR }
  have hφ_smul : ∀ (r : A) (x : ResidueField A), φ (r • x) = e r • φ x := fun r x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change fwdR (IsLocalRing.residue A (r * a)) =
      IsLocalRing.residue B (e r) * fwdR (IsLocalRing.residue A a)
    change IsLocalRing.residue B (e (r * a)) =
      IsLocalRing.residue B (e r) * IsLocalRing.residue B (e a)
    rw [map_mul, map_mul]
  obtain ⟨n, hn⟩ := IsGorensteinLocalRing.injDim_le_infity (R := A)
  refine ⟨max n 1, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact ext_vanish_of_ringEquiv e k (ResidueField A) (ResidueField B) φ hφ_smul
    (hn (k + 1) (by omega))

private lemma ext_free_quot_vanish {B C : Type} [CommRing B] [CommRing C] [Algebra B C]
    (fB : B) (hf : ∀ b : B, fB * b = 0 → b = 0)
    (hsurj : Function.Surjective (algebraMap B C))
    (hker_alg : RingHom.ker (algebraMap B C) = Ideal.span {fB}) (ι : Type) :
    ∀ j : ℕ, 2 ≤ j →
      Subsingleton (Abelian.Ext.{0} (of.{0} B (ι →₀ C)) (of.{0} B B) j) := by
  intro j hj
  let μ : (ι →₀ B) →ₗ[B] (ι →₀ B) := fB • LinearMap.id
  let π : (ι →₀ B) →ₗ[B] (ι →₀ C) :=
    { toFun := fun c => c.mapRange (algebraMap B C) (map_zero _)
      map_add' := fun c₁ c₂ => by ext i; simp [map_add]
      map_smul' := fun r c => by
        ext i
        change algebraMap B C (r * c i) = r • algebraMap B C (c i)
        rw [Algebra.smul_def, map_mul] }
  have hμ_inj : Function.Injective μ := by
    intro c₁ c₂ h
    ext i
    have hi : fB * (c₁ i - c₂ i) = 0 := by
      have := congrArg (fun (z : ι →₀ B) => z i) h
      simp only [μ, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul] at this
      rw [mul_sub, this, sub_self]
    exact sub_eq_zero.mp (hf _ hi)
  have hπ_surj : Function.Surjective π := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add y₁ y₂ h₁ h₂ =>
      rcases h₁ with ⟨x₁, rfl⟩; rcases h₂ with ⟨x₂, rfl⟩
      exact ⟨x₁ + x₂, map_add π x₁ x₂⟩
    | single i c =>
      obtain ⟨b, rfl⟩ := hsurj c
      refine ⟨Finsupp.single i b, ?_⟩
      ext z; by_cases hz : z = i <;> simp [π, hz]
  have hker : LinearMap.range μ = LinearMap.ker π := by
    ext c
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨d, rfl⟩
      ext i
      change algebraMap B C (fB * d i) = 0
      have hmem : fB * d i ∈ RingHom.ker (algebraMap B C) := by
        rw [hker_alg]; exact Ideal.mul_mem_right (d i) _ (Ideal.subset_span (Set.mem_singleton fB))
      exact hmem
    · intro hc
      have hdiv : ∀ i : ι, ∃ b : B, fB * b = c i := fun i => by
        have hi : c i ∈ RingHom.ker (algebraMap B C) := by
          change algebraMap B C (c i) = 0
          exact congrArg (fun (z : ι →₀ C) => z i) hc
        rw [hker_alg, Ideal.mem_span_singleton] at hi
        rcases hi with ⟨b, hb⟩
        exact ⟨b, hb.symm⟩
      classical
      let d : ι →₀ B :=
        { support := c.support
          toFun := fun i => if h : c i = 0 then 0 else Classical.choose (hdiv i)
          mem_support_toFun := fun i => by
            constructor
            · intro hi h0
              have hci : c i ≠ 0 := Finsupp.mem_support_iff.mp hi
              rw [dif_neg hci] at h0
              have hspec := Classical.choose_spec (hdiv i)
              rw [h0, mul_zero] at hspec
              exact hci hspec.symm
            · intro hne
              exact Decidable.byContradiction fun hi =>
                hne (dif_pos (Finsupp.not_mem_support_iff.mp hi)) }
      refine ⟨d, ?_⟩
      ext i
      change fB * d i = c i
      dsimp only [d, Finsupp.coe_mk]
      split_ifs with hci
      · rw [mul_zero, hci]
      · exact Classical.choose_spec (hdiv i)
  let S := mkSES μ π (by
    apply LinearMap.ext; intro c
    have : μ c ∈ LinearMap.ker π := by rw [← hker]; exact ⟨c, rfl⟩
    exact this)
  have hS : S.ShortExact := mkSES_shortExact μ π hμ_inj hπ_surj hker
  haveI : Projective S.X₁ :=
    ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis ι B (ι →₀ B))
  haveI : Projective S.X₂ :=
    ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis ι B (ι →₀ B))
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : Abelian.Ext.{0} S.X₃ (of.{0} B B) (m + 2), z = 0 := fun z => by
    have hproj2 : (Abelian.Ext.mk₀ S.g).comp z (zero_add (m + 2)) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨w, hw⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS (of.{0} B B) z hproj2
      (show 1 + (m + 1) = m + 2 by omega)
    have hw0 : w = 0 := Abelian.Ext.eq_zero_of_projective w
    rw [← hw, hw0, Abelian.Ext.comp_zero]
  rw [hz x, hz y]

private lemma rees_ext_vanish {B C : Type} [CommRing B] [CommRing C] [Algebra B C]
    (fB : B) (hf : ∀ b : B, fB * b = 0 → b = 0)
    (hsurj : Function.Surjective (algebraMap B C))
    (hker_alg : RingHom.ker (algebraMap B C) = Ideal.span {fB}) :
    ∀ (k : ℕ) (N : Type) [AddCommGroup N] [Module C N] [Module B N] [IsScalarTower B C N],
      Subsingleton (Abelian.Ext.{0} (of.{0} C N) (of.{0} C C) (k + 1)) →
      Subsingleton (Abelian.Ext.{0} (of.{0} B N) (of.{0} B B) (k + 2)) := by
  intro k
  let μB : B →ₗ[B] B := fB • LinearMap.id
  let πB : B →ₗ[B] C := Algebra.linearMap B C
  have hμB_inj : Function.Injective μB := fun a b h => by
    have : fB * (a - b) = 0 := by
      have h' : fB * a = fB * b := h
      rw [mul_sub, h', sub_self]
    exact sub_eq_zero.mp (hf _ this)
  have hπB_surj : Function.Surjective πB := hsurj
  have hkerB : LinearMap.range μB = LinearMap.ker πB := by
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      have hmem : fB * x ∈ RingHom.ker (algebraMap B C) := by
        rw [hker_alg]; exact Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_singleton fB))
      exact hmem
    · intro hb
      have hmem : b ∈ RingHom.ker (algebraMap B C) := hb
      rw [hker_alg, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
  let SB := mkSES μB πB (by
    apply LinearMap.ext; intro b
    have : μB b ∈ LinearMap.ker πB := by rw [← hkerB]; exact ⟨b, rfl⟩
    exact this)
  have hSB : SB.ShortExact := mkSES_shortExact μB πB hμB_inj hπB_surj hkerB
  have hfB_zero : algebraMap B C fB = 0 := by
    have : fB ∈ RingHom.ker (algebraMap B C) := by
      rw [hker_alg]; exact Ideal.subset_span (Set.mem_singleton fB)
    exact this
  have hd_surj : ∀ (M : Type) [AddCommGroup M] [Module C M] [Module B M] [IsScalarTower B C M]
      (e : Abelian.Ext.{0} (of.{0} B M) (of.{0} B B) 1),
      ∃ φ : M →ₗ[B] C,
        (Abelian.Ext.mk₀ (ofHom (R := B) φ)).comp hSB.extClass (zero_add 1) = e := by
    intro M _ _ _ _ e
    have hcomp0 : e.comp (Abelian.Ext.mk₀ SB.f) (add_zero 1) = 0 := by
      have hcomm := ext_smul_comm fB (of.{0} B M) (of.{0} B B) 1 e
      have hLHS : e.comp (Abelian.Ext.mk₀ SB.f) (add_zero 1) =
          e.comp (Abelian.Ext.mk₀ (ofHom (fB • (LinearMap.id : B →ₗ[B] B)))) (add_zero 1) := rfl
      rw [hLHS, ← hcomm]
      have hμM : fB • (LinearMap.id : M →ₗ[B] M) = 0 := by
        ext x
        simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply]
        rw [← algebraMap_smul C fB x, hfB_zero, zero_smul]
      rw [hμM]
      have h0 : ofHom (R := B) (0 : M →ₗ[B] M) = 0 := rfl
      rw [h0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
    obtain ⟨α, hα⟩ := Abelian.Ext.covariant_sequence_exact₁ (of.{0} B M) hSB e hcomp0 (zero_add 1)
    obtain ⟨fhom, rfl⟩ := (Abelian.Ext.mk₀_bijective (of.{0} B M) (of.{0} B C)).surjective α
    exact ⟨fhom.hom, hα⟩
  induction k with
  | zero =>
    intro N _ _ _ _ hN
    let F := N →₀ C
    let gC : F →ₗ[C] N := Finsupp.linearCombination C id
    have hgC : Function.Surjective gC := fun x =>
      ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    let K := LinearMap.ker gC
    haveI : Projective (of.{0} C F) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis N C F)
    have hliftC := (ext1_subsingleton_iff (Y := C) K.subtype gC Subtype.val_injective hgC
      (by ext y; simp [K])).mp hN
    let fB' : K →ₗ[B] F :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let gB' : F →ₗ[B] N := gC.restrictScalars B
    let SN := mkSES fB' gB' (by ext x; exact x.2)
    have hSN : SN.ShortExact := mkSES_shortExact fB' gB' Subtype.val_injective hgC (by
      ext y; simp [fB', gB', K])
    have hF2 : Subsingleton (Abelian.Ext.{0} (of.{0} B F) (of.{0} B B) 2) :=
      ext_free_quot_vanish fB hf hsurj hker_alg N 2 le_rfl
    refine ⟨fun x y => ?_⟩
    have hz : ∀ z : Abelian.Ext.{0} (of.{0} B N) (of.{0} B B) 2, z = 0 := fun z => by
      have hg0 : (Abelian.Ext.mk₀ SN.g).comp z (zero_add 2) = 0 :=
        hF2.elim _ _
      obtain ⟨e, he⟩ := Abelian.Ext.contravariant_sequence_exact₃ hSN (of.{0} B B) z hg0
        (show 1 + 1 = 2 from rfl)
      obtain ⟨φB, hφB⟩ := hd_surj K e
      let φC : K →ₗ[C] C :=
        { toFun := φB
          map_add' := map_add φB
          map_smul' := fun c x => by
            obtain ⟨b, rfl⟩ := hsurj c
            rw [RingHom.id_apply, algebraMap_smul, algebraMap_smul, map_smul] }
      obtain ⟨ψC, hψC⟩ := hliftC φC
      let ψB : F →ₗ[B] C := ψC.restrictScalars B
      have hψf : ψB.comp fB' = φB := by
        ext x; exact congrArg (fun l => l x) hψC
      let e' : Abelian.Ext.{0} (of.{0} B F) (of.{0} B B) 1 :=
        (Abelian.Ext.mk₀ (ofHom (R := B) ψB)).comp hSB.extClass (zero_add 1)
      have he_eq : (Abelian.Ext.mk₀ SN.f).comp e' (zero_add 1) = e := by
        rw [← hφB]
        dsimp only [e']
        rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ SN.f) (Abelian.Ext.mk₀ (ofHom (R := B) ψB))
          hSB.extClass (zero_add 0) (zero_add 1) (zero_add 1)]
        have hcomp : (Abelian.Ext.mk₀ SN.f).comp (Abelian.Ext.mk₀ (ofHom (R := B) ψB)) (zero_add 0) =
            Abelian.Ext.mk₀ (ofHom (R := B) φB) := by
          rw [Abelian.Ext.mk₀_comp_mk₀]
          congr 1
          exact ModuleCat.hom_ext hψf
        rw [hcomp]
      rw [← he, ← he_eq]
      exact hSN.extClass_comp_assoc e'
    rw [hz x, hz y]
  | succ k ih =>
    intro N _ _ _ _ hN
    let F := N →₀ C
    let gC : F →ₗ[C] N := Finsupp.linearCombination C id
    have hgC : Function.Surjective gC := fun x =>
      ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    let K := LinearMap.ker gC
    let SC := mkSES K.subtype gC (by ext x; exact x.2)
    have hSC : SC.ShortExact := mkSES_shortExact K.subtype gC Subtype.val_injective hgC (by ext y; simp [K])
    haveI : Projective SC.X₂ :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis N C F)
    have hKC := (ext_dimShift_succ_subsingleton hSC (of.{0} C C) (k + 1) (Nat.succ_pos k)).mp hN
    have hKB : Subsingleton (Abelian.Ext.{0} (of.{0} B K) (of.{0} B B) (k + 2)) := ih K hKC
    let fB' : K →ₗ[B] F :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let gB' : F →ₗ[B] N := gC.restrictScalars B
    let SN := mkSES fB' gB' (by ext x; exact x.2)
    have hSN : SN.ShortExact := mkSES_shortExact fB' gB' Subtype.val_injective hgC (by
      ext y; simp [fB', gB', K])
    have hF3 : Subsingleton (Abelian.Ext.{0} (of.{0} B F) (of.{0} B B) (k + 3)) :=
      ext_free_quot_vanish fB hf hsurj hker_alg N (k + 3) (by omega)
    refine ⟨fun x y => ?_⟩
    have hz : ∀ z : Abelian.Ext.{0} (of.{0} B N) (of.{0} B B) (k + 3), z = 0 := fun z => by
      have hg0 : (Abelian.Ext.mk₀ SN.g).comp z (zero_add (k + 3)) = 0 := hF3.elim _ _
      obtain ⟨w, hw⟩ := Abelian.Ext.contravariant_sequence_exact₃ hSN (of.{0} B B) z hg0
        (show 1 + (k + 2) = k + 3 by omega)
      have hw0 : w = 0 := hKB.elim w 0
      rw [← hw, hw0, Abelian.Ext.comp_zero]
    rw [hz x, hz y]

private noncomputable def adjoinRoot_trace_equiv {A : Type} [CommRing A]
    (f : A[X]) (hf : f.Monic) (hd : 0 < f.natDegree) :
    let pb := AdjoinRoot.powerBasis' hf
    let τ : AdjoinRoot f →ₗ[A] A :=
      (Finsupp.lapply ⟨pb.dim - 1, Nat.sub_lt hd Nat.zero_lt_one⟩).comp pb.basis.repr.toLinearMap
    { e : AdjoinRoot f ≃ₗ[A] (AdjoinRoot f →ₗ[A] A) // ∀ c x, e c x = τ (c * x) } := by
  intro pb τ
  let d := pb.dim
  have hd' : 0 < d := hd
  let topIdx : Fin d := ⟨d - 1, Nat.sub_lt hd' Nat.zero_lt_one⟩
  have hτ_pow : ∀ m : ℕ, (hm : m < d) →
      τ (pb.gen ^ m) = if m = d - 1 then 1 else 0 := fun m hm => by
    have hpow : pb.gen ^ m = pb.basis ⟨m, hm⟩ := (pb.basis_eq_pow ⟨m, hm⟩).symm
    rw [hpow]
    change pb.basis.repr (pb.basis ⟨m, hm⟩) topIdx = _
    rw [pb.basis.repr_self, Finsupp.single_apply]
    by_cases h : m = d - 1
    · rw [if_pos (Fin.ext h), if_pos h]
    · rw [if_neg (fun heq => h (congrArg Fin.val heq)), if_neg h]
  let Φ : AdjoinRoot f →ₗ[A] (AdjoinRoot f →ₗ[A] A) :=
    { toFun := fun c =>
        { toFun := fun x => τ (c * x)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun r x => by rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun c₁ c₂ => by ext x; simp [add_mul, map_add]
      map_smul' := fun r c => by ext x; simp [smul_mul_assoc, map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hcoords : ∀ m : ℕ, m < d →
        ∀ j : Fin d, d - 1 - m ≤ j.1 → pb.basis.repr c j = 0 := by
      intro m
      induction m with
      | zero =>
        intro _ j hj
        have hj_eq : j = topIdx := Fin.ext (by change j.1 = d - 1; omega)
        subst hj_eq
        have h0 : τ (c * 1) = 0 := by
          have := congrArg (fun (l : AdjoinRoot f →ₗ[A] A) => l 1) hc
          simpa [Φ] using this
        rw [mul_one] at h0
        exact h0
      | succ m ih =>
        intro hm j hj
        by_cases hgt : d - 1 - m ≤ j.1
        · exact ih (by omega) j hgt
        · have hj_val : j.1 = d - 1 - (m + 1) := by omega
          have h0 : τ (c * pb.gen ^ (m + 1)) = 0 := by
            have := congrArg (fun (l : AdjoinRoot f →ₗ[A] A) => l (pb.gen ^ (m + 1))) hc
            simpa [Φ] using this
          have hc_sum : c = ∑ i : Fin d, pb.basis.repr c i • pb.gen ^ (i : ℕ) := by
            conv_lhs => rw [← pb.basis.sum_repr c]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pb.basis_eq_pow]
          rw [hc_sum, Finset.sum_mul, map_sum] at h0
          have hterm : ∑ i : Fin d, τ ((pb.basis.repr c i • pb.gen ^ (i : ℕ)) * pb.gen ^ (m + 1)) =
              pb.basis.repr c j := by
            rw [Finset.sum_eq_single j]
            · rw [smul_mul_assoc, map_smul, ← pow_add, hτ_pow (j.1 + (m + 1)) (by omega),
                if_pos (by omega), smul_eq_mul, mul_one]
            · intro i _ hij
              by_cases hi_big : d - 1 - m ≤ i.1
              · rw [ih (by omega) i hi_big, zero_smul, zero_mul, map_zero]
              · have hi_lt : i.1 + (m + 1) < d - 1 := by
                  have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
                  omega
                rw [smul_mul_assoc, map_smul, ← pow_add, hτ_pow (i.1 + (m + 1)) (by omega),
                  if_neg (by omega), smul_eq_mul, mul_zero]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hterm] at h0
          exact h0
    apply pb.basis.repr.injective
    ext j
    simp only [map_zero, Finsupp.zero_apply]
    exact hcoords (d - 1) (by omega) j (by omega)
  have hΦ_surj : Function.Surjective Φ := by
    intro ψ
    have hrec : ∀ n : ℕ, n ≤ d →
        ∃ c : AdjoinRoot f, ∀ m : ℕ, m < n → τ (c * pb.gen ^ m) = ψ (pb.gen ^ m) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
      | succ n ih =>
        intro hn
        obtain ⟨c₀, hc₀⟩ := ih (by omega)
        let r : A := ψ (pb.gen ^ n) - τ (c₀ * pb.gen ^ n)
        refine ⟨c₀ + r • pb.gen ^ (d - 1 - n), fun m hm => ?_⟩
        rw [add_mul, map_add, smul_mul_assoc, map_smul, ← pow_add]
        by_cases hmn : m < n
        · rw [hc₀ m hmn, hτ_pow ((d - 1 - n) + m) (by omega), if_neg (by omega),
            smul_eq_mul, mul_zero, add_zero]
        · have hm_eq : m = n := by omega
          subst hm_eq
          rw [hτ_pow ((d - 1 - m) + m) (by omega), if_pos (by omega), smul_eq_mul, mul_one]
          simp [r]
    obtain ⟨c, hc⟩ := hrec d le_rfl
    refine ⟨c, ?_⟩
    apply pb.basis.ext
    intro i
    rw [pb.basis_eq_pow]
    exact hc i.1 i.2
  exact ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩, fun _ _ => rfl⟩

private lemma ext_adjoinRoot_vanish {A : Type} [CommRing A]
    (f : A[X]) (hf : f.Monic) (hd : 0 < f.natDegree) :
    let C := AdjoinRoot f
    ∀ (k : ℕ) (N : Type) [AddCommGroup N] [Module C N] [Module A N] [IsScalarTower A C N],
      Subsingleton (Abelian.Ext.{0} (of.{0} A N) (of.{0} A A) (k + 1)) →
      Subsingleton (Abelian.Ext.{0} (of.{0} C N) (of.{0} C C) (k + 1)) := by
  intro C k
  let pb := AdjoinRoot.powerBasis' hf
  let τ : C →ₗ[A] A :=
    (Finsupp.lapply ⟨pb.dim - 1, Nat.sub_lt hd Nat.zero_lt_one⟩).comp pb.basis.repr.toLinearMap
  obtain ⟨eΦ, heΦ⟩ := adjoinRoot_trace_equiv f hf hd
  induction k with
  | zero =>
    intro N _ _ _ _ hNA
    let F := N →₀ C
    let gC : F →ₗ[C] N := Finsupp.linearCombination C id
    have hgC : Function.Surjective gC := fun x =>
      ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    let K := LinearMap.ker gC
    haveI : Projective (of.{0} C F) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis N C F)
    haveI : Projective (of.{0} A F) :=
      ModuleCat.projective_of_free (Finsupp.basis (fun _ : N => pb.basis))
    let fA : K →ₗ[A] F :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let gA : F →ₗ[A] N := gC.restrictScalars A
    have hliftA := (ext1_subsingleton_iff (Y := A) fA gA Subtype.val_injective hgC (by
      ext y; simp [fA, gA, K])).mp hNA
    rw [ext1_subsingleton_iff (Y := C) K.subtype gC Subtype.val_injective hgC (by ext y; simp [K])]
    intro φC
    let φA : K →ₗ[A] A := τ.comp (φC.restrictScalars A)
    obtain ⟨ψA, hψA⟩ := hliftA φA
    let ψC : F →ₗ[C] C :=
      { toFun := fun v => eΦ.symm
          { toFun := fun c => ψA (c • v)
            map_add' := fun c₁ c₂ => by rw [add_smul, map_add]
            map_smul' := fun a c => by
              change ψA ((a • c) • v) = a • ψA (c • v)
              rw [smul_assoc, map_smul] }
        map_add' := fun v₁ v₂ => by
          apply eΦ.injective; ext c
          simp only [eΦ.apply_symm_apply, map_add, LinearMap.add_apply, LinearMap.coe_mk,
            AddHom.coe_mk, smul_add]
        map_smul' := fun r v => by
          apply eΦ.injective; ext c
          rw [eΦ.apply_symm_apply, RingHom.id_apply, smul_eq_mul, heΦ (r * _) c]
          have h1 : τ (r * eΦ.symm
              { toFun := fun c => ψA (c • v)
                map_add' := fun c₁ c₂ => by rw [add_smul, map_add]
                map_smul' := fun a c => by
                  change ψA ((a • c) • v) = a • ψA (c • v)
                  rw [smul_assoc, map_smul] } * c) =
              τ (eΦ.symm
              { toFun := fun c => ψA (c • v)
                map_add' := fun c₁ c₂ => by rw [add_smul, map_add]
                map_smul' := fun a c => by
                  change ψA ((a • c) • v) = a • ψA (c • v)
                  rw [smul_assoc, map_smul] } * (r * c)) := by congr 1; ring
          rw [h1, ← heΦ, eΦ.apply_symm_apply]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
          rw [smul_comm] }
    refine ⟨ψC, ?_⟩
    ext x
    apply eΦ.injective
    ext c
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, ψC, LinearMap.coe_mk, AddHom.coe_mk,
      eΦ.apply_symm_apply]
    have hcx : c • x.1 = fA (c • x) := rfl
    rw [hcx, show ψA (fA (c • x)) = φA (c • x) from congrArg (fun l => l (c • x)) hψA]
    change τ (φC (c • x)) = eΦ (φC x) c
    rw [heΦ, map_smul, smul_eq_mul, mul_comm]
  | succ k ih =>
    intro N _ _ _ _ hNA
    let F := N →₀ C
    let gC : F →ₗ[C] N := Finsupp.linearCombination C id
    have hgC : Function.Surjective gC := fun x =>
      ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    let K := LinearMap.ker gC
    let fA : K →ₗ[A] F :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let gA : F →ₗ[A] N := gC.restrictScalars A
    let SA := mkSES fA gA (by ext x; exact x.2)
    have hSA : SA.ShortExact := mkSES_shortExact fA gA Subtype.val_injective hgC (by
      ext y; simp [fA, gA, K])
    haveI : Projective SA.X₂ :=
      ModuleCat.projective_of_free (Finsupp.basis (fun _ : N => pb.basis))
    have hKA := (ext_dimShift_succ_subsingleton hSA (of.{0} A A) (k + 1) (Nat.succ_pos k)).mp hNA
    have hKC := ih K hKA
    let SC := mkSES K.subtype gC (by ext x; exact x.2)
    have hSC : SC.ShortExact := mkSES_shortExact K.subtype gC Subtype.val_injective hgC (by ext y; simp [K])
    haveI : Projective SC.X₂ :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis N C F)
    exact (ext_dimShift_succ_subsingleton hSC (of.{0} C C) (k + 1) (Nat.succ_pos k)).mpr hKC

private structure ModWrap (T : Type) where
  val : T

private instance {T : Type} [AddCommGroup T] : AddCommGroup (ModWrap T) :=
  Equiv.addCommGroup
    { toFun := ModWrap.val
      invFun := ModWrap.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }

private lemma poly_maximal_monic_gen {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : Ideal A[X]) [M.IsMaximal]
    (hcomap : M.comap Polynomial.C = IsLocalRing.maximalIdeal A) :
    ∃ f : A[X], f.Monic ∧ 0 < f.natDegree ∧ f ∈ M ∧
      ∀ s : M.primeCompl, IsUnit (AdjoinRoot.mk f (s : A[X])) := by
  let k := ResidueField A
  let π : A →+* k := IsLocalRing.residue A
  let πX : A[X] →+* k[X] := Polynomial.mapRingHom π
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπX_surj : Function.Surjective πX := Polynomial.map_surjective π hπ_surj
  have hker_le_M : RingHom.ker πX ≤ M := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    rw [p.as_sum_support_C_mul_X_pow]
    refine Ideal.sum_mem M fun n _ => ?_
    have hcoeff : p.coeff n ∈ IsLocalRing.maximalIdeal A := by
      have h0 : IsLocalRing.residue A (p.coeff n) = 0 := by
        have h := congrArg (fun q : k[X] => q.coeff n) hp
        dsimp only at h
        rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at h
        exact h
      exact (IsLocalRing.residue_eq_zero_iff (p.coeff n)).mp h0
    have hC : Polynomial.C (p.coeff n) ∈ M := by
      have : p.coeff n ∈ M.comap Polynomial.C := hcomap.symm ▸ hcoeff
      exact this
    exact Ideal.mul_mem_right _ M hC
  let Mbar : Ideal k[X] := M.map πX
  have hMbar_mem : ∀ p : A[X], πX p ∈ Mbar ↔ p ∈ M := fun p => by
    constructor
    · intro hp
      rw [Ideal.mem_map_iff_of_surjective πX hπX_surj] at hp
      rcases hp with ⟨q, hqM, hqp⟩
      have hsub : p - q ∈ RingHom.ker πX := by
        rw [RingHom.mem_ker, map_sub, hqp, sub_self]
      have := M.add_mem (hker_le_M hsub) hqM
      simpa using this
    · intro hp; exact Ideal.mem_map_of_mem πX hp
  have hMbar_max : Mbar.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => ?_, fun J x hMJ hxMbar hxJ => ?_⟩
    · have : (1 : A[X]) ∈ M := (hMbar_mem 1).mp (by simpa using h1)
      exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem M this isUnit_one)
    · obtain ⟨p, rfl⟩ := hπX_surj x
      have hpM : p ∉ M := fun hp => hxMbar ((hMbar_mem p).mpr hp)
      have h1 : (1 : A[X]) ∈ M ⊔ Ideal.span {p} :=
        (Ideal.isMaximal_iff.mp (inferInstance : M.IsMaximal)).2 (M ⊔ Ideal.span {p}) p
          le_sup_left hpM (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton p)))
      rw [Submodule.mem_sup] at h1
      rcases h1 with ⟨m, hm, s, hs, hms⟩
      rw [Ideal.mem_span_singleton] at hs
      rcases hs with ⟨q, rfl⟩
      have h1J : πX 1 ∈ J := by
        rw [← hms, map_add, map_mul]
        exact J.add_mem (hMJ (Ideal.mem_map_of_mem πX hm)) (J.mul_mem_right _ hxJ)
      simpa using h1J
  haveI : Mbar.IsMaximal := hMbar_max
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal Mbar
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have hbot : Mbar = ⊥ := by rw [hg, h0, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot]
    have hX_ne : (Polynomial.X : k[X]) ∉ Mbar := by
      rw [hbot]; exact Polynomial.X_ne_zero
    have h1 : (1 : k[X]) ∈ Mbar ⊔ Ideal.span {Polynomial.X} :=
      (Ideal.isMaximal_iff.mp hMbar_max).2 (Mbar ⊔ Ideal.span {Polynomial.X}) Polynomial.X
        le_sup_left hX_ne (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    rw [hbot, bot_sup_eq, Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨q, hq⟩
    have := congrArg (fun p : k[X] => p.eval 0) hq
    simp at this
  let fbar : k[X] := Polynomial.C g.leadingCoeff⁻¹ * g
  have hfbar_monic : fbar.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg_ne0)
  have hfbar_span : Mbar = Ideal.span {fbar} := by
    rw [hg, Ideal.submodule_span_eq]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨Polynomial.C g.leadingCoeff, ?_⟩
      simp only [fbar, mul_comm (Polynomial.C g.leadingCoeff⁻¹ * g), ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg_ne0), map_one, one_mul]
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨Polynomial.C g.leadingCoeff⁻¹, mul_comm _ _⟩
  have hd : 0 < fbar.natDegree := Nat.pos_of_ne_zero fun hdeg0 => by
    have hfbar1 : fbar = 1 := Polynomial.eq_one_of_monic_natDegree_zero hfbar_monic hdeg0
    have h1 : (1 : k[X]) ∈ Mbar := by
      rw [hfbar_span, hfbar1]; exact Ideal.subset_span (Set.mem_singleton 1)
    exact Ideal.IsMaximal.ne_top hMbar_max (Ideal.eq_top_of_isUnit_mem Mbar h1 isUnit_one)
  let d := fbar.natDegree
  have hlift_coeff : ∀ i : Fin d, ∃ a : A, π a = fbar.coeff i := fun i => hπ_surj (fbar.coeff i)
  choose cA hcA using hlift_coeff
  let f : A[X] := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (cA i) * Polynomial.X ^ (i : ℕ)
  have hf_lt : (∑ i : Fin d, Polynomial.C (cA i) * Polynomial.X ^ (i : ℕ)).degree < (d : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ
      (fun i : Fin d => Polynomial.C (cA i) * Polynomial.X ^ (i : ℕ))) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i (cA i)) (WithBot.coe_lt_coe.mpr i.2)
  have hf_monic : f.Monic := by
    have h1 : (Polynomial.X ^ d : A[X]).Monic := Polynomial.monic_X_pow d
    have hdegX : (Polynomial.X ^ d : A[X]).degree = (d : WithBot ℕ) := Polynomial.degree_X_pow d
    exact h1.add_of_left (hdegX.symm ▸ hf_lt)
  have hf_deg : f.natDegree = d := by
    have hdegX : (Polynomial.X ^ d : A[X]).degree = (d : WithBot ℕ) := Polynomial.degree_X_pow d
    have hdegf : f.degree = (d : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt (hdegX.symm ▸ hf_lt), hdegX]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdegf
  have hf_map : πX f = fbar := by
    ext n
    simp only [πX, Polynomial.coe_mapRingHom, Polynomial.coeff_map, f, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hlt : n < d
    · rw [if_neg (Nat.ne_of_lt hlt), zero_add, map_sum]
      rw [Finset.sum_eq_single ⟨n, hlt⟩]
      · simp [hcA ⟨n, hlt⟩]
      · intro i _ hi
        have hne : n ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases heq : n = d
      · subst heq
        rw [if_pos rfl, map_add, map_one, map_sum, Finset.sum_eq_zero, add_zero]
        · exact hfbar_monic.coeff_natDegree.symm
        · intro i _
          rw [if_neg (Nat.ne_of_gt i.2), map_zero]
      · have hgt : d < n := by omega
        rw [if_neg (Nat.ne_of_gt hgt), zero_add, map_sum, Finset.sum_eq_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
        · intro i _
          rw [if_neg (by omega), map_zero]
  have hf_mem : f ∈ M := (hMbar_mem f).mp (by
    rw [hf_map, hfbar_span]; exact Ideal.subset_span (Set.mem_singleton fbar))
  let C := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis' hf_monic
  haveI : Module.Finite A C := Module.Finite.of_basis pb.basis
  refine ⟨f, hf_monic, hf_deg.symm ▸ hd, hf_mem, fun s => ?_⟩
  let c : C := AdjoinRoot.mk f (s : A[X])
  let I : Ideal C := Ideal.span {c}
  have hnotMbar : πX (s : A[X]) ∉ Mbar := fun h => s.2 ((hMbar_mem s).mp h)
  have hne0 : (Ideal.Quotient.mk Mbar (πX (s : A[X])) : k[X] ⧸ Mbar) ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  letI : Field (k[X] ⧸ Mbar) := Ideal.Quotient.field Mbar
  obtain ⟨u, hu⟩ := (IsUnit.mk0 _ hne0).exists_right_inv
  obtain ⟨tbar, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨t, rfl⟩ := hπX_surj tbar
  have hmem : πX ((s : A[X]) * t - 1) ∈ Ideal.span {fbar} := by
    rw [← hfbar_span, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, map_sub,
      map_mul, map_one, hu, sub_self]
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨qbar, hqbar⟩
  obtain ⟨q, hq_eq⟩ := hπX_surj qbar
  let r : A[X] := (s : A[X]) * t - 1 - q * f
  have hr_ker : πX r = 0 := by
    simp only [r, map_sub, map_mul, hf_map, hq_eq, hqbar, mul_comm qbar fbar, sub_self]
  have hr_smul : AdjoinRoot.mk f r ∈ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A C) := by
    rw [r.as_sum_support_C_mul_X_pow, map_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    have hcoeff : r.coeff n ∈ IsLocalRing.maximalIdeal A := by
      have h0 : IsLocalRing.residue A (r.coeff n) = 0 := by
        have h := congrArg (fun p : k[X] => p.coeff n) hr_ker
        dsimp only at h
        rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at h
        exact h
      exact (IsLocalRing.residue_eq_zero_iff (r.coeff n)).mp h0
    rw [map_mul, show AdjoinRoot.mk f (Polynomial.C (r.coeff n)) = algebraMap A C (r.coeff n) from rfl,
      ← Algebra.smul_def]
    exact Submodule.smul_mem_smul hcoeff trivial
  have h1_mem : (1 : C) ∈ I.restrictScalars A ⊔ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A C) := by
    have hr_eq : AdjoinRoot.mk f r = c * AdjoinRoot.mk f t - 1 := by
      simp only [r, c, map_sub, map_mul, map_one, AdjoinRoot.mk_self, mul_zero, sub_zero]
    have h1 : (1 : C) = c * AdjoinRoot.mk f t + (-(AdjoinRoot.mk f r)) := by
      rw [hr_eq]; ring
    rw [h1]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ I (Ideal.subset_span (Set.mem_singleton c)))
      (Submodule.neg_mem _ hr_smul)
  have hsup_top : I.restrictScalars A ⊔ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A C) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup] at h1_mem
    rcases h1_mem with ⟨a, haI, b, hb, hab⟩
    have hx : x = x * a + x * b := by rw [← mul_add, hab, mul_one]
    rw [hx]
    refine Submodule.add_mem_sup (Ideal.mul_mem_left I x haI) ?_
    refine Submodule.smul_induction_on hb (fun r hr y _ => ?_) (fun y₁ y₂ h₁ h₂ => ?_)
    · rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr trivial
    · rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  let IA : Submodule A C := I.restrictScalars A
  let Q := C ⧸ IA
  haveI : Module.Finite A Q := Module.Finite.of_surjective IA.mkQ (Submodule.mkQ_surjective IA)
  have hQ_bot : (⊤ : Submodule A Q) = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal A) ⊤
      (Module.Finite.fg_top (R := A) (M := Q)) ?_
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
    intro q _
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective IA q
    have hx : x ∈ IA ⊔ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A C) :=
      hsup_top.symm ▸ trivial
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨a, haI, b, hb, rfl⟩
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero IA).mpr haI, zero_add]
    refine Submodule.smul_induction_on hb (fun r hr y _ => ?_) (fun y₁ y₂ h₁ h₂ => ?_)
    · rw [map_smul]; exact Submodule.smul_mem_smul hr trivial
    · rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  have h1I : (1 : C) ∈ I := by
    have : Submodule.Quotient.mk (p := IA) (1 : C) = 0 := by
      have hmem : Submodule.Quotient.mk (p := IA) (1 : C) ∈ (⊥ : Submodule A Q) :=
        hQ_bot ▸ trivial
      exact hmem
    exact (Submodule.Quotient.mk_eq_zero IA).mp this
  rw [Ideal.mem_span_singleton] at h1I
  rcases h1I with ⟨d', hd'⟩
  exact isUnit_of_mul_eq_one c d' hd'.symm

private lemma gorensteinLocal_poly_atMaximal {A : Type} [CommRing A] [IsGorensteinLocalRing A]
    (M : Ideal A[X]) [M.IsMaximal]
    (hcomap : M.comap Polynomial.C = IsLocalRing.maximalIdeal A) :
    IsGorensteinLocalRing (Localization.AtPrime M) := by
  obtain ⟨f, hf_monic, hd, hf_mem, hunit_C⟩ := poly_maximal_monic_gen M hcomap
  let C := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis' hf_monic
  haveI : Module.Finite A C := Module.Finite.of_basis pb.basis
  let B := Localization.AtPrime M
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing M.primeCompl B inferInstance
  let fB : B := algebraMap A[X] B f
  have hfB_nzd : ∀ b : B, fB * b = 0 → b = 0 := by
    intro b hb
    obtain ⟨p, s, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl b
    have h0 : algebraMap A[X] B (f * p) = 0 := by
      have h1 : algebraMap A[X] B (s : A[X]) * (fB * IsLocalization.mk' B p s) = 0 := by
        rw [hb, mul_zero]
      have h2 : algebraMap A[X] B (s : A[X]) * (fB * IsLocalization.mk' B p s) =
          algebraMap A[X] B (f * p) := by
        rw [map_mul, mul_left_comm, IsLocalization.mk'_spec']
      exact h2.symm.trans h1
    rw [IsLocalization.map_eq_zero_iff M.primeCompl B] at h0
    rcases h0 with ⟨u, hu⟩
    have hup : (u : A[X]) * p = 0 := by
      have hmul0 : f * ((u : A[X]) * p) = 0 := by rw [mul_left_comm]; exact hu
      by_contra hne
      have hlc : (f * ((u : A[X]) * p)).coeff (f.natDegree + ((u : A[X]) * p).natDegree) =
          f.leadingCoeff * ((u : A[X]) * p).leadingCoeff :=
        Polynomial.coeff_mul_degree_add_degree f ((u : A[X]) * p)
      rw [hmul0, Polynomial.coeff_zero, hf_monic.leadingCoeff, one_mul] at hlc
      exact Polynomial.leadingCoeff_ne_zero.mpr hne hlc.symm
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨u, hup⟩
  let φB : B →+* C := IsLocalization.lift (M := M.primeCompl) (g := AdjoinRoot.mk f) hunit_C
  have hφB_surj : Function.Surjective φB := fun x => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨algebraMap A[X] B p, IsLocalization.lift_eq (M := M.primeCompl) hunit_C p⟩
  have hφB_ker : RingHom.ker φB = Ideal.span {fB} := by
    ext b
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hb
      obtain ⟨p, s, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl b
      have hp0 : AdjoinRoot.mk f p = 0 := by
        have h1 : φB (algebraMap A[X] B p) = AdjoinRoot.mk f p :=
          IsLocalization.lift_eq (M := M.primeCompl) hunit_C p
        rw [← h1, ← IsLocalization.mk'_spec' B p s, map_mul, hb, mul_zero]
      have hpf : f ∣ p := by
        have hmem : p ∈ Ideal.span {f} := by
          have := Ideal.Quotient.eq_zero_iff_mem.mp hp0
          exact this
        exact Ideal.mem_span_singleton.mp hmem
      rcases hpf with ⟨q, rfl⟩
      refine ⟨IsLocalization.mk' B q s, ?_⟩
      apply (IsLocalization.map_units B s).mul_left_cancel
      rw [IsLocalization.mk'_spec', map_mul, mul_left_comm, IsLocalization.mk'_spec']
    · rintro ⟨q, rfl⟩
      rw [map_mul, show φB fB = AdjoinRoot.mk f f from
        IsLocalization.lift_eq (M := M.primeCompl) hunit_C f, AdjoinRoot.mk_self, zero_mul]
  let jRes : A[X] →+* ResidueField B := (IsLocalRing.residue B).comp (algebraMap A[X] B)
  have hjRes_eval : ∀ p : A[X], p.eval₂ (jRes.comp Polynomial.C) (jRes Polynomial.X) = jRes p := fun p => by
    have hhom : Polynomial.eval₂RingHom (jRes.comp Polynomial.C) (jRes Polynomial.X) = jRes := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp
    exact RingHom.congr_fun hhom p
  have hjRes_f : f.eval₂ (jRes.comp Polynomial.C) (jRes Polynomial.X) = 0 := by
    rw [hjRes_eval f]
    exact (IsLocalRing.residue_eq_zero_iff fB).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff B M f).mpr hf_mem)
  let qC : C →+* ResidueField B := AdjoinRoot.lift (jRes.comp Polynomial.C) (jRes Polynomial.X) hjRes_f
  have hqC_mk : ∀ p : A[X], qC (AdjoinRoot.mk f p) = jRes p := fun p => by
    rw [AdjoinRoot.lift_mk, hjRes_eval]
  have hqC_comp : ∀ b : B, qC (φB b) = IsLocalRing.residue B b := fun b => by
    obtain ⟨p, s, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl b
    have hs_u : IsUnit (IsLocalRing.residue B (algebraMap A[X] B (s : A[X]))) :=
      (IsLocalization.map_units B s).map (IsLocalRing.residue B)
    apply hs_u.mul_left_cancel
    rw [← map_mul, IsLocalization.mk'_spec']
    have h1 : qC (φB (algebraMap A[X] B (s : A[X]))) =
        IsLocalRing.residue B (algebraMap A[X] B (s : A[X])) := by
      rw [show φB (algebraMap A[X] B (s : A[X])) = AdjoinRoot.mk f (s : A[X]) from
        IsLocalization.lift_eq (M := M.primeCompl) hunit_C (s : A[X]), hqC_mk]
      rfl
    rw [← h1, ← map_mul, ← map_mul, IsLocalization.mk'_spec',
      show φB (algebraMap A[X] B p) = AdjoinRoot.mk f p from
        IsLocalization.lift_eq (M := M.primeCompl) hunit_C p, hqC_mk]
    rfl
  letI : Algebra B C := φB.toAlgebra
  letI : Module C (ResidueField B) := Module.compHom (ResidueField B) qC
  haveI : IsScalarTower B C (ResidueField B) := ⟨fun b c x => by
    change qC (φB b * c) * x = IsLocalRing.residue B b * (qC c * x)
    rw [map_mul, hqC_comp b, mul_assoc]⟩
  let W := ModWrap (ResidueField B)
  letI : Module C W :=
    { smul := fun c w => ⟨qC c * w.val⟩
      one_smul := fun w => by cases w; exact congrArg ModWrap.mk (by rw [qC.map_one, one_mul])
      mul_smul := fun c₁ c₂ w => by
        cases w; exact congrArg ModWrap.mk (by rw [qC.map_mul, mul_assoc]; rfl)
      smul_zero := fun c => congrArg ModWrap.mk (mul_zero _)
      smul_add := fun c w₁ w₂ => by
        cases w₁; cases w₂; exact congrArg ModWrap.mk (mul_add _ _ _)
      add_smul := fun c₁ c₂ w => by
        cases w; exact congrArg ModWrap.mk (by rw [qC.map_add, add_mul]; rfl)
      zero_smul := fun w => by
        cases w; exact congrArg ModWrap.mk (by rw [qC.map_zero, zero_mul]) }
  letI : Module A W :=
    { smul := fun a w => (algebraMap A C a) • w
      one_smul := fun w => by change (algebraMap A C 1) • w = w; rw [map_one, one_smul]
      mul_smul := fun a₁ a₂ w => by
        change (algebraMap A C (a₁ * a₂)) • w = (algebraMap A C a₁) • ((algebraMap A C a₂) • w)
        rw [map_mul, mul_smul]
      smul_zero := fun a => smul_zero (algebraMap A C a)
      smul_add := fun a w₁ w₂ => smul_add (algebraMap A C a) w₁ w₂
      add_smul := fun a₁ a₂ w => by
        change (algebraMap A C (a₁ + a₂)) • w = (algebraMap A C a₁) • w + (algebraMap A C a₂) • w
        rw [map_add, add_smul]
      zero_smul := fun w => by change (algebraMap A C 0) • w = 0; rw [map_zero, zero_smul] }
  haveI : IsScalarTower A C W := ⟨fun a c w => by
    change (a • c) • w = (algebraMap A C a) • (c • w)
    rw [Algebra.smul_def, mul_smul]⟩
  let w1 : W := ⟨1⟩
  let surjCW : C →ₗ[A] W :=
    { toFun := fun c => c • w1
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ w1
      map_smul' := fun a c => by
        change (a • c) • w1 = a • (c • w1)
        exact smul_assoc a c w1 }
  have hsurjW : Function.Surjective surjCW := by
    intro w
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective w.val
    refine ⟨φB b, ?_⟩
    cases w
    change ModWrap.mk (qC (φB b) * 1) = _
    rw [hqC_comp b, mul_one]
    exact congrArg ModWrap.mk hb
  haveI : Module.Finite A W := Module.Finite.of_surjective surjCW hsurjW
  let eW : W ≃ₗ[C] ResidueField B :=
    { toFun := fun w => w.val
      invFun := fun x => ⟨x⟩
      left_inv := fun w => by cases w; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨n, hn1, hvanA⟩ := gorensteinLocal_ext_fg_vanish (A := A)
  refine ⟨n + 1, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have hA : Subsingleton (Abelian.Ext.{0} (of.{0} A W) (of.{0} A A) (k + 1)) :=
    hvanA W (k + 1) (by omega)
  have hC : Subsingleton (Abelian.Ext.{0} (of.{0} C W) (of.{0} C C) (k + 1)) :=
    ext_adjoinRoot_vanish f hf_monic hd k W hA
  have hCres : Subsingleton (Abelian.Ext.{0} (of.{0} C (ResidueField B)) (of.{0} C C) (k + 1)) :=
    ext_subsingleton_of_iso_left eW (of.{0} C C) (k + 1) hC
  exact rees_ext_vanish (B := B) (C := C) fB hfB_nzd hφB_surj hφB_ker k (ResidueField B) hCres

private noncomputable def locAtPrime_comp_equiv {R : Type} [CommRing R]
    (p m : Ideal R) [p.IsPrime] [m.IsMaximal] (hpm : p ≤ m)
    [hq : (p.map (algebraMap R (Localization.AtPrime m))).IsPrime] :
    Localization.AtPrime (p.map (algebraMap R (Localization.AtPrime m))) ≃+*
      Localization.AtPrime p := by
  let Rm := Localization.AtPrime m
  let q : Ideal Rm := p.map (algebraMap R Rm)
  have hdisj : Disjoint (m.primeCompl : Set R) (p : Set R) :=
    Set.disjoint_left.mpr fun x hxm hxp => hxm (hpm hxp)
  have hcomap_q : q.comap (algebraMap R Rm) = p :=
    IsLocalization.comap_map_of_isPrime_disjoint m.primeCompl Rm p inferInstance hdisj
  let Rp := Localization.AtPrime p
  let Rq := Localization.AtPrime q
  have hunit_mp : ∀ s : m.primeCompl, IsUnit (algebraMap R Rp (s : R)) := fun s =>
    IsLocalization.map_units Rp (⟨(s : R), fun h => s.2 (hpm h)⟩ : p.primeCompl)
  let fmp : Rm →+* Rp := IsLocalization.lift (M := m.primeCompl) hunit_mp
  have hunit_qp : ∀ z : q.primeCompl, IsUnit (fmp (z : Rm)) := by
    intro z
    obtain ⟨a, s, hz⟩ := IsLocalization.mk'_surjective m.primeCompl (z : Rm)
    have ha : a ∉ p := by
      intro hap
      apply z.2
      rw [← hz]
      have h1 : IsLocalization.mk' Rm a s = IsLocalization.mk' Rm 1 s * algebraMap R Rm a := by
        apply (IsLocalization.map_units Rm s).mul_left_cancel
        rw [IsLocalization.mk'_spec', ← mul_assoc, IsLocalization.mk'_spec', map_one, one_mul]
      rw [h1]
      exact Ideal.mul_mem_left q _ (Ideal.mem_map_of_mem _ hap)
    have hmul : algebraMap R Rp (s : R) * fmp (z : Rm) = algebraMap R Rp a := by
      rw [← show fmp (algebraMap R Rm (s : R)) = algebraMap R Rp (s : R) from
          IsLocalization.lift_eq (M := m.primeCompl) hunit_mp (s : R),
        ← map_mul, ← hz, IsLocalization.mk'_spec',
        show fmp (algebraMap R Rm a) = algebraMap R Rp a from
          IsLocalization.lift_eq (M := m.primeCompl) hunit_mp a]
    have ha_u : IsUnit (algebraMap R Rp a) := IsLocalization.map_units Rp (⟨a, ha⟩ : p.primeCompl)
    exact isUnit_of_mul_isUnit_right (hmul.symm ▸ ha_u)
  let fwd : Rq →+* Rp := IsLocalization.lift (M := q.primeCompl) hunit_qp
  have hunit_pq : ∀ s : p.primeCompl, IsUnit (((algebraMap Rm Rq).comp (algebraMap R Rm)) (s : R)) := fun s => by
    have hnotq : algebraMap R Rm (s : R) ∉ q := fun h =>
      s.2 ((SetLike.ext_iff.mp hcomap_q (s : R)).mp h)
    exact IsLocalization.map_units Rq (⟨algebraMap R Rm (s : R), hnotq⟩ : q.primeCompl)
  let bwd : Rp →+* Rq := IsLocalization.lift (M := p.primeCompl) hunit_pq
  refine RingEquiv.ofHomInv fwd bwd ?_ ?_
  · apply IsLocalization.ringHom_ext (M := q.primeCompl) (S := Rq)
    apply IsLocalization.ringHom_ext (M := m.primeCompl) (S := Rm)
    apply RingHom.ext; intro r
    change bwd (fwd (algebraMap Rm Rq (algebraMap R Rm r))) = algebraMap Rm Rq (algebraMap R Rm r)
    rw [show fwd (algebraMap Rm Rq (algebraMap R Rm r)) = fmp (algebraMap R Rm r) from
      IsLocalization.lift_eq (M := q.primeCompl) hunit_qp (algebraMap R Rm r)]
    rw [show fmp (algebraMap R Rm r) = algebraMap R Rp r from
      IsLocalization.lift_eq (M := m.primeCompl) hunit_mp r]
    exact IsLocalization.lift_eq (M := p.primeCompl) hunit_pq r
  · apply IsLocalization.ringHom_ext (M := p.primeCompl) (S := Rp)
    apply RingHom.ext; intro r
    change fwd (bwd (algebraMap R Rp r)) = algebraMap R Rp r
    rw [show bwd (algebraMap R Rp r) = algebraMap Rm Rq (algebraMap R Rm r) from
      IsLocalization.lift_eq (M := p.primeCompl) hunit_pq r]
    rw [show fwd (algebraMap Rm Rq (algebraMap R Rm r)) = fmp (algebraMap R Rm r) from
      IsLocalization.lift_eq (M := q.primeCompl) hunit_qp (algebraMap R Rm r)]
    exact IsLocalization.lift_eq (M := m.primeCompl) hunit_mp r

private lemma poly_loc_clear_denom {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime]
    (g : (Localization.AtPrime p)[X]) :
    ∃ (s : p.primeCompl) (f : R[X]),
      Polynomial.C (algebraMap R (Localization.AtPrime p) (s : R)) * g =
        Polynomial.mapRingHom (algebraMap R (Localization.AtPrime p)) f := by
  let Rp := Localization.AtPrime p
  have hcoeff : ∀ n : ℕ, ∃ (a : R) (s : p.primeCompl),
      IsLocalization.mk' Rp a s = g.coeff n := fun n => IsLocalization.mk'_surjective p.primeCompl _
  choose aN sN hsN using hcoeff
  let s : p.primeCompl := ∏ n ∈ g.support, sN n
  have hb : ∀ n ∈ g.support, ∃ b : R,
      algebraMap R Rp b = algebraMap R Rp (s : R) * g.coeff n := by
    intro n hn
    have hdvd : (sN n : R) ∣ (s : R) := by
      rw [Submonoid.coe_finset_prod]
      exact Finset.dvd_prod_of_mem (fun i => (sN i : R)) hn
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q * aN n, ?_⟩
    calc
      algebraMap R Rp (q * aN n)
          = algebraMap R Rp q * algebraMap R Rp (aN n) := map_mul _ _ _
      _ = algebraMap R Rp q * (algebraMap R Rp (sN n : R) * IsLocalization.mk' Rp (aN n) (sN n)) := by
            rw [IsLocalization.mk'_spec']
      _ = (algebraMap R Rp (sN n : R) * algebraMap R Rp q) * g.coeff n := by
            rw [hsN n]; ring
      _ = algebraMap R Rp (s : R) * g.coeff n := by rw [← map_mul, ← hq]
  classical
  let f : R[X] := ∑ n ∈ g.support, Polynomial.C (if h : n ∈ g.support then Classical.choose (hb n h) else 0) * Polynomial.X ^ n
  refine ⟨s, f, ?_⟩
  ext n
  simp only [Polynomial.coeff_C_mul, Polynomial.coe_mapRingHom, Polynomial.coeff_map, f,
    Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n ∈ g.support
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_X_pow, if_pos rfl, mul_one, dif_pos hn]
      exact (Classical.choose_spec (hb n hn)).symm
    · intro k _ hkn
      rw [Polynomial.coeff_X_pow, if_neg hkn.symm, mul_zero]
    · intro h; exact absurd hn h
  · have hg0 : g.coeff n = 0 := Polynomial.not_mem_support_iff.mp hn
    rw [hg0, mul_zero, Finset.sum_eq_zero, map_zero]
    intro k hk
    have hkn : n ≠ k := fun h => hn (h ▸ hk)
    rw [Polynomial.coeff_X_pow, if_neg hkn, mul_zero]

private lemma poly_loc_comap_eq {R : Type} [CommRing R] (M : Ideal R[X]) [M.IsMaximal] :
    letI : (M.comap Polynomial.C).IsPrime := Ideal.IsPrime.comap Polynomial.C
    (M.map (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime (M.comap Polynomial.C))))).comap
      (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime (M.comap Polynomial.C)))) = M := by
  let p : Ideal R := M.comap Polynomial.C
  haveI : p.IsPrime := Ideal.IsPrime.comap Polynomial.C
  let Rp := Localization.AtPrime p
  let φ : R[X] →+* Rp[X] := Polynomial.mapRingHom (algebraMap R Rp)
  let M' : Ideal Rp[X] := M.map φ
  ext f
  constructor
  · intro hf
    change φ f ∈ M' at hf
    have hmem : ∀ g ∈ M', ∃ (s' : p.primeCompl) (m : R[X]), m ∈ M ∧
        Polynomial.C (algebraMap R Rp (s' : R)) * g = φ m := by
      intro g hg
      refine Submodule.span_induction (p := fun g _ => ∃ (s' : p.primeCompl) (m : R[X]),
        m ∈ M ∧ Polynomial.C (algebraMap R Rp (s' : R)) * g = φ m) ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨m, hm, rfl⟩
        exact ⟨1, m, hm, by simp⟩
      · exact ⟨1, 0, M.zero_mem, by simp⟩
      · rintro g₁ g₂ _ _ ⟨s₁, m₁, hm₁, h₁⟩ ⟨s₂, m₂, hm₂, h₂⟩
        refine ⟨s₁ * s₂, Polynomial.C (s₂ : R) * m₁ + Polynomial.C (s₁ : R) * m₂,
          M.add_mem (M.mul_mem_left _ hm₁) (M.mul_mem_left _ hm₂), ?_⟩
        simp only [Submonoid.coe_mul, map_mul, map_add, φ, Polynomial.coe_mapRingHom,
          Polynomial.map_C]
        rw [mul_add]
        have ha : Polynomial.C (algebraMap R Rp (s₁ : R)) * Polynomial.C (algebraMap R Rp (s₂ : R)) * g₁ =
            Polynomial.C (algebraMap R Rp (s₂ : R)) * (Polynomial.C (algebraMap R Rp (s₁ : R)) * g₁) := by ring
        have hb : Polynomial.C (algebraMap R Rp (s₁ : R)) * Polynomial.C (algebraMap R Rp (s₂ : R)) * g₂ =
            Polynomial.C (algebraMap R Rp (s₁ : R)) * (Polynomial.C (algebraMap R Rp (s₂ : R)) * g₂) := by ring
        rw [ha, hb, h₁, h₂]
        rfl
      · rintro a g _ ⟨s₁, m₁, hm₁, h₁⟩
        obtain ⟨s₂, fa, hfa⟩ := poly_loc_clear_denom p a
        change Polynomial.C (algebraMap R Rp (s₂ : R)) * a = φ fa at hfa
        refine ⟨s₂ * s₁, fa * m₁, M.mul_mem_left _ hm₁, ?_⟩
        simp only [Submonoid.coe_mul, map_mul]
        calc
          Polynomial.C (algebraMap R Rp (s₂ : R)) * Polynomial.C (algebraMap R Rp (s₁ : R)) * (a * g)
              = (Polynomial.C (algebraMap R Rp (s₂ : R)) * a) *
                (Polynomial.C (algebraMap R Rp (s₁ : R)) * g) := by ring
          _ = φ fa * φ m₁ := by rw [hfa, h₁]
    obtain ⟨s', m, hm, hsm⟩ := hmem (φ f) hf
    have hzero : φ (Polynomial.C (s' : R) * f - m) = 0 := by
      rw [map_sub, map_mul, show φ (Polynomial.C (s' : R)) = Polynomial.C (algebraMap R Rp (s' : R)) from
        Polynomial.map_C _, hsm, sub_self]
    let h := Polynomial.C (s' : R) * f - m
    have hkill : ∀ n : ℕ, ∃ t : p.primeCompl, (t : R) * h.coeff n = 0 := fun n => by
      have h0 : algebraMap R Rp (h.coeff n) = 0 := by
        have := congrArg (fun q : Rp[X] => q.coeff n) hzero
        dsimp only at this
        rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at this
        exact this
      exact (IsLocalization.map_eq_zero_iff p.primeCompl Rp _).mp h0
    choose tN htN using hkill
    let t : p.primeCompl := ∏ n ∈ h.support, tN n
    have hth : Polynomial.C (t : R) * h = 0 := by
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
      by_cases hn : n ∈ h.support
      · have hdvd : (tN n : R) ∣ (t : R) := by
          rw [Submonoid.coe_finset_prod]
          exact Finset.dvd_prod_of_mem (fun i => (tN i : R)) hn
        rcases hdvd with ⟨q, hq⟩
        rw [hq, mul_comm (tN n : R) q, mul_assoc, htN n, mul_zero]
      · rw [Polynomial.not_mem_support_iff.mp hn, mul_zero]
    have hmemM : Polynomial.C ((t * s' : p.primeCompl) : R) * f ∈ M := by
      have heq : Polynomial.C ((t * s' : p.primeCompl) : R) * f =
          Polynomial.C (t : R) * h + Polynomial.C (t : R) * m := by
        simp only [h, Submonoid.coe_mul, map_mul]; ring
      rw [heq, hth, zero_add]
      exact M.mul_mem_left _ hm
    rcases Ideal.IsPrime.mem_or_mem inferInstance hmemM with hts | hfM
    · exact absurd hts (t * s').2
    · exact hfM
  · intro hf; exact Ideal.mem_map_of_mem φ hf

private lemma poly_loc_maximal {R : Type} [CommRing R] (M : Ideal R[X]) [M.IsMaximal] :
    letI : (M.comap Polynomial.C).IsPrime := Ideal.IsPrime.comap Polynomial.C
    let Rp := Localization.AtPrime (M.comap Polynomial.C)
    let φ : R[X] →+* Rp[X] := Polynomial.mapRingHom (algebraMap R Rp)
    (M.map φ).IsMaximal ∧ (M.map φ).comap Polynomial.C = IsLocalRing.maximalIdeal Rp := by
  let p : Ideal R := M.comap Polynomial.C
  haveI : p.IsPrime := Ideal.IsPrime.comap Polynomial.C
  let Rp := Localization.AtPrime p
  let φ : R[X] →+* Rp[X] := Polynomial.mapRingHom (algebraMap R Rp)
  let M' : Ideal Rp[X] := M.map φ
  have hcomap_M' : M'.comap φ = M := poly_loc_comap_eq M
  have hM'_max : M'.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => ?_, fun J g hMJ hgM' hgJ => ?_⟩
    · have : (1 : R[X]) ∈ M := by rw [← hcomap_M']; simpa using h1
      exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem M this isUnit_one)
    · obtain ⟨s, f, hsf⟩ := poly_loc_clear_denom p g
      have hfM : f ∉ M := by
        intro hfM
        apply hgM'
        have h1 : Polynomial.C (IsLocalization.mk' Rp 1 s) *
            (Polynomial.C (algebraMap R Rp (s : R)) * g) = g := by
          rw [← mul_assoc, ← map_mul, mul_comm (IsLocalization.mk' Rp 1 s),
            IsLocalization.mk'_spec', map_one, map_one, one_mul]
        rw [← h1, hsf]
        exact Ideal.mul_mem_left M' _ (Ideal.mem_map_of_mem φ hfM)
      have h1 : (1 : R[X]) ∈ M ⊔ Ideal.span {f} :=
        (Ideal.isMaximal_iff.mp (inferInstance : M.IsMaximal)).2 (M ⊔ Ideal.span {f}) f
          le_sup_left hfM (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f)))
      rw [Submodule.mem_sup] at h1
      rcases h1 with ⟨m, hm, q, hq, hmq⟩
      rw [Ideal.mem_span_singleton] at hq
      rcases hq with ⟨r, rfl⟩
      have h1J : φ 1 ∈ J := by
        rw [← hmq, map_add, map_mul, ← hsf]
        exact J.add_mem (hMJ (Ideal.mem_map_of_mem φ hm))
          (J.mul_mem_right _ (J.mul_mem_left _ hgJ))
      simpa using h1J
  have hM'_comap : M'.comap Polynomial.C = IsLocalRing.maximalIdeal Rp := by
    ext z
    obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    rw [Ideal.mem_comap]
    have hunit : IsUnit (Polynomial.C (algebraMap R Rp (s : R))) :=
      (IsLocalization.map_units Rp s).map Polynomial.C
    have hmul_iff : Polynomial.C (IsLocalization.mk' Rp a s) ∈ M' ↔
        Polynomial.C (algebraMap R Rp (s : R)) * Polynomial.C (IsLocalization.mk' Rp a s) ∈ M' := by
      constructor
      · exact fun h => M'.mul_mem_left _ h
      · intro h
        obtain ⟨u, hu⟩ := hunit.exists_left_inv
        have := M'.mul_mem_left u h
        rwa [← mul_assoc, hu, one_mul] at this
    rw [hmul_iff, ← map_mul, IsLocalization.mk'_spec']
    have hphi : Polynomial.C (algebraMap R Rp a) = φ (Polynomial.C a) := (Polynomial.map_C _).symm
    rw [hphi]
    have h1 : φ (Polynomial.C a) ∈ M' ↔ a ∈ p := by
      change Polynomial.C a ∈ M'.comap φ ↔ Polynomial.C a ∈ M
      rw [hcomap_M']
    rw [h1]
    constructor
    · intro hap
      have h1 : algebraMap R Rp a = algebraMap R Rp (s : R) * IsLocalization.mk' Rp a s :=
        (IsLocalization.mk'_spec' Rp a s).symm
      have hmem : algebraMap R Rp a ∈ IsLocalRing.maximalIdeal Rp :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff Rp p a).mpr hap
      rw [h1] at hmem
      obtain ⟨u, hu⟩ := (IsLocalization.map_units Rp s).exists_left_inv
      have := Ideal.mul_mem_left (IsLocalRing.maximalIdeal Rp) u hmem
      rwa [← mul_assoc, hu, one_mul] at this
    · intro hz
      have hmem : algebraMap R Rp a ∈ IsLocalRing.maximalIdeal Rp := by
        rw [← IsLocalization.mk'_spec' Rp a s]
        exact Ideal.mul_mem_left _ _ hz
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Rp p a).mp hmem
  exact ⟨hM'_max, hM'_comap⟩

private noncomputable def poly_loc_equiv {R : Type} [CommRing R] (M : Ideal R[X]) [M.IsMaximal]
    [hM' : (M.map (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime (M.comap Polynomial.C))))).IsPrime] :
    Localization.AtPrime
      (M.map (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime (M.comap Polynomial.C))))) ≃+*
      Localization.AtPrime M := by
  let p : Ideal R := M.comap Polynomial.C
  haveI : p.IsPrime := Ideal.IsPrime.comap Polynomial.C
  let Rp := Localization.AtPrime p
  let φ : R[X] →+* Rp[X] := Polynomial.mapRingHom (algebraMap R Rp)
  let M' : Ideal Rp[X] := M.map φ
  have hcomap_M' : M'.comap φ = M := poly_loc_comap_eq M
  let RM := Localization.AtPrime M
  let RM' := Localization.AtPrime M'
  have hunit_pM : ∀ s : p.primeCompl, IsUnit (((algebraMap R[X] RM).comp Polynomial.C) (s : R)) := fun s =>
    IsLocalization.map_units RM (⟨Polynomial.C (s : R), s.2⟩ : M.primeCompl)
  let fRpM : Rp →+* RM := IsLocalization.lift (M := p.primeCompl) hunit_pM
  let ψ : Rp[X] →+* RM := Polynomial.eval₂RingHom fRpM (algebraMap R[X] RM Polynomial.X)
  have hψ_comp : ψ.comp φ = algebraMap R[X] RM := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact IsLocalization.lift_eq (M := p.primeCompl) hunit_pM r
    · simp [φ, ψ]
  have hunit_M'M : ∀ g : M'.primeCompl, IsUnit (ψ (g : Rp[X])) := by
    intro g
    obtain ⟨s, f, hsf⟩ := poly_loc_clear_denom p (g : Rp[X])
    have hfM : f ∉ M := by
      intro hfM
      apply g.2
      have h1 : Polynomial.C (IsLocalization.mk' Rp 1 s) *
          (Polynomial.C (algebraMap R Rp (s : R)) * (g : Rp[X])) = g := by
        rw [← mul_assoc, ← map_mul, mul_comm (IsLocalization.mk' Rp 1 s),
          IsLocalization.mk'_spec', map_one, map_one, one_mul]
      rw [← h1, hsf]
      exact Ideal.mul_mem_left M' _ (Ideal.mem_map_of_mem φ hfM)
    have hmul : ψ (Polynomial.C (algebraMap R Rp (s : R))) * ψ (g : Rp[X]) =
        algebraMap R[X] RM f := by
      rw [← map_mul, hsf]
      exact RingHom.congr_fun hψ_comp f
    have hf_u : IsUnit (algebraMap R[X] RM f) := IsLocalization.map_units RM (⟨f, hfM⟩ : M.primeCompl)
    exact isUnit_of_mul_isUnit_right (hmul.symm ▸ hf_u)
  let fwd : RM' →+* RM := IsLocalization.lift (M := M'.primeCompl) hunit_M'M
  have hunit_MM' : ∀ f : M.primeCompl, IsUnit (((algebraMap Rp[X] RM').comp φ) (f : R[X])) := fun f => by
    have hfM' : φ (f : R[X]) ∉ M' := fun h =>
      f.2 ((SetLike.ext_iff.mp hcomap_M' (f : R[X])).mp h)
    exact IsLocalization.map_units RM' (⟨φ (f : R[X]), hfM'⟩ : M'.primeCompl)
  let bwd : RM →+* RM' := IsLocalization.lift (M := M.primeCompl) hunit_MM'
  refine RingEquiv.ofHomInv fwd bwd ?_ ?_
  · apply IsLocalization.ringHom_ext (M := M'.primeCompl) (S := RM')
    apply Polynomial.ringHom_ext
    · intro z
      obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
      change bwd (fwd (algebraMap Rp[X] RM' (Polynomial.C (IsLocalization.mk' Rp a s)))) =
        algebraMap Rp[X] RM' (Polynomial.C (IsLocalization.mk' Rp a s))
      rw [show fwd (algebraMap Rp[X] RM' (Polynomial.C (IsLocalization.mk' Rp a s))) =
          ψ (Polynomial.C (IsLocalization.mk' Rp a s)) from
        IsLocalization.lift_eq (M := M'.primeCompl) hunit_M'M _]
      rw [show ψ (Polynomial.C (IsLocalization.mk' Rp a s)) = fRpM (IsLocalization.mk' Rp a s) from by
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]]
      have hs_u : IsUnit (algebraMap Rp[X] RM' (Polynomial.C (algebraMap R Rp (s : R)))) :=
        ((IsLocalization.map_units Rp s).map Polynomial.C).map (algebraMap Rp[X] RM')
      apply hs_u.mul_left_cancel
      rw [← map_mul, ← map_mul, IsLocalization.mk'_spec']
      have h1 : bwd (fRpM (algebraMap R Rp (s : R))) =
          algebraMap Rp[X] RM' (Polynomial.C (algebraMap R Rp (s : R))) := by
        rw [show fRpM (algebraMap R Rp (s : R)) = algebraMap R[X] RM (Polynomial.C (s : R)) from
          IsLocalization.lift_eq (M := p.primeCompl) hunit_pM (s : R)]
        rw [show bwd (algebraMap R[X] RM (Polynomial.C (s : R))) =
            algebraMap Rp[X] RM' (φ (Polynomial.C (s : R))) from
          IsLocalization.lift_eq (M := M.primeCompl) hunit_MM' (Polynomial.C (s : R))]
        simp [φ]
      rw [← h1, ← map_mul, ← map_mul, IsLocalization.mk'_spec']
      rw [show fRpM (algebraMap R Rp a) = algebraMap R[X] RM (Polynomial.C a) from
        IsLocalization.lift_eq (M := p.primeCompl) hunit_pM a]
      rw [show bwd (algebraMap R[X] RM (Polynomial.C a)) =
          algebraMap Rp[X] RM' (φ (Polynomial.C a)) from
        IsLocalization.lift_eq (M := M.primeCompl) hunit_MM' (Polynomial.C a)]
      simp [φ]
    · change bwd (fwd (algebraMap Rp[X] RM' Polynomial.X)) = algebraMap Rp[X] RM' Polynomial.X
      rw [show fwd (algebraMap Rp[X] RM' Polynomial.X) = ψ Polynomial.X from
        IsLocalization.lift_eq (M := M'.primeCompl) hunit_M'M Polynomial.X]
      rw [show ψ Polynomial.X = algebraMap R[X] RM Polynomial.X from by
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]]
      rw [show bwd (algebraMap R[X] RM Polynomial.X) = algebraMap Rp[X] RM' (φ Polynomial.X) from
        IsLocalization.lift_eq (M := M.primeCompl) hunit_MM' Polynomial.X]
      simp [φ]
  · apply IsLocalization.ringHom_ext (M := M.primeCompl) (S := RM)
    apply RingHom.ext; intro f
    change fwd (bwd (algebraMap R[X] RM f)) = algebraMap R[X] RM f
    rw [show bwd (algebraMap R[X] RM f) = algebraMap Rp[X] RM' (φ f) from
      IsLocalization.lift_eq (M := M.primeCompl) hunit_MM' f]
    rw [show fwd (algebraMap Rp[X] RM' (φ f)) = ψ (φ f) from
      IsLocalization.lift_eq (M := M'.primeCompl) hunit_M'M (φ f)]
    exact RingHom.congr_fun hψ_comp f

end FateX65

/--
If \( A \) is a Neotherian Gorenstein ring, then so is the polynomial ring \( A[X] \).
-/
theorem Polynomial.isGorensteinRing {R : Type} [CommRing R] [IsGorensteinRing R] :
    IsGorensteinRing R[X] := by
  refine ⟨fun M hM => ?_⟩
  haveI : M.IsMaximal := hM
  let p : Ideal R := M.comap Polynomial.C
  haveI : p.IsPrime := Ideal.IsPrime.comap Polynomial.C
  obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top inferInstance)
  haveI : m.IsMaximal := hm_max
  haveI : IsGorensteinLocalRing (Localization.AtPrime m) :=
    IsGorensteinRing.localization_maximal_isGorensteinLocalRing m hm_max
  let Rm := Localization.AtPrime m
  let q : Ideal Rm := p.map (algebraMap R Rm)
  have hdisj : Disjoint (m.primeCompl : Set R) (p : Set R) :=
    Set.disjoint_left.mpr fun x hxm hxp => hxm (hpm hxp)
  haveI : q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Rm p inferInstance hdisj
  haveI : IsGorensteinLocalRing (Localization.AtPrime q) :=
    FateX65.gorensteinLocal_localization q
  haveI : IsGorensteinLocalRing (Localization.AtPrime p) :=
    FateX65.isGorensteinLocalRing_of_ringEquiv (FateX65.locAtPrime_comp_equiv p m hpm)
  obtain ⟨hM'_max, hM'_comap⟩ := FateX65.poly_loc_maximal M
  let M' := M.map (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime p)))
  haveI : M'.IsMaximal := hM'_max
  haveI : IsGorensteinLocalRing (Localization.AtPrime M') :=
    FateX65.gorensteinLocal_poly_atMaximal M' hM'_comap
  exact FateX65.isGorensteinLocalRing_of_ringEquiv (A := Localization.AtPrime M')
    (FateX65.poly_loc_equiv M)
