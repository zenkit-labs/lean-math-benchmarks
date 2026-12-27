import Mathlib

section

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
variable (G : Type) [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]

/-- The set of fixed points under a group action, as a subring. -/
def FixedPoints.subring : Subring B where
  __ := FixedPoints.addSubgroup G B
  __ := FixedPoints.submonoid G B

/-- The set of fixed points under a group action, as a subalgebra. -/
def FixedPoints.subalgebra : Subalgebra A B where
  __ := FixedPoints.addSubgroup G B
  __ := FixedPoints.submonoid G B
  algebraMap_mem' r := by simp

end

section

open CategoryTheory Abelian

variable {R : Type} [CommRing R]

instance : CategoryTheory.HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (ModuleCat R)

noncomputable def moduleDepth (N M : ModuleCat.{0} R) : ℕ∞ :=
  sSup {n : ℕ∞ | ∀ i : ℕ, i < n → Subsingleton (CategoryTheory.Abelian.Ext.{0} N M i)}

noncomputable def Ideal.depth (I : Ideal R) (M : ModuleCat.{0} R) : ℕ∞ :=
  moduleDepth (ModuleCat.of R (R ⧸ I)) M

noncomputable def IsLocalRing.depth [IsLocalRing R] (M : ModuleCat.{0} R) : ℕ∞ :=
  (IsLocalRing.maximalIdeal R).depth M

variable (R)

class IsCohenMacaulayLocalRing : Prop extends IsLocalRing R where
  depth_eq_dim : ringKrullDim R = IsLocalRing.depth (ModuleCat.of R R)

class IsCohenMacaulayRing : Prop where
  CM_localize : ∀ p : Ideal R, ∀ (_ : p.IsPrime), IsCohenMacaulayLocalRing (Localization.AtPrime p)

end

namespace FATE_X_71_Aux

open CategoryTheory Abelian DerivedCategory

/-! ### Module 1: Ext & Depth machinery -/

section ExtDepth

variable {R : Type} [CommRing R]

private lemma smul_id_natural_cochain (r : R)
    {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) :
    (r • 𝟙 K) ≫ f = f ≫ (r • 𝟙 L) := by
  ext n x
  change f.f n (r • x) = r • f.f n x
  exact map_smul (f.f n).hom r x

private lemma ext_comp_smul_eq_smul_comp (r : R)
    {X Y : ModuleCat.{0} R} {n : ℕ} (α : Abelian.Ext.{0} X Y n) :
    α.comp (Abelian.Ext.mk₀ (r • 𝟙 Y)) (add_zero n) =
      (Abelian.Ext.mk₀ (r • 𝟙 X)).comp α (zero_add n) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  apply Abelian.Ext.ext
  rw [Abelian.Ext.comp_hom, Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, Abelian.Ext.mk₀_hom,
    ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
  let W := HomologicalComplex.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ)
  let τ : (Q : CochainComplex (ModuleCat.{0} R) ℤ ⥤ DerivedCategory (ModuleCat.{0} R)) ⟶ Q :=
    { app := fun K => Q.map (r • 𝟙 K)
      naturality := fun {K L} f => by
        rw [← Q.map_comp, ← Q.map_comp, smul_id_natural_cochain] }
  let η : (𝟭 (DerivedCategory (ModuleCat.{0} R))) ⟶ 𝟭 _ :=
    Localization.liftNatTrans Q W Q Q (𝟭 _) (𝟭 _) τ
  have hη : ∀ K, η.app (Q.obj K) = Q.map (r • 𝟙 K) := fun K => by
    simp [η, τ]
  have h_single : ∀ Z : ModuleCat.{0} R,
      (singleFunctor (ModuleCat.{0} R) 0).map (r • 𝟙 Z) =
        η.app ((singleFunctor (ModuleCat.{0} R) 0).obj Z) := by
    intro Z
    let e := ((SingleFunctors.evaluation _ _ 0).mapIso (singleFunctorsPostcompQIso (ModuleCat.{0} R))).app Z
    have hnat : η.app ((singleFunctor (ModuleCat.{0} R) 0).obj Z) ≫ e.hom =
        e.hom ≫ η.app (Q.obj (((CochainComplex.singleFunctors (ModuleCat.{0} R)).functor 0).obj Z)) :=
      (η.naturality e.hom).symm
    have h1 : (singleFunctor (ModuleCat.{0} R) 0).map (r • 𝟙 Z) ≫ e.hom =
        e.hom ≫ Q.map (((CochainComplex.singleFunctors (ModuleCat.{0} R)).functor 0).map (r • 𝟙 Z)) :=
      ((SingleFunctors.evaluation _ _ 0).mapIso (singleFunctorsPostcompQIso (ModuleCat.{0} R))).hom.naturality (r • 𝟙 Z)
    have h2 : ((CochainComplex.singleFunctors (ModuleCat.{0} R)).functor 0).map (r • 𝟙 Z) =
        r • 𝟙 (((CochainComplex.singleFunctors (ModuleCat.{0} R)).functor 0).obj Z) := by
      apply HomologicalComplex.hom_ext
      intro i
      by_cases hi : i = 0
      · subst hi
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp [CochainComplex.singleFunctors, HomologicalComplex.single]
      · apply Limits.IsZero.eq_of_src
        exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Z i hi
    rw [h2, ← hη] at h1
    rw [← cancel_mono e.hom]
    exact h1.trans hnat.symm
  have h_shift : ∀ (D : DerivedCategory (ModuleCat.{0} R)) (m : ℤ),
      (η.app D)⟦m⟧' = η.app (D⟦m⟧) := by
    intro D m
    have hEq : (whiskerRight η (shiftFunctor (DerivedCategory (ModuleCat.{0} R)) m)) =
        (whiskerLeft (shiftFunctor (DerivedCategory (ModuleCat.{0} R)) m) η) := by
      apply Localization.natTrans_ext Q W
      intro K
      dsimp
      rw [hη]
      have hcomm := (Q.commShiftIso m).hom.naturality (r • 𝟙 K)
      have hnat2 := η.naturality ((Q.commShiftIso m).hom.app K)
      dsimp at hcomm hnat2
      have hKshift : (r • 𝟙 K)⟦m⟧' = r • 𝟙 (K⟦m⟧) := by
        apply HomologicalComplex.hom_ext
        intro i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl
      rw [hKshift, ← hη (K⟦m⟧)] at hcomm
      rw [← cancel_epi ((Q.commShiftIso m).hom.app K)]
      exact hcomm.symm.trans hnat2.symm
    exact congr_arg (fun t => t.app D) hEq
  rw [h_single X, h_single Y, h_shift]
  exact η.naturality α.hom

private lemma subsingleton_ext_of_retract {X A B : ModuleCat.{0} R} {n : ℕ}
    (i : A ⟶ B) (p : B ⟶ A) (hip : i ≫ p = 𝟙 A)
    [Subsingleton (Abelian.Ext.{0} X B n)] :
    Subsingleton (Abelian.Ext.{0} X A n) := by
  refine ⟨fun α β => ?_⟩
  have h0 : ∀ γ : Abelian.Ext.{0} X A n, γ = 0 := by
    intro γ
    have h1 : γ.comp (Abelian.Ext.mk₀ i) (add_zero n) = 0 := Subsingleton.elim _ _
    have h2 : (γ.comp (Abelian.Ext.mk₀ i) (add_zero n)).comp (Abelian.Ext.mk₀ p) (add_zero n) = γ := by
      rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hip,
        Abelian.Ext.comp_mk₀_id]
    rw [h1, Abelian.Ext.zero_comp] at h2
    exact h2.symm
  rw [h0 α, h0 β]

private lemma le_moduleDepth_iff {N M : ModuleCat.{0} R} {k : ℕ} :
    (k : ℕ∞) ≤ moduleDepth N M ↔ ∀ i : ℕ, i < k → Subsingleton (Abelian.Ext.{0} N M i) := by
  constructor
  · intro hk i hi
    unfold moduleDepth at hk
    refine Classical.byContradiction fun hnot => ?_
    have hle : ∀ n ∈ {n : ℕ∞ | ∀ j : ℕ, (j : ℕ∞) < n → Subsingleton (Abelian.Ext.{0} N M j)},
        n ≤ (i : ℕ∞) := by
      intro n hn
      refine Classical.byContradiction fun hgt => ?_
      exact hnot (hn i (lt_of_not_ge hgt))
    have hsup : sSup {n : ℕ∞ | ∀ j : ℕ, (j : ℕ∞) < n → Subsingleton (Abelian.Ext.{0} N M j)} ≤ i :=
      sSup_le hle
    have hki : (k : ℕ∞) ≤ (i : ℕ∞) := hk.trans hsup
    exact Nat.not_lt.mpr (Nat.cast_le.mp hki) hi
  · intro h
    refine le_sSup ?_
    intro i hi
    exact h i (Nat.cast_lt.mp hi)

private noncomputable abbrev mulShortComplex {M : Type} [AddCommGroup M] [Module R M] (x : R) :
    ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (x • (LinearMap.id : M →ₗ[R] M)))
    (ModuleCat.ofHom (Submodule.mkQ (Ideal.span {x} • (⊤ : Submodule R M))))
    (by
      apply ModuleCat.hom_ext
      ext m
      change Submodule.Quotient.mk (x • m) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) trivial)

private lemma mem_span_singleton_smul_top {M : Type} [AddCommGroup M] [Module R M]
    (x : R) (m : M) :
    m ∈ Ideal.span {x} • (⊤ : Submodule R M) ↔ ∃ y : M, x • y = m := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr n _
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      exact ⟨c • n, by rw [smul_smul]⟩
    · rintro a b ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
      exact ⟨y₁ + y₂, by rw [smul_add]⟩
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) trivial

private lemma mulShortComplex_shortExact {M : Type} [AddCommGroup M] [Module R M]
    {x : R} (hx : IsSMulRegular M x) :
    (mulShortComplex (M := M) x).ShortExact := by
  haveI : Mono (mulShortComplex (M := M) x).f := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    exact hx hab
  haveI : Epi (mulShortComplex (M := M) x).g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective _
  refine { exact := ?_ }
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  ext m
  dsimp [mulShortComplex]
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ModuleCat.hom_ofHom,
    LinearMap.smul_apply, LinearMap.id_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact (mem_span_singleton_smul_top x m).symm

private lemma depth_quotient_ge_of_isSMulRegular [IsLocalRing R]
    {M : Type} [AddCommGroup M] [Module R M] {x : R} (hx : IsSMulRegular M x) {k : ℕ}
    (hk : ((k + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M)) :
    (k : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M)))) := by
  rw [IsLocalRing.depth, Ideal.depth, le_moduleDepth_iff] at hk ⊢
  intro i hi
  have hS := mulShortComplex_shortExact hx
  haveI : Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) (ModuleCat.of R M) i) :=
    hk i (Nat.lt_succ_of_lt hi)
  haveI : Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) (ModuleCat.of R M) (i + 1)) :=
    hk (i + 1) (Nat.succ_lt_succ hi)
  refine ⟨fun α β => ?_⟩
  have h0 : ∀ γ : Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
      (ModuleCat.of R (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M)))) i, γ = 0 := by
    intro γ
    have hδ : γ.comp hS.extClass rfl = 0 := Subsingleton.elim _ _
    obtain ⟨γ₂, hγ₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS γ rfl hδ
    have hγ₂0 : γ₂ = 0 := Subsingleton.elim _ _
    rw [← hγ₂, hγ₂0, Abelian.Ext.zero_comp]
  rw [h0 α, h0 β]

private lemma subsingleton_ext_of_isSMulRegular_step [IsLocalRing R]
    {M : Type} [AddCommGroup M] [Module R M] {x : R}
    (hxm : x ∈ IsLocalRing.maximalIdeal R) (hx : IsSMulRegular M x) {k : ℕ}
    (hk : ∀ i : ℕ, i < k →
      Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
        (ModuleCat.of R (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M)))) i)) :
    ∀ i : ℕ, i < k + 1 →
      Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
        (ModuleCat.of R M) i) := by
  intro i hi
  cases i with
  | zero =>
    refine ⟨fun α β => ?_⟩
    apply Abelian.Ext.homEquiv₀.injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxr : x • Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r = 0 := by
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (x * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact (IsLocalRing.maximalIdeal R).mul_mem_right r hxm
    have h0 : x • (Abelian.Ext.homEquiv₀ α) (Ideal.Quotient.mk _ r) = 0 := by
      rw [← map_smul, hxr, map_zero]
    have h1 : x • (Abelian.Ext.homEquiv₀ β) (Ideal.Quotient.mk _ r) = 0 := by
      rw [← map_smul, hxr, map_zero]
    exact hx (h0.trans h1.symm)
  | succ n =>
    have hS := mulShortComplex_shortExact hx
    haveI : Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
        (ModuleCat.of R (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M)))) n) :=
      hk n (Nat.lt_of_succ_lt_succ hi)
    refine ⟨fun α β => ?_⟩
    have h0 : ∀ γ : Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
        (ModuleCat.of R M) (n + 1), γ = 0 := by
      intro γ
      have hmul : γ.comp (Abelian.Ext.mk₀ (x • 𝟙 (ModuleCat.of R M))) (add_zero (n + 1)) = 0 := by
        rw [ext_comp_smul_eq_smul_comp x γ]
        have hx0 : x • 𝟙 (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) = 0 := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro y
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (x * r) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact (IsLocalRing.maximalIdeal R).mul_mem_right r hxm
        rw [hx0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
      have hS_f : (mulShortComplex (M := M) x).f = x • 𝟙 (ModuleCat.of R M) := by
        apply ModuleCat.hom_ext; ext m; rfl
      have hmul' : γ.comp (Abelian.Ext.mk₀ (mulShortComplex (M := M) x).f) (add_zero (n + 1)) = 0 := by
        rwa [hS_f]
      obtain ⟨γ₃, hγ₃⟩ := Abelian.Ext.covariant_sequence_exact₁
        (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) hS γ hmul' rfl
      have hγ₃0 : γ₃ = 0 := Subsingleton.elim _ _
      rw [← hγ₃, hγ₃0, Abelian.Ext.zero_comp]
    rw [h0 α, h0 β]

private def IsWeakRegSeq {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    List R → Prop
  | [] => True
  | x :: xs => IsSMulRegular M x ∧ IsWeakRegSeq (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M))) xs

private lemma isWeakRegSeq_congr {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (e : M₁ ≃ₗ[R] M₂) :
    ∀ {xs : List R}, IsWeakRegSeq M₁ xs ↔ IsWeakRegSeq M₂ xs
  | [] => Iff.rfl
  | x :: xs => by
    let eQ : (M₁ ⧸ (Ideal.span {x} • (⊤ : Submodule R M₁))) ≃ₗ[R]
        (M₂ ⧸ (Ideal.span {x} • (⊤ : Submodule R M₂))) :=
      Submodule.Quotient.equiv _ _ e (by
        ext m
        simp only [Submodule.mem_map, mem_span_singleton_smul_top]
        constructor
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨e y, (map_smul e x y).symm⟩
        · rintro ⟨y, rfl⟩
          exact ⟨x • e.symm y, ⟨e.symm y, rfl⟩, by rw [map_smul, e.apply_symm_apply]⟩)
    constructor
    · rintro ⟨hx, hxs⟩
      have hx2 : IsSMulRegular M₂ x := by
        intro a b hab
        dsimp at hab
        have h1 : x • e.symm a = x • e.symm b := by
          rw [← map_smul, ← map_smul, hab]
        exact e.symm.injective (hx h1)
      exact ⟨hx2, (isWeakRegSeq_congr eQ).mp hxs⟩
    · rintro ⟨hx, hxs⟩
      have hx1 : IsSMulRegular M₁ x := by
        intro a b hab
        dsimp at hab
        have h1 : x • e a = x • e b := by
          rw [← map_smul, ← map_smul, hab]
        exact e.injective (hx h1)
      exact ⟨hx1, (isWeakRegSeq_congr eQ).mpr hxs⟩

private lemma algebra_smul_quot_mk {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal B) (a : A) (b : B) :
    a • Ideal.Quotient.mk I b = Ideal.Quotient.mk I (algebraMap A B a * b) := by
  rw [← Algebra.smul_def]
  rfl

private lemma ofList_cons {R : Type} [CommRing R] (a : R) (l : List R) :
    Ideal.ofList (a :: l) = Ideal.span {a} ⊔ Ideal.ofList l := by
  rw [Ideal.ofList, Ideal.ofList, ← Ideal.span_union]
  congr 1
  ext r
  simp [List.mem_cons]

/-- Quotient isomorphism: `(B ⧸ I) ⧸ (span {x} • ⊤) ≃ₗ[A] B ⧸ (I ⊔ span {algebraMap A B x})`. -/
private noncomputable def quotAlgebraModIso {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal B) (x : A) :
    ((B ⧸ I) ⧸ (Ideal.span {x} • (⊤ : Submodule A (B ⧸ I)))) ≃ₗ[A]
      (B ⧸ (I ⊔ Ideal.span {algebraMap A B x})) := by
  let f : (B ⧸ I) →ₗ[A] (B ⧸ (I ⊔ Ideal.span {algebraMap A B x})) :=
    { toFun := Ideal.Quotient.factor le_sup_left
      map_add' := map_add _
      map_smul' := fun a y => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        dsimp
        rw [algebra_smul_quot_mk, algebra_smul_quot_mk]
        rfl }
  have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective le_sup_left
  have hf_ker : LinearMap.ker f = Ideal.span {x} • (⊤ : Submodule A (B ⧸ I)) := by
    ext y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [LinearMap.mem_ker, mem_span_singleton_smul_top]
    change Ideal.Quotient.mk (I ⊔ Ideal.span {algebraMap A B x}) b = 0 ↔
      ∃ y' : B ⧸ I, x • y' = Ideal.Quotient.mk I b
    rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
    constructor
    · rintro ⟨i, hi, z, hz, rfl⟩
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      refine ⟨Ideal.Quotient.mk I c, ?_⟩
      rw [algebra_smul_quot_mk, Ideal.Quotient.eq]
      have : algebraMap A B x * c - (i + algebraMap A B x * c) = -i := by ring
      rw [this]
      exact I.neg_mem hi
    · rintro ⟨y', hy'⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y'
      rw [algebra_smul_quot_mk, Ideal.Quotient.eq] at hy'
      refine ⟨b - algebraMap A B x * c, I.neg_mem_iff.mp (by simpa using hy'),
        algebraMap A B x * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩, by ring⟩
  exact (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective f hf_surj)

/-- Elementary characterization of `IsWeakRegSeq` on `B ⧸ I` for an `A`-algebra `B`. -/
private lemma isWeakRegSeq_algebra_quot_iff {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (xs : List A) :
    ∀ (I : Ideal B),
      IsWeakRegSeq (R := A) (B ⧸ I) xs ↔
        ∀ (k : ℕ) (hk : k < xs.length) (b : B),
          algebraMap A B (xs[k]'hk) * b ∈ I ⊔ Ideal.ofList ((xs.take k).map (algebraMap A B)) →
            b ∈ I ⊔ Ideal.ofList ((xs.take k).map (algebraMap A B)) := by
  induction xs with
  | nil =>
    intro I
    simp [IsWeakRegSeq]
  | cons x xs ih =>
    intro I
    have hstep : IsSMulRegular (R := A) (B ⧸ I) x ↔
        ∀ b : B, algebraMap A B x * b ∈ I → b ∈ I := by
      constructor
      · intro hreg b hb
        have h0 : x • Ideal.Quotient.mk I b = x • (0 : B ⧸ I) := by
          rw [smul_zero, algebra_smul_quot_mk]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hb
        exact (Ideal.Quotient.eq_zero_iff_mem).mp (hreg h0)
      · intro h a₁ a₂ ha
        obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective a₁
        obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective a₂
        dsimp at ha
        rw [algebra_smul_quot_mk, algebra_smul_quot_mk, Ideal.Quotient.eq, ← mul_sub] at ha
        rw [Ideal.Quotient.eq]
        exact h (b₁ - b₂) ha
    have htail : IsWeakRegSeq (R := A) ((B ⧸ I) ⧸ (Ideal.span {x} • (⊤ : Submodule A (B ⧸ I)))) xs ↔
        IsWeakRegSeq (R := A) (B ⧸ (I ⊔ Ideal.span {algebraMap A B x})) xs :=
      isWeakRegSeq_congr (quotAlgebraModIso I x)
    rw [IsWeakRegSeq, hstep, htail, ih]
    constructor
    · rintro ⟨h0, htl⟩ k hk b hb
      cases k with
      | zero =>
        simpa [Ideal.ofList] using h0 b (by simpa [Ideal.ofList] using hb)
      | succ k =>
        have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
        have hJ : I ⊔ Ideal.ofList (((x :: xs).take (k + 1)).map (algebraMap A B)) =
            (I ⊔ Ideal.span {algebraMap A B x}) ⊔ Ideal.ofList ((xs.take k).map (algebraMap A B)) := by
          rw [List.take_succ_cons, List.map_cons, ofList_cons, sup_assoc]
        rw [hJ] at hb ⊢
        exact htl k hk' b hb
    · intro hall
      refine ⟨fun b hb => ?_, fun k hk b hb => ?_⟩
      · simpa [Ideal.ofList] using hall 0 (Nat.zero_lt_succ _) b (by simpa [Ideal.ofList] using hb)
      · have hJ : I ⊔ Ideal.ofList (((x :: xs).take (k + 1)).map (algebraMap A B)) =
            (I ⊔ Ideal.span {algebraMap A B x}) ⊔ Ideal.ofList ((xs.take k).map (algebraMap A B)) := by
          rw [List.take_succ_cons, List.map_cons, ofList_cons, sup_assoc]
        have := hall (k + 1) (Nat.succ_lt_succ hk) b (by rwa [hJ])
        rwa [hJ] at this

private lemma depth_ge_of_isWeakRegSeq [IsLocalRing R]
    {M : Type} [AddCommGroup M] [Module R M] {xs : List R}
    (hxm : ∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal R)
    (hreg : IsWeakRegSeq M xs) :
    (xs.length : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) := by
  induction xs generalizing M with
  | nil => simp
  | cons x xs ih =>
    rcases hreg with ⟨hx, hxs⟩
    have hih := ih (fun y hy => hxm y (List.mem_cons_of_mem x hy)) hxs
    rw [IsLocalRing.depth, Ideal.depth, le_moduleDepth_iff] at hih ⊢
    exact subsingleton_ext_of_isSMulRegular_step (hxm x List.mem_cons_self) hx hih

end ExtDepth

/-! ### Module 2: Krull's Principal Ideal Theorem & Krull's Height Theorem -/

section KrullHeight

private lemma isLocalization_atPrime_eq_maximalIdeal {R : Type} [CommRing R] (p : Ideal R)
    [p.IsPrime] (P : Ideal (Localization.AtPrime p)) [P.IsPrime]
    (h : P.comap (algebraMap R (Localization.AtPrime p)) = p) :
    P = IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  have h1 : IsLocalization.orderIsoOfPrime p.primeCompl (Localization.AtPrime p) ⟨P, ‹_›⟩ =
      IsLocalization.orderIsoOfPrime p.primeCompl (Localization.AtPrime p)
        ⟨IsLocalRing.maximalIdeal (Localization.AtPrime p),
          (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩ := by
    apply Subtype.ext
    change P.comap (algebraMap R _) = (IsLocalRing.maximalIdeal _).comap (algebraMap R _)
    rw [h, IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime p) p]
  exact congr_arg Subtype.val
    ((IsLocalization.orderIsoOfPrime p.primeCompl (Localization.AtPrime p)).injective h1)

private lemma isMaximal_of_comap_isMaximal {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) {P : Ideal S}
    (hmax : (P.comap f).IsMaximal) : P.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    apply hmax.ne_top
    rw [Ideal.eq_top_iff_one]
    change f 1 ∈ P
    rwa [map_one]
  · intro J x hPJ hxP hxJ
    have hlt : P.comap f < J.comap f := by
      refine lt_of_le_of_ne (Ideal.comap_mono hPJ) ?_
      intro heq
      obtain ⟨r, rfl⟩ := hf x
      have hr : r ∈ J.comap f := hxJ
      rw [← heq] at hr
      exact hxP hr
    have htop : J.comap f = ⊤ := hmax.out.2 (J.comap f) hlt
    have h1 : (1 : R) ∈ J.comap f := htop.symm ▸ trivial
    simpa [Ideal.mem_comap] using h1

/-- Krull's Principal Ideal Theorem in a Noetherian local domain. -/
private lemma kpit_local_domain {R : Type} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsDomain R] {x : R}
    (hxm : x ∈ IsLocalRing.maximalIdeal R)
    (huniq : ∀ P : Ideal R, P.IsPrime → x ∈ P → P = IsLocalRing.maximalIdeal R) :
    (IsLocalRing.maximalIdeal R).primeHeight ≤ 1 := by
  have hbot : ∀ q : Ideal R, q.IsPrime → q < IsLocalRing.maximalIdeal R → q = ⊥ := by
    intro q hq hqlt
    haveI : q.IsPrime := hq
    have hxnq : x ∉ q := fun hxq => hqlt.ne (huniq q hq hxq)
    have hkrull0 : Ring.KrullDimLE 0 (R ⧸ Ideal.span {x}) := by
      refine Ring.KrullDimLE.mk₀ (fun P hP => ?_)
      have hP' : (P.comap (Ideal.Quotient.mk (Ideal.span {x}))).IsPrime := hP.comap _
      have hxP : x ∈ P.comap (Ideal.Quotient.mk (Ideal.span {x})) := by
        rw [Ideal.mem_comap]
        have h0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton x))
        rw [h0]
        exact P.zero_mem
      have heq : P.comap (Ideal.Quotient.mk (Ideal.span {x})) = IsLocalRing.maximalIdeal R :=
        huniq _ hP' hxP
      exact isMaximal_of_comap_isMaximal _ Ideal.Quotient.mk_surjective
        (heq ▸ IsLocalRing.maximalIdeal.isMaximal R)
    haveI : IsArtinianRing (R ⧸ Ideal.span {x}) :=
      IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    let L := Localization.AtPrime q
    let φ : R →+* L := algebraMap R L
    let symPow : ℕ → Ideal R := fun n => (Ideal.map φ (q ^ n)).comap φ
    have hsym_anti : Antitone symPow := fun m n hmn =>
      Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right hmn))
    let π := Ideal.Quotient.mk (Ideal.span {x})
    let f : ℕ →o (Ideal (R ⧸ Ideal.span {x}))ᵒᵈ :=
      ⟨fun n => OrderDual.toDual (Ideal.map π (symPow n)),
       fun m n hmn => Ideal.map_mono (hsym_anti hmn)⟩
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
    have hstab : Ideal.map π (symPow n) = Ideal.map π (symPow (n + 1)) :=
      OrderDual.ofDual_inj.mp (congr_arg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n)))
    have hle : symPow n ≤ symPow (n + 1) ⊔ Ideal.span {x} • symPow n := by
      intro a ha
      have hπa : π a ∈ Ideal.map π (symPow (n + 1)) := by
        rw [← hstab]; exact Ideal.mem_map_of_mem π ha
      rw [Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at hπa
      obtain ⟨b, hb, hba⟩ := hπa
      have hsub : a - b ∈ Ideal.span {x} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hba, sub_self]
      rw [Ideal.mem_span_singleton] at hsub
      obtain ⟨r, hr⟩ := hsub
      have hxr : x * r ∈ symPow n := by
        rw [← hr]; exact (symPow n).sub_mem ha (hsym_anti (Nat.le_succ n) hb)
      have hr_mem : r ∈ symPow n := by
        change φ r ∈ Ideal.map φ (q ^ n)
        obtain ⟨u, hu⟩ := IsLocalization.map_units L (⟨x, hxnq⟩ : q.primeCompl)
        have h1 : φ x * φ r ∈ Ideal.map φ (q ^ n) := by rw [← map_mul]; exact hxr
        have h2 : (↑u⁻¹ : L) * (φ x * φ r) ∈ Ideal.map φ (q ^ n) :=
          (Ideal.map φ (q ^ n)).mul_mem_left _ h1
        rwa [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2
      have haeq : a = b + x * r := by rw [← hr]; ring
      rw [haeq]
      exact Submodule.add_mem_sup hb
        (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) hr_mem)
    have hle_eq : symPow n ≤ symPow (n + 1) := by
      have hxjac : Ideal.span {x} ≤ Ideal.jacobson ⊥ := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]
        exact hxm
      exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (symPow n))
        hxjac hle
    have hL : Ideal.map φ (q ^ n) ≤ Ideal.map φ (q ^ (n + 1)) := by
      have h1 : Ideal.map φ (symPow n) = Ideal.map φ (q ^ n) :=
        IsLocalization.map_comap q.primeCompl L (Ideal.map φ (q ^ n))
      have h2 : Ideal.map φ (symPow (n + 1)) = Ideal.map φ (q ^ (n + 1)) :=
        IsLocalization.map_comap q.primeCompl L (Ideal.map φ (q ^ (n + 1)))
      rw [← h1, ← h2]
      exact Ideal.map_mono hle_eq
    have hL' : Ideal.map φ (q ^ n) ≤ IsLocalRing.maximalIdeal L • Ideal.map φ (q ^ n) := by
      refine hL.trans ?_
      rw [pow_succ', Ideal.map_mul, smul_eq_mul]
      refine Ideal.mul_mono_left ?_
      rw [Ideal.map_le_iff_le_comap, IsLocalization.AtPrime.comap_maximalIdeal L q]
    have hLbot : Ideal.map φ (q ^ n) = ⊥ := by
      haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing q.primeCompl L ‹_›
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal L)
        (Ideal.map φ (q ^ n)) (IsNoetherian.noetherian _) hL'
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hφinj : Function.Injective φ :=
      IsLocalization.injective (M := q.primeCompl) L
        (le_nonZeroDivisors_of_noZeroDivisors (fun h => h q.zero_mem))
    have hqnbot : q ^ n = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      have : φ a = 0 := by
        have hmem : φ a ∈ Ideal.map φ (q ^ n) := Ideal.mem_map_of_mem φ ha
        rwa [hLbot, Ideal.mem_bot] at hmem
      exact Ideal.mem_bot.mpr (hφinj (this.trans (map_zero φ).symm))
    exact eq_bot_iff.mpr (fun a ha => by
      have : a ^ n = 0 := Ideal.mem_bot.mp (hqnbot ▸ Ideal.pow_mem_pow ha n)
      exact Ideal.mem_bot.mpr (pow_eq_zero this))
  rw [Ideal.primeHeight, Order.height_le_iff]
  intro p hp
  refine Classical.byContradiction fun hnot => ?_
  have hgt : 1 < p.length := by
    have : (1 : ℕ∞) < p.length := lt_of_not_ge hnot
    exact_mod_cast this
  have h0 : p 0 < p ⟨1, by omega⟩ :=
    p.strictMono (show (0 : Fin (p.length + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
  have h1 : p ⟨1, by omega⟩ < p ⟨p.length, by omega⟩ :=
    p.strictMono (show (⟨1, by omega⟩ : Fin (p.length + 1)) < ⟨p.length, by omega⟩ by
      simp [Fin.lt_def]; omega)
  have hlast_le : (p ⟨p.length, by omega⟩).asIdeal ≤ IsLocalRing.maximalIdeal R := hp
  have h1' : (p ⟨1, by omega⟩).asIdeal < IsLocalRing.maximalIdeal R :=
    lt_of_lt_of_le h1 hlast_le
  have hq1 : (p ⟨1, by omega⟩).asIdeal = ⊥ := hbot _ (p ⟨1, by omega⟩).isPrime h1'
  have h0' : (p 0).asIdeal < (p ⟨1, by omega⟩).asIdeal := h0
  rw [hq1] at h0'
  exact not_lt_bot h0'

/-- General Krull's Principal Ideal Theorem in any Noetherian ring. -/
private lemma kpit {R : Type} [CommRing R] [IsNoetherianRing R]
    {x : R} {p : Ideal R} (hp : p ∈ (Ideal.span {x}).minimalPrimes) :
    @Ideal.primeHeight R _ p hp.1.1 ≤ 1 := by
  haveI : p.IsPrime := hp.1.1
  rw [Ideal.primeHeight, Order.height_le_iff]
  intro c hc
  refine Classical.byContradiction fun hnot => ?_
  have hlen : 2 ≤ c.length := by
    have : (1 : ℕ∞) < c.length := lt_of_not_ge hnot
    have : 1 < c.length := by exact_mod_cast this
    omega
  let q₀ : Ideal R := (c 0).asIdeal
  haveI : q₀.IsPrime := (c 0).isPrime
  have hclast_le : (c ⟨c.length, by omega⟩).asIdeal ≤ p := hc
  have hq₀p : q₀ ≤ p :=
    le_trans (show (c 0).asIdeal ≤ (c ⟨c.length, by omega⟩).asIdeal from
      c.monotone (Fin.zero_le ⟨c.length, by omega⟩)) hclast_le
  let S := R ⧸ q₀
  haveI : IsDomain S := Ideal.Quotient.isDomain q₀
  haveI : IsNoetherianRing S := inferInstance
  let pS : Ideal S := p.map (Ideal.Quotient.mk q₀)
  have hpS_prime : pS.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rwa [Ideal.mk_ker])
  haveI : pS.IsPrime := hpS_prime
  let L := Localization.AtPrime pS
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing pS.primeCompl L ‹_›
  haveI : IsDomain L := IsLocalization.isDomain_localization
    (le_nonZeroDivisors_of_noZeroDivisors (fun h => h pS.zero_mem))
  let ψ : R →+* L := (algebraMap S L).comp (Ideal.Quotient.mk q₀)
  have hxm : ψ x ∈ IsLocalRing.maximalIdeal L := by
    change Ideal.Quotient.mk q₀ x ∈ (IsLocalRing.maximalIdeal L).comap (algebraMap S L)
    rw [IsLocalization.AtPrime.comap_maximalIdeal L pS]
    exact Ideal.mem_map_of_mem _ (hp.1.2 (Ideal.subset_span (Set.mem_singleton x)))
  have huniq : ∀ P : Ideal L, P.IsPrime → ψ x ∈ P → P = IsLocalRing.maximalIdeal L := by
    intro P hP hxP
    haveI : P.IsPrime := hP
    have hP_le : P ≤ IsLocalRing.maximalIdeal L := IsLocalRing.le_maximalIdeal hP.ne_top
    have hcomap_prime : (P.comap ψ).IsPrime := hP.comap ψ
    have hcomap_le : P.comap ψ ≤ p := by
      intro r hr
      have h1 : algebraMap S L (Ideal.Quotient.mk q₀ r) ∈ IsLocalRing.maximalIdeal L := hP_le hr
      have h2 : Ideal.Quotient.mk q₀ r ∈ pS := by
        rw [← IsLocalization.AtPrime.comap_maximalIdeal L pS]
        exact h1
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h2
      obtain ⟨r', hr', heq⟩ := h2
      have hsub : r - r' ∈ q₀ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, heq, sub_self]
      have : r = r' + (r - r') := by ring
      rw [this]
      exact p.add_mem hr' (hq₀p hsub)
    have hx_comap : Ideal.span {x} ≤ P.comap ψ := by
      rw [Ideal.span_singleton_le_iff_mem]; exact hxP
    have hcomap_eq : P.comap ψ = p := le_antisymm hcomap_le (hp.2 ⟨hcomap_prime, hx_comap⟩ hcomap_le)
    have hS_eq : P.comap (algebraMap S L) = pS := by
      apply le_antisymm
      · intro s hs
        rw [← IsLocalization.AtPrime.comap_maximalIdeal L pS]
        exact hP_le hs
      · rw [Ideal.map_le_iff_le_comap]
        exact hcomap_eq.symm.le
    exact isLocalization_atPrime_eq_maximalIdeal pS P hS_eq
  have hht1 : (IsLocalRing.maximalIdeal L).primeHeight ≤ 1 := kpit_local_domain hxm huniq
  let mapP : (i : Fin (c.length + 1)) → Ideal L := fun i =>
    ((c i).asIdeal.map (Ideal.Quotient.mk q₀)).map (algebraMap S L)
  have hstrict : ∀ {i j : Fin (c.length + 1)}, i < j → mapP i < mapP j := by
    intro i j hij
    have hc0i : q₀ ≤ (c i).asIdeal := c.monotone (Fin.zero_le i)
    have hc0j : q₀ ≤ (c j).asIdeal := c.monotone (Fin.zero_le j)
    have hcip : (c i).asIdeal ≤ p :=
      le_trans (show (c i).asIdeal ≤ (c ⟨c.length, by omega⟩).asIdeal from
        c.monotone (Fin.le_last i)) hclast_le
    have hcjp : (c j).asIdeal ≤ p :=
      le_trans (show (c j).asIdeal ≤ (c ⟨c.length, by omega⟩).asIdeal from
        c.monotone (Fin.le_last j)) hclast_le
    have hSi_prime : ((c i).asIdeal.map (Ideal.Quotient.mk q₀)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have hSj_prime : ((c j).asIdeal.map (Ideal.Quotient.mk q₀)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have hdisj_i : Disjoint (pS.primeCompl : Set S) ((c i).asIdeal.map (Ideal.Quotient.mk q₀)) := by
      rw [Set.disjoint_left]; intro s hs1 hs2; exact hs1 (Ideal.map_mono hcip hs2)
    have hdisj_j : Disjoint (pS.primeCompl : Set S) ((c j).asIdeal.map (Ideal.Quotient.mk q₀)) := by
      rw [Set.disjoint_left]; intro s hs1 hs2; exact hs1 (Ideal.map_mono hcjp hs2)
    have hlt_S : (c i).asIdeal.map (Ideal.Quotient.mk q₀) < (c j).asIdeal.map (Ideal.Quotient.mk q₀) := by
      refine lt_of_le_of_ne (Ideal.map_mono (c.strictMono hij).le) ?_
      intro heq
      have hcij : (c i).asIdeal = (c j).asIdeal := by
        have hi := Ideal.comap_map_of_surjective (Ideal.Quotient.mk q₀) Ideal.Quotient.mk_surjective (c i).asIdeal
        have hj := Ideal.comap_map_of_surjective (Ideal.Quotient.mk q₀) Ideal.Quotient.mk_surjective (c j).asIdeal
        have hker : Ideal.comap (Ideal.Quotient.mk q₀) ⊥ = q₀ := Ideal.mk_ker
        rw [hker, sup_eq_left.mpr hc0i] at hi
        rw [hker, sup_eq_left.mpr hc0j] at hj
        rw [← hi, ← hj, heq]
      exact (c.strictMono hij).ne (PrimeSpectrum.ext hcij)
    refine lt_of_le_of_ne (Ideal.map_mono hlt_S.le) ?_
    intro heq
    have hi := IsLocalization.comap_map_of_isPrime_disjoint pS.primeCompl L _ hSi_prime hdisj_i
    have hj := IsLocalization.comap_map_of_isPrime_disjoint pS.primeCompl L _ hSj_prime hdisj_j
    dsimp [mapP] at heq
    exact hlt_S.ne (by rw [← hi, ← hj, heq])
  have hprime_map : ∀ i : Fin (c.length + 1), (mapP i).IsPrime := by
    intro i
    have hc0i : q₀ ≤ (c i).asIdeal := c.monotone (Fin.zero_le i)
    have hcip : (c i).asIdeal ≤ p :=
      le_trans (show (c i).asIdeal ≤ (c ⟨c.length, by omega⟩).asIdeal from
        c.monotone (Fin.le_last i)) hclast_le
    have hSi_prime : ((c i).asIdeal.map (Ideal.Quotient.mk q₀)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have hdisj_i : Disjoint (pS.primeCompl : Set S) ((c i).asIdeal.map (Ideal.Quotient.mk q₀)) := by
      rw [Set.disjoint_left]; intro s hs1 hs2; exact hs1 (Ideal.map_mono hcip hs2)
    exact IsLocalization.isPrime_of_isPrime_disjoint pS.primeCompl L _ hSi_prime hdisj_i
  have hlast_le_m : mapP ⟨c.length, by omega⟩ ≤ IsLocalRing.maximalIdeal L :=
    IsLocalRing.le_maximalIdeal (hprime_map ⟨c.length, by omega⟩).ne_top
  let chain2 : LTSeries (PrimeSpectrum L) :=
    { length := 2
      toFun := fun k => match k with
        | ⟨0, _⟩ => ⟨mapP 0, hprime_map 0⟩
        | ⟨1, _⟩ => ⟨mapP ⟨1, by omega⟩, hprime_map ⟨1, by omega⟩⟩
        | ⟨2, _⟩ => ⟨mapP ⟨c.length, by omega⟩, hprime_map ⟨c.length, by omega⟩⟩
      step := fun k => by
        fin_cases k
        · exact hstrict (show (0 : Fin (c.length + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
        · exact hstrict (show (⟨1, by omega⟩ : Fin (c.length + 1)) < ⟨c.length, by omega⟩ by
            simp [Fin.lt_def]; omega) }
  have hchain2_le : (chain2.length : ℕ∞) ≤ (IsLocalRing.maximalIdeal L).primeHeight := by
    rw [Ideal.primeHeight]
    exact Order.length_le_height hlast_le_m
  have h21 : (2 : ℕ∞) ≤ 1 := hchain2_le.trans hht1
  norm_num at h21

/-- Krull's Height Theorem in any Noetherian ring. -/
private lemma kht_finset (n : ℕ) :
    ∀ {R' : Type} [CommRing R'] [IsNoetherianRing R']
      (s : Finset R') (_ : s.card ≤ n) (p : Ideal R') (hp : p ∈ (Ideal.span (s : Set R')).minimalPrimes),
      @Ideal.primeHeight R' _ p hp.1.1 ≤ n := by
  induction n with
  | zero =>
    intro R' _ _ s hs p hp
    haveI : p.IsPrime := hp.1.1
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    subst hs0
    have hpmin : p ∈ minimalPrimes R' := by
      simpa [Ideal.span_empty, minimalPrimes] using hp
    rw [Ideal.primeHeight_eq_zero_iff.mpr hpmin]
    exact le_rfl
  | succ n ih =>
    intro R' _ _ s hs p hp
    classical
    haveI : p.IsPrime := hp.1.1
    let L := Localization.AtPrime p
    haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L ‹_›
    let φ : R' →+* L := algebraMap R' L
    have hht_eq : p.primeHeight = (IsLocalRing.maximalIdeal L).primeHeight := by
      have h1 : ringKrullDim L = p.height := IsLocalization.AtPrime.ringKrullDim_eq_height p L
      rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim, Ideal.height_eq_primeHeight] at h1
      exact (WithBot.coe_eq_coe.mp h1).symm
    rw [hht_eq, Ideal.primeHeight, Order.height_le_iff]
    intro c hc
    by_cases hlen0 : c.length = 0
    · simp [hlen0]
    have hprev_lt : (c ⟨c.length - 1, by omega⟩).asIdeal < IsLocalRing.maximalIdeal L := by
      have hlt := c.strictMono (show (⟨c.length - 1, by omega⟩ : Fin (c.length + 1)) < ⟨c.length, by omega⟩ by
        simp [Fin.lt_def]; omega)
      have hlast_le : (c ⟨c.length, by omega⟩).asIdeal ≤ IsLocalRing.maximalIdeal L := hc
      exact lt_of_lt_of_le hlt hlast_le
    let S_pr : Set (Ideal L) :=
      { q : Ideal L | q.IsPrime ∧ (c ⟨c.length - 1, by omega⟩).asIdeal ≤ q ∧ q < IsLocalRing.maximalIdeal L }
    have hS_ne : S_pr.Nonempty :=
      ⟨(c ⟨c.length - 1, by omega⟩).asIdeal, (c ⟨c.length - 1, by omega⟩).isPrime, le_rfl, hprev_lt⟩
    obtain ⟨(q : Ideal L), ⟨hq_prime, hprev_le_q, hq_lt⟩, hq_max⟩ :=
      set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing L› S_pr hS_ne
    haveI : q.IsPrime := hq_prime
    have huniq_s : ∀ P : Ideal L, P.IsPrime → Ideal.span ((s.image φ : Finset L) : Set L) ≤ P →
        P = IsLocalRing.maximalIdeal L := by
      intro P hP hsP
      haveI : P.IsPrime := hP
      have hP_le : P ≤ IsLocalRing.maximalIdeal L := IsLocalRing.le_maximalIdeal hP.ne_top
      have hcomap_le : P.comap φ ≤ p := by
        intro r hr
        have hmem : r ∈ (IsLocalRing.maximalIdeal L).comap φ := hP_le hr
        rwa [IsLocalization.AtPrime.comap_maximalIdeal L p] at hmem
      have hs_comap : Ideal.span (s : Set R') ≤ P.comap φ := by
        rw [Ideal.span_le]
        intro a ha
        exact hsP (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ ha)))
      have heq : P.comap φ = p := le_antisymm hcomap_le (hp.2 ⟨hP.comap φ, hs_comap⟩ hcomap_le)
      exact isLocalization_atPrime_eq_maximalIdeal p P heq
    have hex_x : ∃ x ∈ s.image φ, x ∉ q := by
      refine Classical.byContradiction fun hall => ?_
      push_neg at hall
      have hs_le_q : Ideal.span ((s.image φ : Finset L) : Set L) ≤ q := by
        rw [Ideal.span_le]
        intro a ha
        exact hall a (Finset.mem_coe.mp ha)
      exact hq_lt.ne (huniq_s q hq_prime hs_le_q)
    obtain ⟨x, hx_mem, hx_nq⟩ := hex_x
    have hrad_qx : ∀ P : Ideal L, P.IsPrime → q ⊔ Ideal.span {x} ≤ P → P = IsLocalRing.maximalIdeal L := by
      intro P hP hle
      have hP_le : P ≤ IsLocalRing.maximalIdeal L := IsLocalRing.le_maximalIdeal hP.ne_top
      refine Classical.byContradiction fun hne => ?_
      have hP_lt : P < IsLocalRing.maximalIdeal L := lt_of_le_of_ne hP_le hne
      have hq_le_P : q ≤ P := le_sup_left.trans hle
      have hq_lt_P : q < P := lt_of_le_of_ne hq_le_P (fun heq =>
        hx_nq (heq ▸ (le_sup_right.trans hle) (Ideal.subset_span (Set.mem_singleton x))))
      exact hq_max P ⟨hP, hprev_le_q.trans hq_le_P, hP_lt⟩ hq_lt_P
    have hmem_rad : ∀ y ∈ (s.image φ).erase x, ∃ k : ℕ, y ^ k ∈ q ⊔ Ideal.span {x} := by
      intro y hy
      have hy_m : y ∈ IsLocalRing.maximalIdeal L := by
        have hys : y ∈ s.image φ := Finset.mem_of_mem_erase hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hys
        change a ∈ (IsLocalRing.maximalIdeal L).comap φ
        rw [IsLocalization.AtPrime.comap_maximalIdeal L p]
        exact hp.1.2 (Ideal.subset_span ha)
      have hy_rad : y ∈ (q ⊔ Ideal.span {x}).radical := by
        rw [Ideal.radical_eq_sInf]
        simp only [Ideal.mem_sInf, Set.mem_setOf_eq]
        rintro P ⟨hle, hP⟩
        rw [hrad_qx P hP hle]
        exact hy_m
      exact hy_rad
    choose k hk using hmem_rad
    have hex_a : ∀ y : (s.image φ).erase x, ∃ a ∈ q, ∃ b : L, (y : L) ^ k y.1 y.2 = a + b * x := by
      intro y
      have hmem := hk y.1 y.2
      rw [Submodule.mem_sup] at hmem
      obtain ⟨a, ha, z, hz, hyz⟩ := hmem
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a, ha, b, by rw [← hyz, mul_comm]⟩
    choose a ha_q b hb using hex_a
    let t : Finset L := Finset.univ.image (fun y : (s.image φ).erase x => a y)
    have ht_card : t.card ≤ n := by
      have h1 : t.card ≤ Fintype.card ((s.image φ).erase x) := Finset.card_image_le
      rw [Fintype.card_coe, Finset.card_erase_of_mem hx_mem] at h1
      have h2 : (s.image φ).card ≤ s.card := Finset.card_image_le
      omega
    have ht_le_q : Ideal.span (t : Set L) ≤ q := by
      rw [Ideal.span_le]
      intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨y, _, rfl⟩ := hz
      exact ha_q y
    have hq_min : q ∈ (Ideal.span (t : Set L)).minimalPrimes := by
      let J := Ideal.span (t : Set L)
      let π := Ideal.Quotient.mk J
      have hm_min_quot : (IsLocalRing.maximalIdeal L).map π ∈ (Ideal.span {π x}).minimalPrimes := by
        have hm_prime : ((IsLocalRing.maximalIdeal L).map π).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact ht_le_q.trans hq_lt.le)
        refine ⟨⟨hm_prime, ?_⟩, ?_⟩
        · rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_map_of_mem π (by
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx_mem
            change r ∈ (IsLocalRing.maximalIdeal L).comap φ
            rw [IsLocalization.AtPrime.comap_maximalIdeal L p]
            exact hp.1.2 (Ideal.subset_span hr))
        · rintro P ⟨hP_prime, hxP⟩ _
          have hP_comap_prime : (P.comap π).IsPrime := hP_prime.comap π
          have hs_le : Ideal.span ((s.image φ : Finset L) : Set L) ≤ P.comap π := by
            rw [Ideal.span_le]
            intro y hy
            by_cases hyx : y = x
            · subst hyx
              exact hxP (Ideal.subset_span (Set.mem_singleton _))
            · have hy_er : y ∈ (s.image φ).erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_coe.mp hy⟩
              have ha_mem : a ⟨y, hy_er⟩ ∈ J := Ideal.subset_span (Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨⟨y, hy_er⟩, Finset.mem_univ _, rfl⟩))
              have hpow : y ^ k y hy_er ∈ P.comap π := by
                rw [hb ⟨y, hy_er⟩, Ideal.mem_comap, map_add, map_mul]
                have ha0 : π (a ⟨y, hy_er⟩) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr ha_mem
                rw [ha0, zero_add]
                exact P.mul_mem_left _ (hxP (Ideal.subset_span (Set.mem_singleton _)))
              exact hP_comap_prime.mem_of_pow_mem _ hpow
          have hcomap_eq : P.comap π = IsLocalRing.maximalIdeal L := huniq_s _ hP_comap_prime hs_le
          rw [← hcomap_eq]
          exact Ideal.map_comap_le
      have hht1 := kpit hm_min_quot
      refine ⟨⟨hq_prime, ht_le_q⟩, ?_⟩
      rintro q' ⟨hq'_prime, ht_le_q'⟩ hq'_le_q
      refine Classical.byContradiction fun hne => ?_
      have hlt1 : q' < q := lt_of_le_of_ne hq'_le_q (fun h => hne h.symm.le)
      have hq'_map_p : (q'.map π).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
      have hq_map_p : (q.map π).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
      have hm_map_p : ((IsLocalRing.maximalIdeal L).map π).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact ht_le_q.trans hq_lt.le)
      have hkerJ : Ideal.comap π ⊥ = J := Ideal.mk_ker
      have hlt1_map : q'.map π < q.map π := by
        refine lt_of_le_of_ne (Ideal.map_mono hlt1.le) ?_
        intro heq
        have h1 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective q'
        have h2 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective q
        rw [hkerJ, sup_eq_left.mpr ht_le_q'] at h1
        rw [hkerJ, sup_eq_left.mpr ht_le_q] at h2
        exact hlt1.ne (by rw [← h1, ← h2, heq])
      have hlt2_map : q.map π < (IsLocalRing.maximalIdeal L).map π := by
        refine lt_of_le_of_ne (Ideal.map_mono hq_lt.le) ?_
        intro heq
        have h1 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective q
        have h2 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective (IsLocalRing.maximalIdeal L)
        rw [hkerJ, sup_eq_left.mpr ht_le_q] at h1
        rw [hkerJ, sup_eq_left.mpr (ht_le_q.trans hq_lt.le)] at h2
        exact hq_lt.ne (by rw [← h1, ← h2, heq])
      let ch2 : LTSeries (PrimeSpectrum (L ⧸ J)) :=
        { length := 2
          toFun := fun i => match i with
            | ⟨0, _⟩ => ⟨q'.map π, hq'_map_p⟩
            | ⟨1, _⟩ => ⟨q.map π, hq_map_p⟩
            | ⟨2, _⟩ => ⟨(IsLocalRing.maximalIdeal L).map π, hm_map_p⟩
          step := fun i => by fin_cases i; exact hlt1_map; exact hlt2_map }
      have h2le : (2 : ℕ∞) ≤ ((IsLocalRing.maximalIdeal L).map π).primeHeight := by
        rw [Ideal.primeHeight]
        exact Order.length_le_height (p := ch2) le_rfl
      have h21 : (2 : ℕ∞) ≤ 1 := h2le.trans hht1
      norm_num at h21
    have hq_ht : q.primeHeight ≤ n := ih t ht_card q hq_min
    have hprev_ht : ((c.length - 1 : ℕ) : ℕ∞) ≤ (c ⟨c.length - 1, by omega⟩).asIdeal.primeHeight := by
      let c' : LTSeries (PrimeSpectrum L) :=
        { length := c.length - 1
          toFun := fun i => c ⟨i.1, by omega⟩
          step := fun i => c.strictMono (show (⟨i.1, by omega⟩ : Fin (c.length + 1)) < ⟨i.1 + 1, by omega⟩ by
            simp [Fin.lt_def]) }
      rw [Ideal.primeHeight]
      exact Order.length_le_height (p := c') le_rfl
    have hle_n : ((c.length - 1 : ℕ) : ℕ∞) ≤ n :=
      hprev_ht.trans ((Ideal.primeHeight_mono hprev_le_q).trans hq_ht)
    have hle_nat : c.length - 1 ≤ n := by exact_mod_cast hle_n
    have hle_succ : c.length ≤ n + 1 := by omega
    exact_mod_cast hle_succ

private lemma finiteRingKrullDim_of_isNoetherianLocal (R : Type) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] : FiniteRingKrullDim R := by
  rw [finiteRingKrullDim_iff_ne_bot_and_top]
  refine ⟨?_, ?_⟩
  · exact (ringKrullDim_nonneg_of_nontrivial.trans_lt' (WithBot.bot_lt_coe 0)).ne'
  · obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
    have hs' : Ideal.span (s : Set R) = IsLocalRing.maximalIdeal R := hs
    haveI : (IsLocalRing.maximalIdeal R).IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
    have hm_min : IsLocalRing.maximalIdeal R ∈ (Ideal.span (s : Set R)).minimalPrimes := by
      rw [hs']
      exact (Ideal.minimalPrimes_eq_subsingleton_self (I := IsLocalRing.maximalIdeal R)).symm ▸
        Set.mem_singleton _
    have hle : (IsLocalRing.maximalIdeal R).primeHeight ≤ s.card :=
      kht_finset s.card s le_rfl (IsLocalRing.maximalIdeal R) hm_min
    rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim]
    intro htop
    have htop' : (IsLocalRing.maximalIdeal R).primeHeight = ⊤ := WithBot.coe_eq_coe.mp htop
    rw [htop'] at hle
    exact (ENat.coe_lt_top s.card).not_le hle

private lemma exists_nat_ringKrullDim_of_isNoetherianLocal (R : Type) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    ∃ d : ℕ, ringKrullDim R = (d : ℕ∞) := by
  haveI := finiteRingKrullDim_of_isNoetherianLocal R
  have hne_bot : ringKrullDim R ≠ ⊥ :=
    (ringKrullDim_nonneg_of_nontrivial.trans_lt' (WithBot.bot_lt_coe 0)).ne'
  have hne_top : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  cases h : ringKrullDim R with
  | bot => exact absurd h hne_bot
  | coe x =>
    cases x with
    | top => exact absurd h hne_top
    | coe d => exact ⟨d, rfl⟩

end KrullHeight

/-! ### Module 3: Associated Primes, Depth ≤ dim(R/p), and SOP Regularity -/

section AssocDepth

private lemma associatedPrimes_finite_of_fg {R M : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (associatedPrimes R M).Finite := by
  classical
  let S : Set (Submodule R M) := { N | (associatedPrimes R N).Finite }
  have hS_ne : S.Nonempty := ⟨⊥, by
    show (associatedPrimes R (⊥ : Submodule R M)).Finite
    haveI : Subsingleton (⊥ : Submodule R M) := inferInstance
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.finite_empty⟩
  obtain ⟨N, hN, hNmax⟩ := set_has_maximal_iff_noetherian.mpr (isNoetherian_of_isNoetherianRing_of_finite R M) S hS_ne
  have hNtop : N = ⊤ := by
    refine Classical.byContradiction fun hne => ?_
    haveI : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_of_lt_top N (lt_top_iff_ne_top.mpr hne)
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R (M ⧸ N)
    rw [AssociatePrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap] at hp
    obtain ⟨hp_prime, f, hf_inj⟩ := hp
    let K : Submodule R (M ⧸ N) := LinearMap.range f
    let N' : Submodule R M := K.comap N.mkQ
    have hNN' : N ≤ N' := by
      intro x hx
      show N.mkQ x ∈ K
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx]
      exact K.zero_mem
    have hlt : N < N' := by
      refine lt_of_le_of_ne hNN' ?_
      intro heq
      have h1 : f (Ideal.Quotient.mk p 1) ≠ 0 := by
        intro h0
        have := hf_inj (h0.trans (map_zero f).symm)
        rw [Ideal.Quotient.eq_zero_iff_mem] at this
        exact hp_prime.ne_top ((Ideal.eq_top_iff_one p).mpr this)
      obtain ⟨m, hm⟩ := Submodule.mkQ_surjective N (f (Ideal.Quotient.mk p 1))
      have hmN' : m ∈ N' := by
        show N.mkQ m ∈ K
        rw [hm]
        exact LinearMap.mem_range_self f _
      rw [← heq] at hmN'
      have : N.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hmN'
      exact h1 (hm.symm.trans this)
    let i : N →ₗ[R] N' := Submodule.inclusion hNN'
    have hi_inj : Function.Injective i := Submodule.inclusion_injective hNN'
    let e : (R ⧸ p) ≃ₗ[R] K := LinearEquiv.ofInjective f hf_inj
    let proj : N' →ₗ[R] K :=
      { toFun := fun x => ⟨N.mkQ x.1, x.2⟩
        map_add' := fun x y => Subtype.ext (map_add N.mkQ x.1 y.1)
        map_smul' := fun r x => Subtype.ext (LinearMap.map_smul N.mkQ r x.1) }
    let g : N' →ₗ[R] (R ⧸ p) := e.symm.toLinearMap.comp proj
    have hexact : Function.Exact i g := by
      intro x
      constructor
      · intro hx
        have h0 : (⟨N.mkQ x.1, x.2⟩ : K) = 0 := e.symm.injective (hx.trans (map_zero e.symm).symm)
        have h1 : N.mkQ x.1 = 0 := congr_arg Subtype.val h0
        have hxN : x.1 ∈ N := (Submodule.Quotient.mk_eq_zero N).mp h1
        exact ⟨⟨x.1, hxN⟩, Subtype.ext rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩
        show e.symm ⟨N.mkQ y, _⟩ = 0
        have h0 : (⟨N.mkQ y, hNN' hy⟩ : K) = 0 :=
          Subtype.ext ((Submodule.Quotient.mk_eq_zero N).mpr hy)
        rw [h0, map_zero]
    have hsub : associatedPrimes R N' ⊆ associatedPrimes R N ∪ associatedPrimes R (R ⧸ p) :=
      associatedPrimes.subset_union_of_exact hi_inj hexact
    have hRp : associatedPrimes R (R ⧸ p) = {p} := by
      have hprim : p.IsPrimary := hp_prime.isPrimary
      rw [associatedPrimes.eq_singleton_of_isPrimary hprim, hp_prime.radical]
    have hN'_fin : (associatedPrimes R N').Finite :=
      (hN.union (hRp ▸ Set.finite_singleton p)).subset hsub
    exact hNmax N' hN'_fin hlt
  have heq : associatedPrimes R (⊤ : Submodule R M) = associatedPrimes R M :=
    LinearEquiv.AssociatedPrimes.eq (Submodule.topEquiv (R := R) (M := M))
  rwa [← heq, ← hNtop]

/-- Key depth bound: for any Noetherian local ring `R`, f.g. `R`-module `M`, and `p ∈ Ass(M)`,
    `depth(M) ≤ dim(R / p)`. -/
private lemma depth_le_ringKrullDim_quotient_aux (r : ℕ) :
    ∀ {R M : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [AddCommGroup M] [Module R M] [Module.Finite R M]
      (p : Ideal R) (_ : p ∈ associatedPrimes R M)
      (_ : ringKrullDim (R ⧸ p) = (r : ℕ∞)),
      (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro R M _ _ _ _ _ _ p hp hdim
    classical
    have hp_prime : p.IsPrime := hp.isPrime
    haveI : p.IsPrime := hp_prime
    cases r with
    | zero =>
      have hp_max : p = IsLocalRing.maximalIdeal R := by
        refine Classical.byContradiction fun hne => ?_
        have hlt : p < IsLocalRing.maximalIdeal R :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp_prime.ne_top) hne
        let π := Ideal.Quotient.mk p
        haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
        have hbot_p : (⊥ : Ideal (R ⧸ p)).IsPrime := Ideal.bot_prime
        have hm_p : ((IsLocalRing.maximalIdeal R).map π).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact hlt.le)
        have hlt_map : (⊥ : Ideal (R ⧸ p)) < (IsLocalRing.maximalIdeal R).map π := by
          rw [bot_lt_iff_ne_bot]
          intro hbot
          have h1 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective (IsLocalRing.maximalIdeal R)
          rw [hbot] at h1
          have hker : (⊥ : Ideal (R ⧸ p)).comap π = p := Ideal.mk_ker
          rw [hker, sup_eq_left.mpr hlt.le] at h1
          exact hlt.ne h1
        let ch1 : LTSeries (PrimeSpectrum (R ⧸ p)) :=
          { length := 1
            toFun := fun i => match i with
              | ⟨0, _⟩ => ⟨⊥, hbot_p⟩
              | ⟨1, _⟩ => ⟨(IsLocalRing.maximalIdeal R).map π, hm_p⟩
            step := fun i => by fin_cases i; exact hlt_map }
        have h1le : (1 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
          rw [ringKrullDim, Order.krullDim_eq_iSup_length]
          exact WithBot.coe_le_coe.mpr
            (le_iSup (fun l : LTSeries (PrimeSpectrum (R ⧸ p)) => (l.length : ℕ∞)) ch1)
        rw [hdim] at h1le
        have h10 : (1 : ℕ∞) ≤ 0 := WithBot.coe_le_coe.mp h1le
        norm_num at h10
      have hnot1 : ¬ ((1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) := by
        intro h1
        rw [IsLocalRing.depth, Ideal.depth, le_moduleDepth_iff] at h1
        haveI := h1 0 Nat.zero_lt_one
        rw [hp_max, AssociatePrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap] at hp
        obtain ⟨_, f, hf_inj⟩ := hp
        have hzero : ModuleCat.ofHom f =
            (0 : ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R) ⟶ ModuleCat.of R M) :=
          Abelian.Ext.homEquiv₀.symm.injective (Subsingleton.elim _ _)
        have hf1 : f (Ideal.Quotient.mk _ 1) = 0 := by
          have := congr_arg (fun g => g (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1)) hzero
          simpa using this
        have h10 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1 = 0 :=
          hf_inj (hf1.trans (map_zero f).symm)
        rw [Ideal.Quotient.eq_zero_iff_mem] at h10
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h10)
      have hdepth0 : IsLocalRing.depth (ModuleCat.of R M) = 0 := by
        refine Classical.byContradiction fun hne => ?_
        exact hnot1 (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))
      rw [hdepth0, hdim]
      simp
    | succ r =>
      by_cases hd0 : IsLocalRing.depth (ModuleCat.of R M) = 0
      · rw [hd0, hdim]; exact WithBot.coe_le_coe.mpr (zero_le _)
      have hd1 : ((1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) :=
        Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hd0)
      have hm_not_ass : IsLocalRing.maximalIdeal R ∉ associatedPrimes R M := by
        intro hm
        rw [IsLocalRing.depth, Ideal.depth, le_moduleDepth_iff] at hd1
        haveI := hd1 0 Nat.zero_lt_one
        rw [AssociatePrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap] at hm
        obtain ⟨_, f, hf_inj⟩ := hm
        have hzero : ModuleCat.ofHom f =
            (0 : ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R) ⟶ ModuleCat.of R M) :=
          Abelian.Ext.homEquiv₀.symm.injective (Subsingleton.elim _ _)
        have hf1 : f (Ideal.Quotient.mk _ 1) = 0 := by
          have := congr_arg (fun g => g (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1)) hzero
          simpa using this
        have h10 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1 = 0 :=
          hf_inj (hf1.trans (map_zero f).symm)
        rw [Ideal.Quotient.eq_zero_iff_mem] at h10
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h10)
      have hfin := associatedPrimes_finite_of_fg (R := R) (M := M)
      have hnot_sub : ¬ (IsLocalRing.maximalIdeal R : Set R) ⊆ ⋃ q ∈ hfin.toFinset, (q : Set R) := by
        refine (Ideal.subset_union_prime ⊥ ⊥ ?_).not.mpr ?_
        · intro q hq _ _
          exact (hfin.mem_toFinset.mp hq).isPrime
        · push_neg
          intro q hq hmq
          have hqass : q ∈ associatedPrimes R M := hfin.mem_toFinset.mp hq
          have hqm : q = IsLocalRing.maximalIdeal R :=
            le_antisymm (IsLocalRing.le_maximalIdeal hqass.isPrime.ne_top) hmq
          exact hm_not_ass (hqm ▸ hqass)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨y, hym, hyn⟩ := hnot_sub
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, not_exists] at hyn
      have hy_reg : IsSMulRegular M y := by
        intro a b hab
        dsimp at hab
        refine Classical.byContradiction fun hne => ?_
        have hsub0 : y • (a - b) = 0 := by rw [smul_sub, hab, sub_self]
        have hmem : y ∈ ⋃ q ∈ associatedPrimes R M, (q : Set R) := by
          rw [biUnion_associatedPrimes_eq_zero_divisors]
          exact ⟨a - b, sub_ne_zero.mpr hne, hsub0⟩
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨q, hq, hyq⟩ := hmem
        exact hyn q hq hyq
      have hynp : y ∉ p := hyn p hp
      let N : Submodule R M :=
        { carrier := { m : M | ∀ a ∈ p, a • m = 0 }
          add_mem' := fun {m₁ m₂} h₁ h₂ a ha => by rw [smul_add, h₁ a ha, h₂ a ha, add_zero]
          zero_mem' := fun a _ => smul_zero a
          smul_mem' := fun c m hm a ha => by rw [smul_comm, hm a ha, smul_zero] }
      have hN_nontriv : Nontrivial N := by
        obtain ⟨_, x, hx⟩ := hp
        have hx0 : x ≠ 0 := by
          intro h0; subst h0
          apply hp_prime.ne_top
          rw [hx]; ext a; simp
        have hxN : x ∈ N := by
          intro a ha
          rw [hx, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at ha
          exact ha
        exact ⟨⟨x, hxN⟩, 0, fun h => hx0 (congr_arg Subtype.val h)⟩
      have hN_fg : N.FG := (isNoetherian_of_isNoetherianRing_of_finite R M).noetherian N
      have hN_ne_yN : N ≠ Ideal.span {y} • N := by
        intro heq
        have hNbot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {y}) N hN_fg
          heq.le (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]; exact hym)
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hN_nontriv
        rw [hNbot] at ha hb
        exact hab (Subtype.ext (ha.trans hb.symm))
      have hex_m0 : ∃ m₀ ∈ N, m₀ ∉ Ideal.span {y} • (⊤ : Submodule R M) := by
        refine Classical.byContradiction fun hall => ?_
        push_neg at hall
        apply hN_ne_yN
        apply le_antisymm _ Submodule.smul_le_right
        intro m hm
        obtain ⟨z, rfl⟩ := (mem_span_singleton_smul_top y m).mp (hall m hm)
        have hzN : z ∈ N := by
          intro a ha
          apply hy_reg
          dsimp
          rw [smul_zero, smul_comm]
          exact hm a ha
        exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton y)) hzN
      obtain ⟨m₀, hm₀N, hm₀_not_yM⟩ := hex_m0
      let M' := M ⧸ (Ideal.span {y} • (⊤ : Submodule R M))
      let m₀' : M' := Submodule.Quotient.mk m₀
      have hm₀'_ne : m₀' ≠ 0 := fun h0 => hm₀_not_yM ((Submodule.Quotient.mk_eq_zero _).mp h0)
      obtain ⟨p₁, hp₁, hle_p₁⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R m₀' hm₀'_ne
      have hp₁_prime : p₁.IsPrime := hp₁.isPrime
      haveI : p₁.IsPrime := hp₁_prime
      have hp_lt_p₁ : p < p₁ := by
        have hp_le : p ≤ p₁ := fun a ha => hle_p₁ (by
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          change Submodule.Quotient.mk (a • m₀) = 0
          rw [hm₀N a ha, Submodule.Quotient.mk_zero])
        have hy_mem : y ∈ p₁ := hle_p₁ (by
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          change Submodule.Quotient.mk (y • m₀) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton y)) trivial)
        exact lt_of_le_of_ne hp_le (fun h => hynp (h ▸ hy_mem))
      have hdim_p₁_lt : ringKrullDim (R ⧸ p₁) + 1 ≤ ringKrullDim (R ⧸ p) := by
        let π := Ideal.Quotient.mk p
        haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
        have hy_nzd : π y ∈ nonZeroDivisors (R ⧸ p) := by
          rw [mem_nonZeroDivisors_iff_ne_zero]
          intro h0
          exact hynp ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
        let f : R ⧸ p →+* R ⧸ p₁ := Ideal.Quotient.factor hp_lt_p₁.le
        have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hp_lt_p₁.le
        have hf_y : f (π y) = 0 := by
          change Ideal.Quotient.mk p₁ y = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact hle_p₁ (by
            rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
            change Submodule.Quotient.mk (y • m₀) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton y)) trivial)
        exact ringKrullDim_succ_le_of_surjective f hf_surj hy_nzd hf_y
      haveI : Nontrivial (R ⧸ p₁) := Ideal.Quotient.nontrivial hp₁_prime.ne_top
      haveI : IsLocalRing (R ⧸ p₁) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p₁) Ideal.Quotient.mk_surjective
      obtain ⟨r₁, hr₁⟩ := exists_nat_ringKrullDim_of_isNoetherianLocal (R ⧸ p₁)
      have hr₁_le : r₁ ≤ r := by
        rw [hr₁, hdim] at hdim_p₁_lt
        have : ((r₁ + 1 : ℕ) : WithBot ℕ∞) ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
          simpa using hdim_p₁_lt
        have : r₁ + 1 ≤ r + 1 := by exact_mod_cast this
        omega
      have hM'_bound : (IsLocalRing.depth (ModuleCat.of R M') : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p₁) :=
        ih r₁ (Nat.lt_succ_of_le hr₁_le) p₁ hp₁ hr₁
      rw [hdim]
      refine Classical.byContradiction fun hnot => ?_
      have hgt : (((r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) < IsLocalRing.depth (ModuleCat.of R M) :=
        lt_of_not_ge hnot
      have hgt' : ((r + 1 : ℕ) : ℕ∞) < IsLocalRing.depth (ModuleCat.of R M) :=
        WithBot.coe_lt_coe.mp hgt
      have hge2 : (((r + 1) + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) :=
        Order.add_one_le_of_lt hgt'
      have hM'_ge : ((r + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M') :=
        depth_quotient_ge_of_isSMulRegular hy_reg hge2
      have hcontra : (((r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((r₁ : ℕ∞) : WithBot ℕ∞) :=
        (WithBot.coe_le_coe.mpr hM'_ge).trans (hr₁ ▸ hM'_bound)
      have hcontra' : r + 1 ≤ r₁ := by exact_mod_cast hcontra
      omega

private lemma depth_le_ringKrullDim_quotient {R M : Type} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p : Ideal R) (hp : p ∈ associatedPrimes R M) :
    (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  haveI : p.IsPrime := hp.isPrime
  haveI : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial hp.isPrime.ne_top
  haveI : IsLocalRing (R ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  obtain ⟨r, hr⟩ := exists_nat_ringKrullDim_of_isNoetherianLocal (R ⧸ p)
  exact depth_le_ringKrullDim_quotient_aux r p hp hr

private lemma depth_le_ringKrullDim {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) ≤ ringKrullDim R := by
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R R
  exact (depth_le_ringKrullDim_quotient p hp).trans (ringKrullDim_quotient_le p)

/-- Every system of parameters of a Cohen-Macaulay module is a weakly regular sequence. -/
private lemma isWeakRegSeq_of_sop {B : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (xs : List B) :
    ∀ {M : Type} [AddCommGroup M] [Module B M] [Module.Finite B M] [Nontrivial M]
      (_ : ∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal B)
      (_ : (xs.length : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of B M))
      (_ : ∀ P : Ideal B, P.IsPrime → (⊤ : Submodule B M).annihilator ≤ P →
            (∀ x ∈ xs, x ∈ P) → P = IsLocalRing.maximalIdeal B),
      IsWeakRegSeq M xs := by
  induction xs with
  | nil =>
    intro M _ _ _ _ _ _ _
    trivial
  | cons x xs ih =>
    intro M _ _ _ _ hxm hdepth huniq
    classical
    have hxm0 : x ∈ IsLocalRing.maximalIdeal B := hxm x List.mem_cons_self
    have hx_reg : IsSMulRegular M x := by
      intro a b hab
      dsimp at hab
      refine Classical.byContradiction fun hne => ?_
      have hsub0 : x • (a - b) = 0 := by rw [smul_sub, hab, sub_self]
      have hmem : x ∈ ⋃ p ∈ associatedPrimes B M, (p : Set B) := by
        rw [biUnion_associatedPrimes_eq_zero_divisors]
        exact ⟨a - b, sub_ne_zero.mpr hne, hsub0⟩
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨p, hp, hxp⟩ := hmem
      haveI : p.IsPrime := hp.isPrime
      haveI : Nontrivial (B ⧸ p) := Ideal.Quotient.nontrivial hp.isPrime.ne_top
      haveI : IsLocalRing (B ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
      let π := Ideal.Quotient.mk p
      let t : Finset (B ⧸ p) := (xs.map π).toFinset
      have hm_min : IsLocalRing.maximalIdeal (B ⧸ p) ∈ (Ideal.span (t : Set (B ⧸ p))).minimalPrimes := by
        have hm_p : (IsLocalRing.maximalIdeal (B ⧸ p)).IsPrime :=
          (IsLocalRing.maximalIdeal.isMaximal (B ⧸ p)).isPrime
        refine ⟨⟨hm_p, ?_⟩, ?_⟩
        · rw [Ideal.span_le]
          intro z hz
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          change π y ∈ IsLocalRing.maximalIdeal (B ⧸ p)
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          obtain ⟨u, hu⟩ := hu
          obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ p)
          have h1 : π (b' * y) = 1 := by
            rw [map_mul, hb', ← hu, Units.inv_mul]
          have hsub : 1 - b' * y ∈ p := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
          have h1m : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
            have hby : b' * y ∈ IsLocalRing.maximalIdeal B :=
              (IsLocalRing.maximalIdeal B).mul_mem_left b' (hxm y (List.mem_cons_of_mem x hy))
            have hpm : p ≤ IsLocalRing.maximalIdeal B := IsLocalRing.le_maximalIdeal hp.isPrime.ne_top
            have := (IsLocalRing.maximalIdeal B).add_mem (hpm hsub) hby
            rw [sub_add_cancel] at this
            exact this
          exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h1m)
        · rintro Q ⟨hQ_prime, htQ⟩ _
          have hQp_prime : (Q.comap π).IsPrime := hQ_prime.comap π
          have hann_le : (⊤ : Submodule B M).annihilator ≤ Q.comap π := by
            have hp_le_Q : p ≤ Q.comap π := by
              intro a ha
              rw [Ideal.mem_comap]
              have : π a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr ha
              rw [this]; exact Q.zero_mem
            exact hp.annihilator_le.trans hp_le_Q
          have hxs_Q : ∀ z ∈ x :: xs, z ∈ Q.comap π := by
            intro z hz
            rcases List.mem_cons.mp hz with hzx | hz'
            · rw [hzx, Ideal.mem_comap]
              have : π x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hxp
              rw [this]; exact Q.zero_mem
            · exact htQ (Ideal.subset_span (Finset.mem_coe.mpr (List.mem_toFinset.mpr
                (List.mem_map_of_mem (f := π) hz'))))
          have hcomap_eq : Q.comap π = IsLocalRing.maximalIdeal B := huniq _ hQp_prime hann_le hxs_Q
          have hQ_max : Q.IsMaximal :=
            isMaximal_of_comap_isMaximal π Ideal.Quotient.mk_surjective
              (hcomap_eq ▸ IsLocalRing.maximalIdeal.isMaximal B)
          rw [IsLocalRing.eq_maximalIdeal hQ_max]
      have hdim_le : (IsLocalRing.maximalIdeal (B ⧸ p)).primeHeight ≤ xs.length := by
        have h1 := kht_finset t.card t le_rfl (IsLocalRing.maximalIdeal (B ⧸ p)) hm_min
        have h2 : t.card ≤ xs.length := by
          calc t.card = (xs.map π).toFinset.card := rfl
            _ ≤ (xs.map π).length := List.toFinset_card_le _
            _ = xs.length := List.length_map _
        exact h1.trans (Nat.cast_le.mpr h2)
      have hdepth_le : (IsLocalRing.depth (ModuleCat.of B M) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ p) :=
        depth_le_ringKrullDim_quotient p hp
      rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim] at hdepth_le
      have hcontra : (((xs.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((xs.length : ℕ∞) : WithBot ℕ∞) :=
        (WithBot.coe_le_coe.mpr hdepth).trans (hdepth_le.trans (WithBot.coe_le_coe.mpr hdim_le))
      have hcontra' : xs.length + 1 ≤ xs.length := by exact_mod_cast hcontra
      omega
    refine ⟨hx_reg, ?_⟩
    let M' := M ⧸ (Ideal.span {x} • (⊤ : Submodule B M))
    haveI : Nontrivial M' := by
      refine Submodule.Quotient.nontrivial_of_lt_top _ (lt_top_iff_ne_top.mpr ?_)
      intro htop
      have hbot : (⊤ : Submodule B M) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) ⊤
          (Module.Finite.fg_top) htop.symm.le
          (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]; exact hxm0)
      obtain ⟨m₁, m₂, hmne⟩ := exists_pair_ne M
      have h1 : m₁ ∈ (⊥ : Submodule B M) := hbot ▸ trivial
      have h2 : m₂ ∈ (⊥ : Submodule B M) := hbot ▸ trivial
      exact hmne (h1.trans h2.symm)
    have hdepth' : (xs.length : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of B M') :=
      depth_quotient_ge_of_isSMulRegular hx_reg (by simpa using hdepth)
    refine ih (M := M') (fun y hy => hxm y (List.mem_cons_of_mem x hy)) hdepth' ?_
    intro P hP hann hxsP
    refine huniq P hP ?_ ?_
    · refine le_trans ?_ hann
      intro a ha
      rw [Submodule.mem_annihilator] at ha ⊢
      intro y _
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change Submodule.Quotient.mk (a • m) = 0
      rw [ha m trivial, Submodule.Quotient.mk_zero]
    · intro z hz
      rcases List.mem_cons.mp hz with hzx | hz'
      · rw [hzx]
        apply hann
        rw [Submodule.mem_annihilator]
        intro y _
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change Submodule.Quotient.mk (x • m) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) trivial
      · exact hxsP z hz'

end AssocDepth

/-! ### Module 4: Invariant Ring, Reynolds Operator, Integrality, Height Preservation -/

section InvariantRing

variable {R k : Type} [CommRing R] [Field k] [CharZero k] [Algebra k R]
variable (G : Subgroup (R ≃ₐ[k] R)) [Finite G]

/-- Reynolds operator `ρ : R →ₗ[R^G] R^G` retracting `R^G ↪ R`. -/
private noncomputable def reynolds :
    R →ₗ[FixedPoints.subalgebra k R G] (FixedPoints.subalgebra k R G) := by
  letI : Fintype G := Fintype.ofFinite G
  let c : k := ((Fintype.card G : k))⁻¹
  refine
    { toFun := fun x =>
        ⟨c • ∑ g : G, g • x, by
          intro h
          change h • (c • ∑ g : G, g • x) = c • ∑ g : G, g • x
          rw [smul_comm, Finset.smul_sum]
          congr 1
          refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
          simp [mul_smul]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun s x => by
        apply Subtype.ext
        change c • ∑ g : G, g • (s.1 * x) = s.1 * (c • ∑ g : G, g • x)
        have h1 : ∀ g : G, g • (s.1 * x) = s.1 * (g • x) := fun g => by
          rw [smul_mul', s.2 g]
        simp_rw [h1, ← Finset.mul_sum]
        exact (Algebra.mul_smul_comm c s.1 _).symm }

private lemma reynolds_algebraMap (s : FixedPoints.subalgebra k R G) :
    reynolds G (algebraMap (FixedPoints.subalgebra k R G) R s) = s := by
  letI : Fintype G := Fintype.ofFinite G
  apply Subtype.ext
  change (((Fintype.card G : k))⁻¹ • ∑ g : G, g • s.1) = s.1
  have h1 : ∀ g : G, g • s.1 = s.1 := fun g => s.2 g
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcast : ((Fintype.card G : ℕ) : R) = algebraMap k R (Fintype.card G : k) := by simp
  rw [hcast, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hcard, one_smul]

private lemma comap_map_fixedPoints (I : Ideal (FixedPoints.subalgebra k R G)) :
    (I.map (algebraMap (FixedPoints.subalgebra k R G) R)).comap
      (algebraMap (FixedPoints.subalgebra k R G) R) = I := by
  let S := FixedPoints.subalgebra k R G
  let ι : S →+* R := algebraMap S R
  apply le_antisymm _ Ideal.le_comap_map
  intro s hs
  rw [Ideal.mem_comap] at hs
  have hall : ∀ x ∈ I.map ι, ∀ r : R, reynolds G (r * x) ∈ I := by
    intro x hx
    refine Submodule.span_induction (s := ι '' (I : Set S)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩ r
      have hmul : r * ι a = a • r := by
        change r * a.1 = a.1 * r; ring
      rw [hmul, map_smul]
      exact I.mul_mem_right _ ha
    · intro r; rw [mul_zero, map_zero]; exact I.zero_mem
    · intro x y _ _ hx hy r
      rw [mul_add, map_add]
      exact I.add_mem (hx r) (hy r)
    · intro c x _ hx r
      change reynolds G (r * (c * x)) ∈ I
      rw [← mul_assoc]
      exact hx (r * c)
  have h1 := hall (ι s) hs 1
  rw [one_mul, reynolds_algebraMap] at h1
  exact h1

private lemma isNoetherianRing_fixedPoints [IsNoetherianRing R] :
    IsNoetherianRing (FixedPoints.subalgebra k R G) := by
  let S := FixedPoints.subalgebra k R G
  let ι : S →+* R := algebraMap S R
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  let g : ℕ →o Ideal R := ⟨fun n => Ideal.map ι (f n), fun m n hmn => Ideal.map_mono (f.monotone hmn)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (isNoetherianRing_iff.mp ‹IsNoetherianRing R›) g
  refine ⟨n, fun m hm => ?_⟩
  have h := congr_arg (Ideal.comap ι) (hn m hm)
  dsimp [g] at h
  rwa [comap_map_fixedPoints, comap_map_fixedPoints] at h

omit [CharZero k] in
private lemma isIntegral_fixedPoints :
    Algebra.IsIntegral (FixedPoints.subalgebra k R G) R := by
  let S := FixedPoints.subalgebra k R G
  letI : Fintype G := Fintype.ofFinite G
  constructor
  intro x
  let P : Polynomial R := ∏ g : G, (Polynomial.X - Polynomial.C (g • x))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun g _ => Polynomial.monic_X_sub_C _)
  have hP_inv : ∀ h : G, P.map (h.1 : R →+* R) = P := by
    intro h
    dsimp [P]
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hP_coeff : ∀ n : ℕ, P.coeff n ∈ S := by
    intro n h
    have := congr_arg (fun Q => Q.coeff n) (hP_inv h)
    simpa [Polynomial.coeff_map] using this
  let Q : Polynomial S :=
    { toFinsupp :=
        { support := P.support
          toFun := fun n => ⟨P.coeff n, hP_coeff n⟩
          mem_support_toFun := fun n => by
            simp [Polynomial.mem_support_iff, Subtype.ext_iff] } }
  have hQ_map : Q.map (algebraMap S R) = P := by
    ext n
    simp [Polynomial.coeff_map, Q]
    rfl
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    apply Subtype.ext
    have hdeg : Q.natDegree = P.natDegree := by
      have : (Q.map (algebraMap S R)).natDegree = Q.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Subtype.val_injective Q
      rw [← this, hQ_map]
    rw [hdeg]
    exact hP_monic.leadingCoeff
  have hQ_root : Polynomial.aeval x Q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ_map]
    dsimp [P]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp)
  exact ⟨Q, hQ_monic, hQ_root⟩

omit [CharZero k] in
/-- `G` acts transitively on prime ideals of `R` lying over a given prime of `R^G`. -/
private lemma exists_smul_eq_of_comap_eq {q₁ q₂ : Ideal R} [hq₁ : q₁.IsPrime] [hq₂ : q₂.IsPrime]
    (hcomap : q₁.comap (algebraMap (FixedPoints.subalgebra k R G) R) =
      q₂.comap (algebraMap (FixedPoints.subalgebra k R G) R)) :
    ∃ g : G, q₁ = q₂.map (g.1 : R →+* R) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let S := FixedPoints.subalgebra k R G
  haveI : Algebra.IsIntegral S R := isIntegral_fixedPoints G
  have hsub : (q₁ : Set R) ⊆ ⋃ g : G, ((q₂.map (g.1 : R →+* R) : Ideal R) : Set R) := by
    intro x hx
    let y : R := ∏ g : G, g • x
    have hyS : y ∈ S := by
      intro h
      change (h.1 : R →+* R) (∏ g : G, g • x) = ∏ g : G, g • x
      rw [map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
      change h • (g • x) = (h * g) • x
      rw [mul_smul]
    have hyq₁ : y ∈ q₁ := by
      dsimp [y]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : G))]
      simp only [one_smul]
      exact q₁.mul_mem_right _ hx
    have hyq₂ : y ∈ q₂ := by
      have : (⟨y, hyS⟩ : S) ∈ q₁.comap (algebraMap S R) := hyq₁
      rw [hcomap] at this
      exact this
    have hex : ∃ g ∈ (Finset.univ : Finset G), g • x ∈ q₂ :=
      Ideal.IsPrime.prod_mem_iff.mp hyq₂
    obtain ⟨g, _, hgx⟩ := hex
    refine Set.mem_iUnion.mpr ⟨g⁻¹, ?_⟩
    have hmem : (g⁻¹.1 : R →+* R) (g • x) ∈ q₂.map (g⁻¹.1 : R →+* R) :=
      Ideal.mem_map_of_mem _ hgx
    have heq : (g⁻¹.1 : R →+* R) (g • x) = x := by
      change g⁻¹ • (g • x) = x
      rw [inv_smul_smul]
    rwa [heq] at hmem
  have hsub_fin : (q₁ : Set R) ⊆ ⋃ g ∈ (Finset.univ : Finset G), ((q₂.map (g.1 : R →+* R) : Ideal R) : Set R) := by
    simpa using hsub
  obtain ⟨g, _, hle⟩ := (Ideal.subset_union_prime (1 : G) (1 : G) (fun g _ _ _ => by
    exact Ideal.map_isPrime_of_equiv (g.1 : R ≃+* R))).mp hsub_fin
  have hcomap_g : (q₂.map (g.1 : R →+* R)).comap (algebraMap S R) = q₂.comap (algebraMap S R) := by
    ext s
    simp only [Ideal.mem_comap]
    constructor
    · intro hs
      rw [Ideal.mem_map_iff_of_surjective (g.1 : R →+* R) g.1.surjective] at hs
      obtain ⟨r, hr, hgr⟩ := hs
      have hs_eq : (g.1 : R →+* R) (algebraMap S R s) = algebraMap S R s := s.2 g
      have hr_eq : r = algebraMap S R s := g.1.injective (hgr.trans hs_eq.symm)
      rwa [← hr_eq]
    · intro hs
      have hs_eq : (g.1 : R →+* R) (algebraMap S R s) = algebraMap S R s := s.2 g
      rw [← hs_eq]
      exact Ideal.mem_map_of_mem _ hs
  refine ⟨g, le_antisymm hle ?_⟩
  refine Classical.byContradiction fun hnot => ?_
  rw [SetLike.not_le_iff_exists] at hnot
  obtain ⟨r, hr1, hr2⟩ := hnot
  have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := S) hle ⟨hr1, hr2⟩ (Algebra.IsIntegral.isIntegral r)
  rw [hcomap_g, hcomap] at hlt
  exact lt_irrefl _ hlt

private lemma lift_prime_chain_integral {S R : Type} [CommRing S] [CommRing R] [Algebra S R]
    [Algebra.IsIntegral S R] (hinj : Function.Injective (algebraMap S R)) :
    ∀ (m : ℕ) (f : Fin (m + 1) → PrimeSpectrum S) (_ : StrictMono f),
      ∃ g : Fin (m + 1) → PrimeSpectrum R, StrictMono g ∧
        ∀ i, (g i).asIdeal.comap (algebraMap S R) = (f i).asIdeal := by
  intro m
  induction m with
  | zero =>
    intro f _
    haveI : (f 0).asIdeal.IsPrime := (f 0).isPrime
    obtain ⟨Q, _, hQ_prime, hQ_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (f 0).asIdeal ⊥
        (by rw [Ideal.comap_bot_of_injective (algebraMap S R) hinj]; exact bot_le)
    refine ⟨fun _ => ⟨Q, hQ_prime⟩, fun i j hij => absurd hij (by omega), fun i => ?_⟩
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    exact hQ_over
  | succ m ihm =>
    intro f hf
    let f_init : Fin (m + 1) → PrimeSpectrum S := fun i => f i.castSucc
    have hf_init : StrictMono f_init := fun i j hij => hf (Fin.castSucc_lt_castSucc_iff.mpr hij)
    obtain ⟨g_init, hg_init, hg_over⟩ := ihm f_init hf_init
    haveI : (f (Fin.last (m + 1))).asIdeal.IsPrime := (f (Fin.last (m + 1))).isPrime
    have hle_last : (g_init (Fin.last m)).asIdeal.comap (algebraMap S R) ≤
        (f (Fin.last (m + 1))).asIdeal := by
      rw [hg_over (Fin.last m)]
      exact (hf (Fin.castSucc_lt_last (Fin.last m))).le
    obtain ⟨Q, hQ_le, hQ_prime, hQ_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (f (Fin.last (m + 1))).asIdeal
        (g_init (Fin.last m)).asIdeal hle_last
    have hlt_last : (g_init (Fin.last m)) < ⟨Q, hQ_prime⟩ := by
      refine lt_of_le_of_ne hQ_le ?_
      intro heq
      have hcom : (f (Fin.last m).castSucc).asIdeal = (f (Fin.last (m + 1))).asIdeal := by
        rw [← hg_over (Fin.last m), congr_arg PrimeSpectrum.asIdeal heq, hQ_over]
      exact (hf (Fin.castSucc_lt_last (Fin.last m))).ne (PrimeSpectrum.ext hcom)
    let g : Fin (m + 2) → PrimeSpectrum R := Fin.snoc g_init ⟨Q, hQ_prime⟩
    refine ⟨g, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro _
          simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_le_of_lt (hg_init.monotone (Fin.le_last i')) hlt_last
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
        · intro hij
          simp only [g, Fin.snoc_castSucc]
          exact hg_init (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [g, Fin.snoc_last]
        exact hQ_over
      · simp only [g, Fin.snoc_castSucc]
        exact hg_over i'

omit [CharZero k] in
/-- Height preservation for `R^G ↪ R`: `q.primeHeight = (q.comap ι).primeHeight`. -/
private lemma primeHeight_eq_comap (q : Ideal R) [hq : q.IsPrime] :
    q.primeHeight = (q.comap (algebraMap (FixedPoints.subalgebra k R G) R)).primeHeight := by
  let S := FixedPoints.subalgebra k R G
  let ι : S →+* R := algebraMap S R
  haveI : Algebra.IsIntegral S R := isIntegral_fixedPoints G
  haveI : (q.comap ι).IsPrime := hq.comap ι
  apply le_antisymm
  · rw [Ideal.primeHeight, Order.height_le_iff]
    intro c hc
    let cS : LTSeries (PrimeSpectrum S) :=
      { length := c.length
        toFun := fun i => ⟨(c i).asIdeal.comap ι, (c i).isPrime.comap ι⟩
        step := fun i => by
          have hlt := c.step i
          have hle : (c i.castSucc).asIdeal ≤ (c i.succ).asIdeal := hlt.le
          have hne : (c i.castSucc).asIdeal ≠ (c i.succ).asIdeal :=
            fun h => hlt.ne (PrimeSpectrum.ext h)
          have hex : ∃ x ∈ (c i.succ).asIdeal, x ∉ (c i.castSucc).asIdeal := by
            refine Classical.byContradiction fun h => ?_
            push_neg at h
            exact hne (le_antisymm hle h)
          obtain ⟨x, hx1, hx2⟩ := hex
          haveI := (c i.castSucc).isPrime
          exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hx1, hx2⟩
            (Algebra.IsIntegral.isIntegral x) }
    rw [Ideal.primeHeight]
    exact Order.length_le_height (p := cS) (Ideal.comap_mono hc)
  · rw [Ideal.primeHeight, Order.height_le_iff]
    intro c hc
    obtain ⟨g, hg_mono, hg_over⟩ := lift_prime_chain_integral Subtype.val_injective
      c.length c.toFun c.strictMono
    haveI : (g (Fin.last c.length)).asIdeal.IsPrime := (g (Fin.last c.length)).isPrime
    have hlast_le : (g (Fin.last c.length)).asIdeal.comap ι ≤ q.comap ι := by
      rw [hg_over (Fin.last c.length)]
      exact hc
    obtain ⟨Q', hQ'_le, hQ'_prime, hQ'_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (q.comap ι) (g (Fin.last c.length)).asIdeal hlast_le
    haveI : Q'.IsPrime := hQ'_prime
    obtain ⟨σ, hσ⟩ := exists_smul_eq_of_comap_eq G (q₁ := q) (q₂ := Q') hQ'_over.symm
    let dg : LTSeries (PrimeSpectrum R) :=
      { length := c.length
        toFun := fun i =>
          haveI := (g i).isPrime
          ⟨(g i).asIdeal.map (σ.1 : R →+* R), Ideal.map_isPrime_of_equiv (σ.1 : R ≃+* R)⟩
        step := fun i => by
          have hlt := hg_mono (Fin.castSucc_lt_succ i)
          refine lt_of_le_of_ne (Ideal.map_mono hlt.le) ?_
          intro heq
          apply hlt.ne
          apply PrimeSpectrum.ext
          ext r
          have hmem : ∀ I : Ideal R, r ∈ I ↔ (σ.1 : R →+* R) r ∈ I.map (σ.1 : R →+* R) := fun I => by
            rw [Ideal.mem_map_iff_of_surjective (σ.1 : R →+* R) σ.1.surjective]
            exact ⟨fun hr => ⟨r, hr, rfl⟩, fun ⟨r', hr', he⟩ => σ.1.injective he ▸ hr'⟩
          rw [hmem, hmem]
          exact eq_iff_iff.mp (congr_arg (fun P : PrimeSpectrum R => (σ.1 : R →+* R) r ∈ P.asIdeal) heq) }
    have hdg_last : dg.last ≤ ⟨q, hq⟩ := by
      change (g (Fin.last c.length)).asIdeal.map (σ.1 : R →+* R) ≤ q
      rw [hσ]
      exact Ideal.map_mono hQ'_le
    rw [Ideal.primeHeight]
    exact Order.length_le_height (p := dg) hdg_last

end InvariantRing

/-! ### Module 5: Local CM descent via Retract & Integral Extension -/

section LocalDescent

/-- Lift an `S`-linear retraction `ρ : R →ₗ[S] S` to `B = Localization (p.primeCompl.map ι) →ₗ[A] A`. -/
private lemma exists_localized_retract {S R : Type} [CommRing S] [CommRing R] [Algebra S R]
    (ρ : R →ₗ[S] S) (hρ : ∀ s : S, ρ (algebraMap S R s) = s)
    (p : Ideal S) [p.IsPrime] :
    let A := Localization.AtPrime p
    let T : Submonoid R := p.primeCompl.map (algebraMap S R).toMonoidHom
    let B := Localization T
    let α : A →+* B := IsLocalization.map B (algebraMap S R)
      (show p.primeCompl ≤ T.comap (algebraMap S R).toMonoidHom from fun s hs => ⟨s, hs, rfl⟩)
    letI : Algebra A B := α.toAlgebra
    ∃ ρA : B →ₗ[A] A, ∀ a : A, ρA (algebraMap A B a) = a := by
  classical
  intro A T B α
  letI : Algebra A B := α.toAlgebra
  let ι : S →+* R := algebraMap S R
  let mkT : p.primeCompl → T := fun s => ⟨ι s.1, ⟨s.1, s.2, rfl⟩⟩
  have hfun : ∀ x : B, ∃! a : A, ∀ (r : R) (s : p.primeCompl),
      x = IsLocalization.mk' B r (mkT s) →
      a = IsLocalization.mk' A (ρ r) s := by
    intro x
    obtain ⟨r₀, t₀, hx₀⟩ := IsLocalization.mk'_surjective T x
    obtain ⟨s₀, hs₀, hι₀⟩ := t₀.2
    let s₀' : p.primeCompl := ⟨s₀, hs₀⟩
    have ht₀ : t₀ = mkT s₀' := Subtype.ext hι₀.symm
    rw [ht₀] at hx₀
    refine ⟨IsLocalization.mk' A (ρ r₀) s₀', ?_, ?_⟩
    · intro r s hxs
      have hmk : IsLocalization.mk' B r₀ (mkT s₀') =
          IsLocalization.mk' B r (mkT s) := hx₀.trans hxs
      rw [IsLocalization.mk'_eq_iff_eq] at hmk
      obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists T B).mp hmk
      obtain ⟨su, hsu, hιu⟩ := u.2
      let su' : p.primeCompl := ⟨su, hsu⟩
      have hρeq : (su'.1 * s.1) * ρ r₀ = (su'.1 * s₀'.1) * ρ r := by
        have h1 : ρ ((su'.1 * s.1) • r₀) = ρ ((su'.1 * s₀'.1) • r) := by
          congr 1
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
          have hu' : (u : R) * (ι s.1 * r₀) = (u : R) * (ι s₀'.1 * r) := hu
          rw [← hιu] at hu'
          simpa [ι, su', mul_assoc, mul_comm, mul_left_comm] using hu'
        simpa only [map_smul, smul_eq_mul] using h1
      rw [IsLocalization.mk'_eq_iff_eq]
      have h2 : algebraMap S A (su'.1 * (s.1 * ρ r₀)) =
          algebraMap S A (su'.1 * (s₀'.1 * ρ r)) := by
        rw [← mul_assoc, ← mul_assoc, hρeq]
      simp only [map_mul] at h2
      have hunit : IsUnit (algebraMap S A su'.1) := IsLocalization.map_units A su'
      have h3 := hunit.mul_left_cancel h2
      simpa [map_mul, mul_comm] using h3
    · intro a ha
      exact ha r₀ s₀' hx₀.symm
  choose f hf hf_uniq using hfun
  have hf_mk : ∀ (r : R) (s : p.primeCompl),
      f (IsLocalization.mk' B r (mkT s)) = IsLocalization.mk' A (ρ r) s :=
    fun r s => hf _ r s rfl
  have hα_mk : ∀ (s₁ : S) (s₂ : p.primeCompl),
      algebraMap A B (IsLocalization.mk' A s₁ s₂) =
        IsLocalization.mk' B (ι s₁) (mkT s₂) := fun s₁ s₂ => by
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    have hmap : ∀ s : S, algebraMap A B (algebraMap S A s) = algebraMap R B (ι s) := fun s =>
      IsLocalization.map_eq (M := p.primeCompl) (T := T)
        (show p.primeCompl ≤ T.comap ι.toMonoidHom from fun s hs => ⟨s, hs, rfl⟩) s
    change algebraMap A B (IsLocalization.mk' A s₁ s₂) * algebraMap R B (ι s₂.1) =
      algebraMap R B (ι s₁)
    rw [← hmap s₂.1, ← map_mul, IsLocalization.mk'_spec, hmap s₁]
  refine ⟨{ toFun := f
            map_add' := fun x y => by
              obtain ⟨r₁, t₁, rfl⟩ := IsLocalization.mk'_surjective T x
              obtain ⟨r₂, t₂, rfl⟩ := IsLocalization.mk'_surjective T y
              obtain ⟨s₁, hs₁, hι₁⟩ := t₁.2
              obtain ⟨s₂, hs₂, hι₂⟩ := t₂.2
              let s₁' : p.primeCompl := ⟨s₁, hs₁⟩
              let s₂' : p.primeCompl := ⟨s₂, hs₂⟩
              have ht₁ : t₁ = mkT s₁' := Subtype.ext hι₁.symm
              have ht₂ : t₂ = mkT s₂' := Subtype.ext hι₂.symm
              rw [ht₁, ht₂, ← IsLocalization.mk'_add]
              have hprod : mkT s₁' * mkT s₂' = mkT (s₁' * s₂') := by
                ext; simp [mkT, map_mul]
              rw [hprod, hf_mk, hf_mk, hf_mk]
              have hρadd : ρ (r₁ * (mkT s₂' : R) + r₂ * (mkT s₁' : R)) =
                  ρ r₁ * s₂'.1 + ρ r₂ * s₁'.1 := by
                rw [map_add]
                have h1 : r₁ * (mkT s₂' : R) = s₂'.1 • r₁ := by
                  rw [Algebra.smul_def, mul_comm]
                have h2 : r₂ * (mkT s₁' : R) = s₁'.1 • r₂ := by
                  rw [Algebra.smul_def, mul_comm]
                rw [h1, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm s₂'.1, mul_comm s₁'.1]
              rw [hρadd, IsLocalization.mk'_add]
            map_smul' := fun a x => by
              obtain ⟨s₁, s₂, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl a
              obtain ⟨r, t, rfl⟩ := IsLocalization.mk'_surjective T x
              obtain ⟨s₃, hs₃, hι₃⟩ := t.2
              let s₃' : p.primeCompl := ⟨s₃, hs₃⟩
              have ht : t = mkT s₃' := Subtype.ext hι₃.symm
              rw [ht]
              change f (algebraMap A B (IsLocalization.mk' A s₁ s₂) *
                IsLocalization.mk' B r (mkT s₃')) =
                IsLocalization.mk' A s₁ s₂ *
                  f (IsLocalization.mk' B r (mkT s₃'))
              rw [hα_mk, ← IsLocalization.mk'_mul]
              have hprod : mkT s₂ * mkT s₃' = mkT (s₂ * s₃') := by
                ext; simp [mkT, map_mul]
              rw [hprod, hf_mk, hf_mk]
              have hρmul : ρ (ι s₁ * r) = s₁ * ρ r := by
                rw [← Algebra.smul_def, map_smul, smul_eq_mul]
              rw [hρmul, IsLocalization.mk'_mul] }, fun a => by
    obtain ⟨s₁, s₂, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl a
    change f (algebraMap A B (IsLocalization.mk' A s₁ s₂)) = IsLocalization.mk' A s₁ s₂
    rw [hα_mk, hf_mk, hρ]⟩

private noncomputable def algebraQuotBotEquiv (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B ≃ₗ[A] (B ⧸ (⊥ : Ideal B)) :=
  LinearEquiv.ofBijective (Ideal.Quotient.mkₐ A (⊥ : Ideal B)).toLinearMap
    ⟨fun b₁ b₂ h => sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mp
       (by change Ideal.Quotient.mk (⊥ : Ideal B) (b₁ - b₂) = 0; rw [map_sub]; exact sub_eq_zero.mpr h)),
     Ideal.Quotient.mk_surjective⟩

private lemma isWeakRegSeq_ring_elim {R : Type} [CommRing R] {zs : List R}
    (h : IsWeakRegSeq R zs) (k : ℕ) (hk : k < zs.length) (a : R)
    (ha : (zs[k]'hk) * a ∈ Ideal.ofList (zs.take k)) :
    a ∈ Ideal.ofList (zs.take k) := by
  rw [isWeakRegSeq_congr (algebraQuotBotEquiv R R), isWeakRegSeq_algebra_quot_iff] at h
  have h1 := h k hk a (by simpa [Algebra.id.map_eq_id] using ha)
  simpa [Algebra.id.map_eq_id] using h1

private lemma isWeakRegSeq_of_regular_at_maximals {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (xs : List A)
    (hloc : ∀ (q : Ideal B) (_ : q.IsMaximal) (k : ℕ) (hk : k < xs.length) (b : B),
      algebraMap B (Localization.AtPrime q) (algebraMap A B (xs[k]'hk) * b) ∈
        (Ideal.ofList ((xs.take k).map (algebraMap A B))).map (algebraMap B (Localization.AtPrime q)) →
      algebraMap B (Localization.AtPrime q) b ∈
        (Ideal.ofList ((xs.take k).map (algebraMap A B))).map (algebraMap B (Localization.AtPrime q))) :
    IsWeakRegSeq (R := A) B xs := by
  rw [isWeakRegSeq_congr (algebraQuotBotEquiv A B), isWeakRegSeq_algebra_quot_iff]
  intro k hk b hb
  simp only [bot_sup_eq] at hb ⊢
  let Ik : Ideal B := Ideal.ofList ((xs.take k).map (algebraMap A B))
  let K : Ideal B :=
    { carrier := { s : B | s * b ∈ Ik }
      add_mem' := fun {s₁ s₂} h₁ h₂ => by
        change (s₁ + s₂) * b ∈ Ik
        rw [add_mul]; exact Ik.add_mem h₁ h₂
      zero_mem' := by simp
      smul_mem' := fun c s hs => by
        change (c * s) * b ∈ Ik
        rw [mul_assoc]
        exact Ik.mul_mem_left c hs }
  have hK_top : K = ⊤ := by
    refine Classical.byContradiction fun hKne => ?_
    obtain ⟨q, hq_max, hKq⟩ := Ideal.exists_le_maximal K hKne
    haveI : q.IsMaximal := hq_max
    haveI : q.IsPrime := hq_max.isPrime
    let L := Localization.AtPrime q
    have hb_L : algebraMap B L b ∈ Ik.map (algebraMap B L) :=
      hloc q hq_max k hk b (Ideal.mem_map_of_mem (algebraMap B L) hb)
    rw [IsLocalization.mem_map_algebraMap_iff q.primeCompl L] at hb_L
    obtain ⟨⟨⟨c, hc⟩, s⟩, hs⟩ := hb_L
    have heqL : algebraMap B L (b * s) = algebraMap B L c := by
      rw [map_mul]; exact hs
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists q.primeCompl L).mp heqL
    have htsK : ((t * s : q.primeCompl) : B) ∈ K := by
      change ((t : B) * (s : B)) * b ∈ Ik
      have hmul : ((t : B) * (s : B)) * b = (t : B) * c := calc
        ((t : B) * (s : B)) * b = (t : B) * (b * (s : B)) := by ring
        _ = (t : B) * c := ht
      rw [hmul]
      exact Ik.mul_mem_left (t : B) hc
    exact (t * s).2 (hKq htsK)
  have h1K : (1 : B) ∈ K := hK_top.symm ▸ trivial
  have hbIk : b ∈ Ik := by simpa [K] using h1K
  exact hbIk

private lemma isIntegral_localized {S R : Type} [CommRing S] [CommRing R] [Algebra S R]
    [Algebra.IsIntegral S R] (p : Ideal S) [p.IsPrime] :
    let A := Localization.AtPrime p
    let T : Submonoid R := p.primeCompl.map (algebraMap S R).toMonoidHom
    let B := Localization T
    let α : A →+* B := IsLocalization.map B (algebraMap S R)
      (show p.primeCompl ≤ T.comap (algebraMap S R).toMonoidHom from fun s hs => ⟨s, hs, rfl⟩)
    letI : Algebra A B := α.toAlgebra
    Algebra.IsIntegral A B := by
  intro A T B α
  letI : Algebra A B := α.toAlgebra
  let ι : S →+* R := algebraMap S R
  have hcomp : (algebraMap A B).comp (algebraMap S A) = (algebraMap R B).comp ι := by
    ext s'
    exact IsLocalization.map_eq (M := p.primeCompl) (T := T)
      (show p.primeCompl ≤ T.comap ι.toMonoidHom from fun s hs => ⟨s, hs, rfl⟩) s'
  constructor
  intro b
  obtain ⟨r, t, rfl⟩ := IsLocalization.mk'_surjective T b
  obtain ⟨s, hs, hts⟩ := t.2
  have ht_eq : IsLocalization.mk' B r t =
      (algebraMap A B (IsLocalization.mk' A 1 ⟨s, hs⟩)) * algebraMap R B r := by
    have hα1 : algebraMap A B (IsLocalization.mk' A 1 ⟨s, hs⟩) =
        IsLocalization.mk' B (ι 1) (⟨ι s, ⟨s, hs, rfl⟩⟩ : T) := by
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      have hmap : ∀ s' : S, algebraMap A B (algebraMap S A s') = algebraMap R B (ι s') := fun s' =>
        RingHom.congr_fun hcomp s'
      change algebraMap A B (IsLocalization.mk' A 1 ⟨s, hs⟩) * algebraMap R B (ι s) =
        algebraMap R B (ι 1)
      rw [← hmap s, ← map_mul, IsLocalization.mk'_spec, hmap 1]
    rw [hα1, ← IsLocalization.mk'_one (M := T) B r, ← IsLocalization.mk'_mul,
      map_one, one_mul, mul_one]
    congr 1
    exact Subtype.ext hts.symm
  rw [ht_eq]
  refine IsIntegral.mul isIntegral_algebraMap ?_
  obtain ⟨P, hP_monic, hP_root⟩ := Algebra.IsIntegral.isIntegral (R := S) r
  refine ⟨P.map (algebraMap S A), hP_monic.map _, ?_⟩
  rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂ P ι (algebraMap R B) r, hP_root, map_zero]

private lemma exists_sop_of_isNoetherianLocal (A : Type) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] {d : ℕ} (hd : ringKrullDim A = (d : ℕ∞)) :
    ∃ xs : List A, xs.length = d ∧
      (∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal A) ∧
      (∀ P : Ideal A, P.IsPrime → Ideal.ofList xs ≤ P → P = IsLocalRing.maximalIdeal A) := by
  classical
  have hmA_ht : (IsLocalRing.maximalIdeal A).height = d := by
    have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [hd] at h1
    exact WithBot.coe_eq_coe.mp h1
  obtain ⟨J, hJm, hJrank, hJht⟩ :=
    exists_spanRank_le_and_le_height_of_le_height (IsLocalRing.maximalIdeal A) d hmA_ht.ge
  have hex_s : ∃ s : Finset A, s.card ≤ d ∧ Ideal.span (s : Set A) = J := by
    obtain ⟨s, hs_card, hs_span⟩ := Submodule.exists_span_set_card_eq_spanRank (M := A) J
    have hs_fin : s.Finite := by
      rw [← Cardinal.lt_aleph0_iff_set_finite, hs_card]
      exact lt_of_le_of_lt hJrank (Cardinal.nat_lt_aleph0 d)
    refine ⟨hs_fin.toFinset, ?_, by simpa using hs_span⟩
    have hc : (hs_fin.toFinset.card : Cardinal) ≤ d := by
      have heq : (hs_fin.toFinset.card : Cardinal) = Cardinal.mk s := by
        rw [← Cardinal.mk_coe_finset]
        exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun x => Set.Finite.mem_toFinset hs_fin))
      rw [heq, hs_card]
      exact hJrank
    exact_mod_cast hc
  obtain ⟨sA, hsA_card, hsA_span⟩ := hex_s
  let xs : List A := sA.toList
  have hxs_mem : ∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal A := fun x hx =>
    hJm (hsA_span ▸ Ideal.subset_span (Finset.mem_toList.mp hx))
  have hxs_span : Ideal.ofList xs = J := by
    rw [← hsA_span]
    apply le_antisymm
    · rw [Ideal.ofList, Ideal.span_le]
      intro a ha
      exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_toList.mp ha))
    · rw [Ideal.span_le]
      intro a ha
      exact Ideal.subset_span (Finset.mem_toList.mpr ha)
  have hJ_uniq : ∀ P : Ideal A, P.IsPrime → J ≤ P → P = IsLocalRing.maximalIdeal A := by
    intro P hP hJP
    haveI : P.IsPrime := hP
    haveI : FiniteRingKrullDim A := finiteRingKrullDim_of_isNoetherianLocal A
    have hP_ht : P.primeHeight = ringKrullDim A := by
      apply le_antisymm Ideal.primeHeight_le_ringKrullDim
      rw [hd]
      exact WithBot.coe_le_coe.mpr (hJht.trans (by
        rw [← Ideal.height_eq_primeHeight]
        exact Ideal.height_mono hJP))
    exact (Ideal.primeHeight_eq_ringKrullDim_iff).mp hP_ht
  have hxs_len : xs.length = d := by
    have hle : xs.length ≤ d := by simpa [xs] using hsA_card
    have hm_min : IsLocalRing.maximalIdeal A ∈ (Ideal.span (sA : Set A)).minimalPrimes := by
      rw [hsA_span]
      refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, hJm⟩, ?_⟩
      rintro P ⟨hP, hJP⟩ _
      rw [hJ_uniq P hP hJP]
    have hge : (d : ℕ∞) ≤ sA.card := by
      rw [← hmA_ht, Ideal.height_eq_primeHeight]
      exact kht_finset sA.card sA le_rfl (IsLocalRing.maximalIdeal A) hm_min
    have hge_nat : d ≤ xs.length := by
      have : d ≤ sA.card := by exact_mod_cast hge
      simpa [xs] using this
    omega
  exact ⟨xs, hxs_len, hxs_mem, fun P hP hle => hJ_uniq P hP (hxs_span ▸ hle)⟩

private lemma regular_at_maximal_of_cm {A B R₁ : Type} [CommRing A] [CommRing B] [CommRing R₁]
    [IsLocalRing A] [IsNoetherianRing R₁] [IsCohenMacaulayLocalRing R₁]
    [Algebra A B] [Algebra.IsIntegral A B]
    (q : Ideal B) [hq_max : q.IsMaximal]
    (eL : R₁ ≃+* Localization.AtPrime q)
    {d : ℕ} (hdim_R₁ : ringKrullDim R₁ = (d : ℕ∞))
    (xs : List A) (hxs_len : xs.length = d)
    (hxs_mem : ∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal A)
    (hxs_uniq : ∀ P : Ideal A, P.IsPrime → Ideal.ofList xs ≤ P → P = IsLocalRing.maximalIdeal A)
    (k : ℕ) (hk : k < xs.length) (b : B)
    (hmem_IkL : algebraMap B (Localization.AtPrime q) (algebraMap A B (xs[k]'hk) * b) ∈
      (Ideal.ofList ((xs.take k).map (algebraMap A B))).map (algebraMap B (Localization.AtPrime q))) :
    algebraMap B (Localization.AtPrime q) b ∈
      (Ideal.ofList ((xs.take k).map (algebraMap A B))).map (algebraMap B (Localization.AtPrime q)) := by
  classical
  let L := Localization.AtPrime q
  haveI : q.IsPrime := hq_max.isPrime
  have hqA_max : (q.comap (algebraMap A B)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  have hqA_eq : q.comap (algebraMap A B) = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal hqA_max
  have hdepth_R₁ : IsLocalRing.depth (ModuleCat.of R₁ R₁) = d := by
    have h1 := ‹IsCohenMacaulayLocalRing R₁›.depth_eq_dim
    rw [hdim_R₁] at h1
    exact (WithBot.coe_eq_coe.mp h1).symm
  let φ : A →+* R₁ := eL.symm.toRingHom.comp ((algebraMap B L).comp (algebraMap A B))
  let zs : List R₁ := xs.map φ
  have hzs_mem : ∀ z ∈ zs, z ∈ IsLocalRing.maximalIdeal R₁ := by
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxA : x ∈ IsLocalRing.maximalIdeal A := hxs_mem x hx
    have hxB : algebraMap A B x ∈ q := by
      change x ∈ q.comap (algebraMap A B)
      rwa [hqA_eq]
    have hxL : algebraMap B L (algebraMap A B x) ∈ IsLocalRing.maximalIdeal L := by
      change algebraMap A B x ∈ (IsLocalRing.maximalIdeal L).comap (algebraMap B L)
      rwa [IsLocalization.AtPrime.comap_maximalIdeal L q]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hxL ⊢
    intro hu
    exact hxL (by simpa [φ] using hu.map eL.toRingHom)
  have hzs_uniq : ∀ P : Ideal R₁, P.IsPrime → (⊤ : Submodule R₁ R₁).annihilator ≤ P →
      (∀ z ∈ zs, z ∈ P) → P = IsLocalRing.maximalIdeal R₁ := by
    intro P hP _ hzsP
    haveI : P.IsPrime := hP
    let PL : Ideal L := P.comap eL.symm.toRingHom
    haveI : PL.IsPrime := hP.comap _
    let PB : Ideal B := PL.comap (algebraMap B L)
    haveI : PB.IsPrime := ‹PL.IsPrime›.comap _
    have hPB_le_q : PB ≤ q := by
      intro r hr
      have hmem : r ∈ (IsLocalRing.maximalIdeal L).comap (algebraMap B L) :=
        IsLocalRing.le_maximalIdeal ‹PL.IsPrime›.ne_top hr
      rwa [IsLocalization.AtPrime.comap_maximalIdeal L q] at hmem
    have hPA_ge : Ideal.ofList xs ≤ PB.comap (algebraMap A B) := by
      rw [Ideal.ofList, Ideal.span_le]
      intro x hx
      exact hzsP (φ x) (List.mem_map_of_mem (f := φ) hx)
    have hPA_eq : PB.comap (algebraMap A B) = IsLocalRing.maximalIdeal A :=
      hxs_uniq _ (‹PB.IsPrime›.comap _) hPA_ge
    have hPB_eq_q : PB = q := by
      refine le_antisymm hPB_le_q ?_
      refine Classical.byContradiction fun hnot => ?_
      rw [SetLike.not_le_iff_exists] at hnot
      obtain ⟨r, hr1, hr2⟩ := hnot
      have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := A) hPB_le_q ⟨hr1, hr2⟩
        (Algebra.IsIntegral.isIntegral r)
      rw [hPA_eq, hqA_eq] at hlt
      exact lt_irrefl _ hlt
    have hPL_eq : PL = IsLocalRing.maximalIdeal L :=
      isLocalization_atPrime_eq_maximalIdeal q PL hPB_eq_q
    have hP_max : P.IsMaximal := by
      have : PL.IsMaximal := hPL_eq ▸ IsLocalRing.maximalIdeal.isMaximal L
      exact isMaximal_of_comap_isMaximal eL.symm.toRingHom eL.symm.surjective this
    exact IsLocalRing.eq_maximalIdeal hP_max
  have hreg_R₁ : IsWeakRegSeq (R := R₁) R₁ zs := by
    refine isWeakRegSeq_of_sop zs hzs_mem ?_ hzs_uniq
    rw [List.length_map, hxs_len, hdepth_R₁]
  have hk_zs : k < zs.length := by simpa [zs] using hk
  let Ik : Ideal B := Ideal.ofList ((xs.take k).map (algebraMap A B))
  have hIk_map : (Ik.map (algebraMap B L)).map eL.symm.toRingHom =
      Ideal.ofList (zs.take k) := by
    dsimp [Ik, zs]
    rw [Ideal.ofList, Ideal.ofList, Ideal.map_span, Ideal.map_span, ← List.map_take]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨algebraMap B L (algebraMap A B y), ⟨algebraMap A B y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  have hmem_R₁ : (zs[k]'hk_zs) * eL.symm (algebraMap B L b) ∈ Ideal.ofList (zs.take k) := by
    rw [← hIk_map]
    have hzk : (zs[k]'hk_zs) = eL.symm (algebraMap B L (algebraMap A B (xs[k]'hk))) := by
      simp [zs, φ]; rfl
    rw [hzk, ← map_mul, ← map_mul]
    exact Ideal.mem_map_of_mem eL.symm.toRingHom hmem_IkL
  have hb_R₁ : eL.symm (algebraMap B L b) ∈ Ideal.ofList (zs.take k) :=
    isWeakRegSeq_ring_elim hreg_R₁ k hk_zs (eL.symm (algebraMap B L b)) hmem_R₁
  rw [← hIk_map] at hb_R₁
  have h1 := Ideal.mem_map_of_mem eL.toRingHom hb_R₁
  rw [Ideal.map_map] at h1
  have hcomp : eL.toRingHom.comp eL.symm.toRingHom = RingHom.id L := by
    ext l; exact eL.apply_symm_apply l
  rw [hcomp, Ideal.map_id] at h1
  simpa [Ik] using h1

/-- Show `Localization.AtPrime p` is Cohen-Macaulay given a localized retract, integrality,
    height preservation, and CM-ness of `R`. -/
private lemma cm_local_of_descent {S R : Type} [CommRing S] [CommRing R] [Algebra S R]
    [IsNoetherianRing S] [IsNoetherianRing R] [Algebra.IsIntegral S R] [IsCohenMacaulayRing R]
    (ρ : R →ₗ[S] S) (hρ : ∀ s : S, ρ (algebraMap S R s) = s)
    (hht : ∀ q : Ideal R, ∀ (_ : q.IsPrime), q.primeHeight = (q.comap (algebraMap S R)).primeHeight)
    (p : Ideal S) [hp : p.IsPrime] :
    IsCohenMacaulayLocalRing (Localization.AtPrime p) := by
  let ι : S →+* R := algebraMap S R
  let A := Localization.AtPrime p
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A ‹_›
  let T : Submonoid R := p.primeCompl.map ι.toMonoidHom
  let B := Localization T
  let α : A →+* B := IsLocalization.map B ι
    (show p.primeCompl ≤ T.comap ι.toMonoidHom from fun s hs => ⟨s, hs, rfl⟩)
  letI : Algebra A B := α.toAlgebra
  haveI : Algebra.IsIntegral A B := isIntegral_localized p
  obtain ⟨ρA, hρA⟩ := exists_localized_retract ρ hρ p
  obtain ⟨d, hd⟩ := exists_nat_ringKrullDim_of_isNoetherianLocal A
  obtain ⟨xs, hxs_len, hxs_mem, hxs_uniq⟩ := exists_sop_of_isNoetherianLocal A hd
  have hcomp : (algebraMap A B).comp (algebraMap S A) = (algebraMap R B).comp ι := by
    ext s'
    exact IsLocalization.map_eq (M := p.primeCompl) (T := T)
      (show p.primeCompl ≤ T.comap ι.toMonoidHom from fun s hs => ⟨s, hs, rfl⟩) s'
  have hreg_B : IsWeakRegSeq (R := A) B xs := by
    refine isWeakRegSeq_of_regular_at_maximals xs (fun q hq_max k hk b hmem_IkL => ?_)
    haveI : q.IsMaximal := hq_max
    haveI : q.IsPrime := hq_max.isPrime
    let q₀ : Ideal R := q.comap (algebraMap R B)
    haveI : q₀.IsPrime := hq_max.isPrime.comap _
    have hqA_eq : q.comap (algebraMap A B) = IsLocalRing.maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q)
    have hq₀_comap : q₀.comap ι = p := by
      have h1 : q₀.comap ι = (q.comap (algebraMap A B)).comap (algebraMap S A) := by
        rw [Ideal.comap_comap, ← hcomp, ← Ideal.comap_comap]
      rw [h1, hqA_eq, IsLocalization.AtPrime.comap_maximalIdeal A p]
    let R₁ := Localization.AtPrime q₀
    haveI : IsNoetherianRing R₁ := IsLocalization.isNoetherianRing q₀.primeCompl R₁ ‹_›
    haveI : IsCohenMacaulayLocalRing R₁ := IsCohenMacaulayRing.CM_localize q₀ ‹q₀.IsPrime›
    have hdim_R₁ : ringKrullDim R₁ = (d : ℕ∞) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height q₀ R₁, Ideal.height_eq_primeHeight,
        hht q₀ ‹q₀.IsPrime›]
      have hp_ht : (q₀.comap ι).primeHeight = (d : ℕ∞) := by
        have h1 : ringKrullDim A = p.height := IsLocalization.AtPrime.ringKrullDim_eq_height p A
        rw [hd] at h1
        have h2 : p.height = d := (WithBot.coe_eq_coe.mp h1).symm
        rw [← Ideal.height_eq_primeHeight, hq₀_comap, h2]
      rw [hp_ht]
    exact regular_at_maximal_of_cm q
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization T q).toRingEquiv
      hdim_R₁ xs hxs_len hxs_mem hxs_uniq k hk b hmem_IkL
  have hdepth_B : (d : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A B) := by
    rw [← hxs_len]
    exact depth_ge_of_isWeakRegSeq hxs_mem hreg_B
  have hdepth_A : (d : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A A) := by
    rw [IsLocalRing.depth, Ideal.depth, le_moduleDepth_iff] at hdepth_B ⊢
    intro i hi
    haveI := hdepth_B i hi
    let iHom : ModuleCat.of A A ⟶ ModuleCat.of A B := ModuleCat.ofHom (Algebra.linearMap A B)
    let pHom : ModuleCat.of A B ⟶ ModuleCat.of A A := ModuleCat.ofHom ρA
    have hip : iHom ≫ pHom = 𝟙 (ModuleCat.of A A) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact hρA a
    exact subsingleton_ext_of_retract iHom pHom hip
  exact { depth_eq_dim := le_antisymm (by rw [hd]; exact WithBot.coe_le_coe.mpr hdepth_A)
            depth_le_ringKrullDim }

end LocalDescent

end FATE_X_71_Aux

/--
Let \( G \) be a finite group acting as automorphisms of an algebra \( R \) over a field of characteristic \( 0 \).
Show that if \( R \) is Cohen-Macaulay, then the ring of invariants \( R^G \) is Cohen-Macaulay.
-/
theorem fixedPoints_isCohenMacaulayRing {R : Type} [CommRing R] (k : Type) [Field k]
    [CharZero k] [Algebra k R] [IsNoetherianRing R] [IsCohenMacaulayRing R]
    (G : Subgroup (R ≃ₐ[k] R)) [Finite G] :
    IsCohenMacaulayRing (FixedPoints.subalgebra k R G) := by
  haveI : IsNoetherianRing (FixedPoints.subalgebra k R G) :=
    FATE_X_71_Aux.isNoetherianRing_fixedPoints G
  haveI : Algebra.IsIntegral (FixedPoints.subalgebra k R G) R :=
    FATE_X_71_Aux.isIntegral_fixedPoints G
  refine ⟨fun p hp => ?_⟩
  haveI : p.IsPrime := hp
  exact FATE_X_71_Aux.cm_local_of_descent (FATE_X_71_Aux.reynolds G)
    (FATE_X_71_Aux.reynolds_algebraMap G)
    (fun q hq => by haveI : q.IsPrime := hq; exact FATE_X_71_Aux.primeHeight_eq_comap G q) p
