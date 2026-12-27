import Mathlib

private lemma f29_compactSpace_algEquiv (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] : CompactSpace (L ≃ₐ[K] L) := by
  classical
  letI : TopologicalSpace L := ⊥
  haveI : DiscreteTopology L := ⟨rfl⟩
  let coeFn' : (L ≃ₐ[K] L) → (L → L) := fun σ x => σ x
  have hInd : Topology.IsInducing coeFn' := by
    rw [Topology.isInducing_iff_nhds]
    intro σ
    ext s
    rw [Filter.mem_comap, GroupFilterBasis.nhds_eq (x₀ := σ) (galGroupBasis K L)]
    constructor
    · rintro ⟨b, ⟨H, ⟨E, hE_fin, rfl⟩, rfl⟩, hsub⟩
      haveI : FiniteDimensional K E := hE_fin
      let B := Module.finBasis K E
      let F : Finset L := Finset.univ.image (fun i => (B i : L))
      let t : Set (L → L) := {f : L → L | ∀ x ∈ F, f x = σ x}
      refine ⟨t, ?_, ?_⟩
      · have ht_open : IsOpen t := by
          have : t = ⋂ x ∈ F, (fun f : L → L => f x) ⁻¹' {σ x} := by
            ext f; simp [t]
          rw [this]
          exact isOpen_biInter_finset (fun x _ => (isOpen_discrete {σ x}).preimage (continuous_apply x))
        exact ht_open.mem_nhds (fun x _ => rfl)
      · intro τ hτ
        have hmem : σ⁻¹ * τ ∈ E.fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff]
          intro x hx
          have hlin : (σ⁻¹ * τ).toLinearMap.comp (Submodule.subtype E.toSubmodule) =
              (Submodule.subtype E.toSubmodule) := by
            apply B.ext
            intro i
            simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
              AlgEquiv.toLinearMap_apply]
            have hi : (B i : L) ∈ F := Finset.mem_image_of_mem (fun j => (B j : L)) (Finset.mem_univ i)
            have heq : τ (B i : L) = σ (B i : L) := hτ (B i : L) hi
            change σ.symm (τ (B i : L)) = (B i : L)
            rw [heq, AlgEquiv.symm_apply_apply]
          have := LinearMap.congr_fun hlin ⟨x, hx⟩
          simpa using this
        have hmul : σ * (σ⁻¹ * τ) ∈ s := hsub hmem
        simpa using hmul
    · rintro ⟨t, ht, hsub⟩
      rw [nhds_pi, Filter.mem_pi'] at ht
      rcases ht with ⟨F, u, hu, hFt⟩
      let E : IntermediateField K L := IntermediateField.adjoin K (F : Set L)
      have hE_fin : FiniteDimensional K E :=
        IntermediateField.finiteDimensional_adjoin
          (fun x _ => Algebra.IsIntegral.isIntegral (R := K) x)
      refine ⟨E.fixingSubgroup.carrier, ⟨E.fixingSubgroup, ⟨E, hE_fin, rfl⟩, rfl⟩, ?_⟩
      intro τ hτ
      apply hsub
      apply hFt
      intro x hx
      have hxE : x ∈ E := IntermediateField.subset_adjoin K (F : Set L) hx
      have hτx : τ x = x := (IntermediateField.mem_fixingSubgroup_iff E τ).mp hτ x hxE
      change σ (τ x) ∈ u x
      rw [hτx]
      exact mem_of_mem_nhds (hu x)
  have hRange_eq : Set.range coeFn' =
      ({f : L → L | f 1 = 1} ∩
        ⋂ (a : L) (b : L), {f : L → L | f (a * b) = f a * f b}) ∩
      ((⋂ (a : L) (b : L), {f : L → L | f (a + b) = f a + f b}) ∩
        ⋂ (c : K), {f : L → L | f (algebraMap K L c) = algebraMap K L c}) := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨⟨map_one σ, fun a b => map_mul σ a b⟩,
        ⟨fun a b => map_add σ a b, fun c => σ.commutes c⟩⟩
    · rintro ⟨⟨h1, hmul⟩, ⟨hadd, hcomm⟩⟩
      let φ : L →ₐ[K] L :=
        { toFun := f
          map_one' := h1
          map_mul' := hmul
          map_zero' := by
            show f 0 = 0
            have h0 := hadd 0 0
            simp only [add_zero] at h0
            exact add_left_cancel (a := f 0) (by rw [add_zero]; exact h0.symm)
          map_add' := hadd
          commutes' := hcomm }
      have hbij : Function.Bijective φ := by
        refine ⟨φ.toRingHom.injective, ?_⟩
        intro y
        let R : Set L := (minpoly K y).rootSet L
        have hR_fin : R.Finite := Polynomial.rootSet_finite (minpoly K y) L
        haveI : Finite R := hR_fin.to_subtype
        have hmaps : Set.MapsTo φ R R := by
          intro z hz
          rw [Polynomial.mem_rootSet] at hz ⊢
          refine ⟨hz.1, ?_⟩
          have := Polynomial.aeval_algHom_apply φ z (minpoly K y)
          rw [this, hz.2, map_zero]
        let gR : R → R := fun z => ⟨φ z.1, hmaps z.2⟩
        have hgR_inj : Function.Injective gR := by
          intro z1 z2 h
          exact Subtype.ext (φ.toRingHom.injective (congrArg Subtype.val h))
        have hgR_surj : Function.Surjective gR := Finite.injective_iff_surjective.mp hgR_inj
        have hyR : y ∈ R := by
          rw [Polynomial.mem_rootSet]
          exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), minpoly.aeval K y⟩
        obtain ⟨z, hz⟩ := hgR_surj ⟨y, hyR⟩
        exact ⟨z.1, congrArg Subtype.val hz⟩
      exact ⟨AlgEquiv.ofBijective φ hbij, rfl⟩
  have hRange_closed : IsClosed (Set.range coeFn') := by
    rw [hRange_eq]
    have hmul_cont : Continuous (fun p : L × L => p.1 * p.2) := continuous_of_discreteTopology
    have hadd_cont : Continuous (fun p : L × L => p.1 + p.2) := continuous_of_discreteTopology
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (continuous_apply 1) continuous_const
    · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hc : Continuous (fun f : L → L => f a * f b) := by
        change Continuous ((fun p : L × L => p.1 * p.2) ∘ (fun f : L → L => (f a, f b)))
        exact hmul_cont.comp ((continuous_apply a).prod_mk (continuous_apply b))
      exact isClosed_eq (continuous_apply (a * b)) hc
    · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hc : Continuous (fun f : L → L => f a + f b) := by
        change Continuous ((fun p : L × L => p.1 + p.2) ∘ (fun f : L → L => (f a, f b)))
        exact hadd_cont.comp ((continuous_apply a).prod_mk (continuous_apply b))
      exact isClosed_eq (continuous_apply (a + b)) hc
    · refine isClosed_iInter fun c => ?_
      exact isClosed_eq (continuous_apply (algebraMap K L c)) continuous_const
  have hRange_sub : Set.range coeFn' ⊆ Set.pi Set.univ (fun x : L => (minpoly K x).rootSet L) := by
    rintro _ ⟨σ, rfl⟩ x _
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
    dsimp [coeFn']
    have := Polynomial.aeval_algHom_apply σ.toAlgHom x (minpoly K x)
    rw [show σ x = σ.toAlgHom x from rfl, this, minpoly.aeval K x, map_zero]
  have hPi_compact : IsCompact (Set.pi Set.univ (fun x : L => (minpoly K x).rootSet L)) :=
    isCompact_univ_pi (fun x => (Polynomial.rootSet_finite (minpoly K x) L).isCompact)
  have hRange_compact : IsCompact (Set.range coeFn') :=
    hPi_compact.of_isClosed_subset hRange_closed hRange_sub
  refine ⟨?_⟩
  rw [hInd.isCompact_iff, Set.image_univ]
  exact hRange_compact

/--
Let $K/\mathbb{Q}$ be a finite extension. Let $g$ be an element of the absolute Galois group $G(K)$ of $K$.
Show that the subgroup generated by $g$ is closed in $G(K)$ if and only if $g$ is torsion.
-/
theorem isClosed_zpowers_iff_isOfFinOrder (K : Type)
    [Field K] [Algebra ℚ K] [Module.Finite ℚ K] (g : Field.absoluteGaloisGroup K) :
    IsClosed ((Subgroup.zpowers g) : Set (Field.absoluteGaloisGroup K)) ↔ IsOfFinOrder g := by
  haveI : Algebra.IsIntegral K (AlgebraicClosure K) :=
    Algebra.isAlgebraic_iff_isIntegral.mp (AlgebraicClosure.isAlgebraic K)
  haveI : T2Space (Field.absoluteGaloisGroup K) :=
    krullTopology_t2 (K := K) (L := AlgebraicClosure K)
  haveI : TopologicalGroup (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (TopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI : CompactSpace (Field.absoluteGaloisGroup K) :=
    f29_compactSpace_algEquiv K (AlgebraicClosure K)
  constructor
  · intro hclosed
    let H := Subgroup.zpowers g
    haveI : CompactSpace H := isCompact_iff_compactSpace.mp hclosed.isCompact
    haveI : T2Space H := inferInstance
    haveI : BaireSpace H := inferInstance
    haveI : Countable H :=
      Function.Surjective.countable (f := fun n : ℤ => (⟨g ^ n, n, rfl⟩ : H))
        (fun ⟨_, n, hn⟩ => ⟨n, Subtype.ext hn⟩)
    have hiso : ∃ x : H, IsOpen ({x} : Set H) := by
      by_contra hno
      push_neg at hno
      have hdense : ∀ x : H, Dense ({x}ᶜ : Set H) := by
        intro x
        rw [dense_iff_inter_open]
        intro U hU ⟨y, hy⟩
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub : U ⊆ {x} := by
          intro z hz
          by_contra hzx
          exact Set.eq_empty_iff_forall_not_mem.mp hempty z ⟨hz, hzx⟩
        have hUeq : U = {x} := by
          ext z
          constructor
          · exact fun hz => hsub hz
          · intro hz
            rw [Set.mem_singleton_iff] at hz
            have hyx : y = x := hsub hy
            rwa [hz, ← hyx]
        exact hno x (hUeq ▸ hU)
      have hInt : Dense (⋂ x : H, ({x}ᶜ : Set H)) :=
        dense_iInter_of_isOpen (fun x => isClosed_singleton.isOpen_compl) hdense
      have hEqEmpty : (⋂ x : H, ({x}ᶜ : Set H)) = ∅ := by
        ext x
        simp
      rw [hEqEmpty, dense_iff_closure_eq, closure_empty] at hInt
      have h1 : (1 : H) ∈ (∅ : Set H) := hInt.symm ▸ Set.mem_univ (1 : H)
      exact h1
    rcases hiso with ⟨x, hx⟩
    haveI : DiscreteTopology H := by
      rw [discreteTopology_iff_isOpen_singleton_one]
      have hpre : ({(1 : H)} : Set H) = (fun z : H => x * z) ⁻¹' {x} := by
        ext z
        simp
      rw [hpre]
      exact hx.preimage (continuous_const.mul continuous_id)
    have hfinU : (Set.univ : Set H).Finite := isCompact_univ.finite_of_discrete
    haveI : Finite H := Set.finite_univ_iff.mp hfinU
    exact finite_zpowers.mp (Set.toFinite _)
  · intro hfin
    exact (finite_zpowers.mpr hfin).isClosed
