import Mathlib

/--
A Galois extension such that the degree of the extension is a power of a prime \( p \) is
called a p-extension.
-/
class IsPExtension (F E : Type) [Field F] [Field E] [Algebra F E]
    (p : ℕ) : Prop extends IsGalois F E where
    rank_eq_pow : ∃ (n : ℕ), Module.rank F E = p ^ n

private lemma pExt_core (F K L E : Type) [Field F] [Field K] [Field L] [Field E]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    [Algebra F E] [Algebra L E] [IsScalarTower F L E]
    (p : ℕ) (hp : p.Prime)
    [IsPExtension F K p] [IsPExtension K L p]
    (h_normalClosure : IsNormalClosure F L E) : IsPExtension F E p := by
  classical
  -- Step 1: Finite dimensionality and prime-power degrees of K/F and L/K
  obtain ⟨a, ha_rank⟩ := IsPExtension.rank_eq_pow (F := F) (E := K) (p := p)
  obtain ⟨b, hb_rank⟩ := IsPExtension.rank_eq_pow (F := K) (E := L) (p := p)
  have hFK_rank : Module.rank F K = ((p ^ a : ℕ) : Cardinal) := by simpa using ha_rank
  have hKL_rank : Module.rank K L = ((p ^ b : ℕ) : Cardinal) := by simpa using hb_rank
  haveI : FiniteDimensional F K := Module.finite_of_rank_eq_nat hFK_rank
  haveI : FiniteDimensional K L := Module.finite_of_rank_eq_nat hKL_rank
  haveI : FiniteDimensional F L := Module.Finite.trans K L
  have hFK_fin : Module.finrank F K = p ^ a := Module.finrank_eq_of_rank_eq hFK_rank
  have hKL_fin : Module.finrank K L = p ^ b := Module.finrank_eq_of_rank_eq hKL_rank
  -- Step 2: E/F is Normal, FiniteDimensional, and Separable (hence IsGalois)
  haveI : Normal F E := h_normalClosure.normal
  have hnc_top : IntermediateField.normalClosure F L E = ⊤ :=
    (Algebra.IsAlgebraic.isNormalClosure_iff (F := F) (K := L) (L := E)).mp h_normalClosure |>.2
  haveI : FiniteDimensional F (IntermediateField.normalClosure F L E) :=
    normalClosure.is_finiteDimensional F L E
  haveI : FiniteDimensional F E := by
    let e : (IntermediateField.normalClosure F L E) ≃ₐ[F] E :=
      (IntermediateField.equivOfEq hnc_top).trans IntermediateField.topEquiv
    exact e.toLinearEquiv.finiteDimensional
  haveI : Algebra.IsSeparable F K := IsGalois.to_isSeparable
  haveI : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  haveI : Algebra.IsSeparable F L := Algebra.IsSeparable.trans F K L
  haveI : Algebra.IsSeparable F E := by
    have hle : IntermediateField.normalClosure F L E ≤ separableClosure F E := by
      rw [normalClosure_le_iff]
      intro f x hx
      rcases hx with ⟨y, rfl⟩
      rw [mem_separableClosure_iff]
      have hsep : IsSeparable F y := Algebra.IsSeparable.isSeparable F y
      simpa [IsSeparable, minpoly.algHom_eq f f.injective] using hsep
    have htop : separableClosure F E = ⊤ := top_le_iff.mp (hnc_top ▸ hle)
    refine ⟨fun x => ?_⟩
    rw [← mem_separableClosure_iff, htop]
    trivial
  haveI : IsGalois F E := {}
  -- Step 3: Tower F → K → L → E
  letI : Algebra K E := RingHom.toAlgebra ((algebraMap L E).comp (algebraMap K L))
  haveI : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' (by
    change algebraMap F E = (algebraMap L E).comp ((algebraMap K L).comp (algebraMap F K))
    rw [← IsScalarTower.algebraMap_eq F K L, ← IsScalarTower.algebraMap_eq F L E])
  haveI : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  haveI : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite F K E
  -- Step 4: Every σ : E ≃ₐ[F] E preserves algebraMap K E
  let K' : IntermediateField F E := (IsScalarTower.toAlgHom F K E).fieldRange
  haveI : Normal F K' := Normal.of_algEquiv (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F K E))
  have hK'_inv : ∀ (σ : E ≃ₐ[F] E) (y : K), ∃ y' : K, σ (algebraMap K E y) = algebraMap K E y' := by
    intro σ y
    have hmap := (IntermediateField.normal_iff_forall_map_eq'.1 (inferInstance : Normal F K')) σ
    have hmem : σ (algebraMap K E y) ∈ K'.map (σ : E →ₐ[F] E) :=
      ⟨algebraMap K E y, ⟨y, rfl⟩, rfl⟩
    rw [hmap] at hmem
    rcases hmem with ⟨y', hy'⟩
    exact ⟨y', hy'.symm⟩
  -- Step 5: Injective MonoidHom Gal(E/K) → ((E ≃ₐ[F] E) → Gal(L/K))
  let conjAut (σ : E ≃ₐ[F] E) (τ : E ≃ₐ[K] E) : E ≃ₐ[K] E :=
    { (σ.trans (τ.restrictScalars F)).trans σ.symm with
      commutes' := fun y => by
        change σ.symm (τ (σ (algebraMap K E y))) = algebraMap K E y
        obtain ⟨y', hy'⟩ := hK'_inv σ y
        rw [hy', τ.commutes y', ← hy', σ.symm_apply_apply] }
  let res : (E ≃ₐ[K] E) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  let Φ : (E ≃ₐ[K] E) →* ((E ≃ₐ[F] E) → (L ≃ₐ[K] L)) :=
    { toFun := fun τ σ => res (conjAut σ τ)
      map_one' := by
        ext σ x
        have h1 : conjAut σ 1 = 1 := by
          ext z
          change σ.symm ((1 : E ≃ₐ[K] E) (σ z)) = z
          simp
        rw [h1, map_one]
        rfl
      map_mul' := fun τ₁ τ₂ => by
        ext σ x
        have hm : conjAut σ (τ₁ * τ₂) = conjAut σ τ₁ * conjAut σ τ₂ := by
          ext z
          change σ.symm (τ₁ (τ₂ (σ z))) = σ.symm (τ₁ (σ (σ.symm (τ₂ (σ z)))))
          simp
        rw [hm, map_mul]
        rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro τ₁ τ₂ hEq
    suffices h1 : τ₁ * τ₂⁻¹ = 1 by exact mul_inv_eq_one.mp h1
    let τ := τ₁ * τ₂⁻¹
    have hτ : Φ τ = 1 := by
      simp [τ, map_mul, map_inv, hEq]
    let Fix : IntermediateField F E :=
      { carrier := {z : E | τ z = z}
        mul_mem' := fun {a b} ha hb => by
          dsimp only [Set.mem_setOf_eq] at ha hb ⊢
          rw [map_mul, ha, hb]
        one_mem' := by simp [Set.mem_setOf_eq]
        add_mem' := fun {a b} ha hb => by
          dsimp only [Set.mem_setOf_eq] at ha hb ⊢
          rw [map_add, ha, hb]
        zero_mem' := by simp [Set.mem_setOf_eq]
        algebraMap_mem' := fun r => by
          change τ (algebraMap F E r) = algebraMap F E r
          rw [IsScalarTower.algebraMap_apply F K E r, τ.commutes]
        inv_mem' := fun {a} ha => by
          dsimp only [Set.mem_setOf_eq] at ha ⊢
          rw [map_inv₀, ha] }
    have hnc_le : IntermediateField.normalClosure F L E ≤ Fix := by
      rw [normalClosure_le_iff]
      intro f
      rintro _ ⟨x, rfl⟩
      change τ (f x) = f x
      -- Lift f : L →ₐ[F] E to σ : E ≃ₐ[F] E via L' = range(L → E)
      let L' : IntermediateField F E := (IsScalarTower.toAlgHom F L E).fieldRange
      let eL : L ≃ₐ[F] L' := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F L E)
      let f' : L' →ₐ[F] E := f.comp eL.symm.toAlgHom
      let σ : E ≃ₐ[F] E := AlgEquiv.ofBijective (f'.liftNormal E)
        ((Normal.toIsAlgebraic (F := F) (K := E)).algHom_bijective (f'.liftNormal E))
      have hσx : σ (algebraMap L E x) = f x := by
        have h1 : f'.liftNormal E (eL x : E) = f' (eL x) := f'.liftNormal_commutes E (eL x)
        have h2 : (eL x : E) = algebraMap L E x := rfl
        have h3 : f' (eL x) = f x := by simp [f']
        simpa [σ, h2, h3] using h1
      have hres1 : res (conjAut σ τ) = 1 := congrFun hτ σ
      have hcomm := AlgEquiv.restrictNormal_commutes (conjAut σ τ) L x
      have hval : (conjAut σ τ) (algebraMap L E x) = algebraMap L E x := by
        have hrx : (conjAut σ τ).restrictNormal L x = x := by
          change (res (conjAut σ τ)) x = x
          rw [hres1]; rfl
        exact hcomm.symm.trans (congrArg (algebraMap L E) hrx)
      have hσ := congrArg σ hval
      simpa [conjAut, hσx] using hσ
    ext z
    have hz : z ∈ Fix := hnc_le (hnc_top ▸ trivial)
    exact hz
  -- Step 6: Lagrange + dvd_prime_pow on Nat.card
  haveI : Finite (E ≃ₐ[F] E) := Finite.of_fintype _
  haveI : Finite (L ≃ₐ[K] L) := Finite.of_fintype _
  haveI : Finite (E ≃ₐ[K] E) := Finite.of_fintype _
  have hcard_L : Nat.card (L ≃ₐ[K] L) = p ^ b := by
    rw [Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L, hKL_fin]
  have hdvd : Nat.card (E ≃ₐ[K] E) ∣ Nat.card ((E ≃ₐ[F] E) → (L ≃ₐ[K] L)) := by
    have h1 : Nat.card (E ≃ₐ[K] E) = Nat.card Φ.range :=
      Nat.card_congr (Equiv.ofBijective (fun x => ⟨Φ x, x, rfl⟩)
        ⟨fun _ _ h => hΦ_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩)
    rw [h1]
    exact Subgroup.card_subgroup_dvd_card Φ.range
  have hcard_cod : Nat.card ((E ≃ₐ[F] E) → (L ≃ₐ[K] L)) = p ^ (b * Nat.card (E ≃ₐ[F] E)) := by
    rw [Nat.card_fun, hcard_L, ← pow_mul]
  rw [hcard_cod] at hdvd
  obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hKE_fin : Module.finrank K E = p ^ c := by
    rw [← IsGalois.card_aut_eq_finrank K E, ← Nat.card_eq_fintype_card, hc]
  have hFE_fin : Module.finrank F E = p ^ (a + c) := by
    rw [← Module.finrank_mul_finrank F K E, hFK_fin, hKE_fin, pow_add]
  refine ⟨a + c, ?_⟩
  rw [← Module.finrank_eq_rank, hFE_fin]
  norm_cast

/--
Let $p$ be a prime and let $F$ be a field.
Let $K$ be a finite Galois extension of $F$ whose Galois group is a $p$-group (i.e., the degree
$[K : F]$ is a power of $p$). Such an extension is called a \emph{$p$-extension} (note that
$p$-extensions are Galois by definition). Let $L$ be a $p$-extension of $K$. Prove that the
Galois closure of $L$ over $F$ is a $p$-extension of $F$.
-/
theorem normalClosure_isPExtension_of_isPExtension (F E : Type) [Field F] [Field E]
    [Algebra F E] (L : IntermediateField F E) (K : IntermediateField F L) (p : ℕ) (hp : p.Prime)
    [IsPExtension F K p] [IsGalois K L] [IsPExtension K L p]
    (h_normalClosure : IsNormalClosure F L E) : IsPExtension F E p :=
  pExt_core F K L E p hp h_normalClosure
