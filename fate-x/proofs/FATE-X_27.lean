import Mathlib

private lemma galois_tower_finish {p : ℕ} (hp : p.Prime)
    {K : Type} [Field K] {ζ : K} (h : IsPrimitiveRoot ζ (p ^ 2))
    {L : Type} [Field L] [Algebra K L]
    {FL : Type} [Field FL] [Algebra K FL] [Algebra L FL] [IsScalarTower K L FL]
    {a : K} {α : L} {β' : FL}
    (ha_ne : a ≠ 0)
    (hirr_α : Irreducible (Polynomial.X ^ p - Polynomial.C α))
    (hβ'p : β' ^ p = algebraMap L FL α)
    (hβ'p2 : β' ^ (p ^ 2) = algebraMap K FL a)
    (htop_K : Algebra.adjoin K ({β'} : Set FL) = ⊤) :
    IsGalois K FL ∧ IsGalois L FL ∧ Module.rank L FL = p := by
  have hβ'_ne : β' ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero 2 hp.ne_zero)] at hβ'p2
    exact ha_ne ((algebraMap K FL).injective (by rw [← hβ'p2, map_zero]))
  have hsep : (Polynomial.X ^ (p ^ 2) - Polynomial.C a).Separable := by
    rw [← Polynomial.separable_map (algebraMap K FL), Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X,
      X_pow_sub_C_eq_prod (h.map_of_injective (algebraMap K FL).injective) (pow_pos hp.pos 2) hβ'p2,
      Polynomial.separable_prod_X_sub_C_iff']
    exact (h.map_of_injective (algebraMap K FL).injective).injOn_pow_mul hβ'_ne
  haveI hsplit_KF : Polynomial.IsSplittingField K FL (Polynomial.X ^ (p ^ 2) - Polynomial.C a) := by
    constructor
    · rw [← Polynomial.splits_id_iff_splits, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (h.map_of_injective (algebraMap K FL).injective) hβ'p2
    · rw [eq_top_iff, ← htop_K]
      apply Algebra.adjoin_le
      rw [Set.singleton_subset_iff]
      apply Algebra.subset_adjoin
      rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero (pow_pos hp.pos 2) a)]
      simp [hβ'p2]
  have hGal_KF : IsGalois K FL := IsGalois.of_separable_splitting_field hsep
  have hGal_LF : IsGalois L FL := IsGalois.tower_top_of_isGalois K L FL
  have hβ'_int_L : IsIntegral L β' := by
    refine ⟨Polynomial.X ^ p - Polynomial.C α, Polynomial.monic_X_pow_sub_C α hp.ne_zero, ?_⟩
    simp [hβ'p]
  have hmin_L : minpoly L β' = Polynomial.X ^ p - Polynomial.C α := by
    refine (minpoly.eq_of_irreducible_of_monic hirr_α ?_ (Polynomial.monic_X_pow_sub_C α hp.ne_zero)).symm
    simp [hβ'p]
  have htop_L : IntermediateField.adjoin L ({β'} : Set FL) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K ({β'} : Set FL) := by
      rw [htop_K]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact IntermediateField.mem_adjoin_simple_self L β'
    · intro r
      rw [IsScalarTower.algebraMap_apply K L FL r]
      exact IntermediateField.algebraMap_mem _ (algebraMap K L r)
    · intro _ _ _ _ ha1 hb1
      exact add_mem ha1 hb1
    · intro _ _ _ _ ha1 hb1
      exact mul_mem ha1 hb1
  have hfinrank_LF : Module.finrank L FL = p := by
    let e := (IntermediateField.equivOfEq htop_L).trans IntermediateField.topEquiv
    let pb : PowerBasis L FL := (IntermediateField.adjoin.powerBasis hβ'_int_L).map e
    rw [pb.finrank]
    have hdim : pb.dim = (minpoly L β').natDegree := by
      simp [pb, IntermediateField.adjoin.powerBasis_dim]
    rw [hdim, hmin_L, Polynomial.natDegree_X_pow_sub_C]
  have hrank_LF : Module.rank L FL = p := by
    haveI : FiniteDimensional K FL :=
      Polynomial.IsSplittingField.finiteDimensional FL (Polynomial.X ^ (p ^ 2) - Polynomial.C a)
    haveI : FiniteDimensional L FL := Module.Finite.of_restrictScalars_finite K L FL
    rw [← Module.finrank_eq_rank, hfinrank_LF]
  exact ⟨hGal_KF, hGal_LF, hrank_LF⟩

/--
Let $p$ be a prime number. Let $K/\mathbb{Q}$ be a finite extension, such that the $p^{2}$th root of unity is contained in $K$.
Let $L/K$ be a Galois extension of degree $p$, show that there exists a Galois extension $L'/L$ of degree $p$,
such that the extension $L'/K$ is Galois.
-/
theorem isGalois_and_rank_eq_of_isPrimitiveRoot_sq (p : ℕ) (hp : p.Prime) {K : Type} [Field K]
    [NumberField K] {ζ : K} (h : IsPrimitiveRoot ζ (p^2))
    {L : IntermediateField K (AlgebraicClosure K)} [IsGalois K L]
    (hdeg : Module.rank K L = p) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra K L')
    (_ : Algebra L L') (_ : IsScalarTower K L L'),
    IsGalois K L' ∧ IsGalois L L' ∧ Module.rank L L' = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : FiniteDimensional K L := FiniteDimensional.of_rank_eq_nat hdeg
  have hfinrank : Module.finrank K L = p := Module.finrank_eq_of_rank_eq hdeg
  have hcard : Nat.card (L ≃ₐ[K] L) = p := by
    rw [Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfinrank]
  haveI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
  have hζp : IsPrimitiveRoot (ζ ^ p) p := h.pow (pow_pos hp.pos 2) (sq p)
  have hK : (primitiveRoots (Module.finrank K L) K).Nonempty := by
    refine ⟨ζ ^ p, ?_⟩
    rw [hfinrank, mem_primitiveRoots hp.pos]
    exact hζp
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic K L hK
  have ha' : α ^ p = algebraMap K L a := by
    rw [← hfinrank]
    exact ha.symm
  have hirr_a : Irreducible (Polynomial.X ^ p - Polynomial.C a) := by
    simpa [hfinrank] using irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha.symm hα
  have ha_not_pow : ∀ b : K, b ^ p ≠ a :=
    pow_ne_of_irreducible_X_pow_sub_C hirr_a dvd_rfl hp.ne_one
  have hα_int : IsIntegral K α := IsIntegral.of_finite K α
  have hmin : minpoly K α = Polynomial.X ^ p - Polynomial.C a := by
    refine (minpoly.eq_of_irreducible_of_monic hirr_a ?_ (Polynomial.monic_X_pow_sub_C a hp.ne_zero)).symm
    simp [ha']
  have hnorm_α : Algebra.norm K α = (-1) ^ p * (-a) := by
    let e := (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
    let pb : PowerBasis K L := (IntermediateField.adjoin.powerBasis hα_int).map e
    have hpb_gen : pb.gen = α := by
      simp [pb, e]
    have hpb_dim : pb.dim = p := by
      rw [← pb.finrank, hfinrank]
    rw [← hpb_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hpb_gen, hpb_dim, hmin]
    simp [hp.ne_zero.symm]
  have hα_not_pow : ∀ b : L, b ^ p ≠ α := by
    intro b hb
    have hnb : (Algebra.norm K b) ^ p = (-1) ^ p * (-a) := by
      rw [← map_pow, hb, hnorm_α]
    by_cases hp2 : p = 2
    · subst hp2
      have hζ2_ne : ζ ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      have hζ2_sq : (ζ ^ 2) ^ 2 = 1 := by
        rw [← pow_mul]
        exact h.pow_eq_one
      have hζ2_eq : ζ ^ 2 = -1 := by
        rcases sq_eq_one_iff.mp hζ2_sq with h1 | h1
        · exact absurd h1 hζ2_ne
        · exact h1
      have hpow : (ζ * Algebra.norm K b) ^ 2 = a := by
        rw [mul_pow, hζ2_eq, hnb]
        ring
      exact ha_not_pow (ζ * Algebra.norm K b) hpow
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      have hneg : (-1 : K) ^ p = -1 := hodd.neg_one_pow
      rw [hneg] at hnb
      have hpow : (Algebra.norm K b) ^ p = a := by
        simpa using hnb
      exact ha_not_pow (Algebra.norm K b) hpow
  have hirr_α : Irreducible (Polynomial.X ^ p - Polynomial.C α) :=
    X_pow_sub_C_irreducible_of_prime hp hα_not_pow
  have hdeg_f : (Polynomial.X ^ p - Polynomial.C (α : AlgebraicClosure K)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hp.pos]
    exact_mod_cast hp.ne_zero
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root _ hdeg_f
  have hβp_E : β ^ p = (α : AlgebraicClosure K) := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hβ_root
  let F : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {β}
  have hβF : β ∈ F := IntermediateField.mem_adjoin_simple_self K β
  have hαF : (α : AlgebraicClosure K) ∈ F := by
    rw [← hβp_E]
    exact pow_mem hβF p
  have hle : L ≤ F := by
    intro x hx
    let y : L := ⟨x, hx⟩
    have hy : y ∈ Algebra.adjoin K ({α} : Set L) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_integral hα_int, hα]
      trivial
    suffices (y : AlgebraicClosure K) ∈ F by exact this
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hαF
    · intro r
      exact F.algebraMap_mem r
    · intro u v _ _ hu hv
      exact F.add_mem hu hv
    · intro u v _ _ hu hv
      exact F.mul_mem hu hv
  let FL : IntermediateField L (AlgebraicClosure K) := IntermediateField.extendScalars hle
  let β' : FL := ⟨β, hβF⟩
  have hβ'p : β' ^ p = algebraMap L FL α := by
    apply Subtype.ext
    exact hβp_E
  have hβ'p2 : β' ^ (p ^ 2) = algebraMap K FL a := by
    rw [sq, pow_mul, hβ'p, ← map_pow, ha', ← IsScalarTower.algebraMap_apply K L FL]
  have ha_ne : a ≠ 0 := ne_zero_of_irreducible_X_pow_sub_C' hp.ne_one hirr_a
  have hβ_int_E : IsIntegral K β := by
    refine ⟨Polynomial.X ^ (p ^ 2) - Polynomial.C a,
      Polynomial.monic_X_pow_sub_C a (pow_ne_zero 2 hp.ne_zero), ?_⟩
    have hE : β ^ (p ^ 2) = algebraMap K (AlgebraicClosure K) a := by
      simpa using congrArg Subtype.val hβ'p2
    simp [hE]
  have htop_K : Algebra.adjoin K ({β'} : Set FL) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxE : (x : AlgebraicClosure K) ∈ Algebra.adjoin K ({β} : Set (AlgebraicClosure K)) := by
      have hxF : (x : AlgebraicClosure K) ∈ F.toSubalgebra := x.2
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_integral hβ_int_E] at hxF
    have hsub : Algebra.adjoin K ({β} : Set (AlgebraicClosure K)) ≤ F.toSubalgebra := by
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_integral hβ_int_E]
    suffices ∀ z (hz : z ∈ Algebra.adjoin K ({β} : Set (AlgebraicClosure K))),
        (⟨z, hsub hz⟩ : FL) ∈ Algebra.adjoin K ({β'} : Set FL) by
      exact this x.1 hxE
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact Algebra.subset_adjoin (Set.mem_singleton β')
    · intro r
      have h1 : (⟨algebraMap K (AlgebraicClosure K) r, hsub (algebraMap_mem _ r)⟩ : FL) =
          algebraMap K FL r := rfl
      exact h1 ▸ algebraMap_mem _ r
    · intro u v hu hv ihu ihv
      have h1 : (⟨u + v, hsub (Subalgebra.add_mem _ hu hv)⟩ : FL) =
          ⟨u, hsub hu⟩ + ⟨v, hsub hv⟩ := rfl
      exact h1 ▸ Subalgebra.add_mem _ ihu ihv
    · intro u v hu hv ihu ihv
      have h1 : (⟨u * v, hsub (Subalgebra.mul_mem _ hu hv)⟩ : FL) =
          ⟨u, hsub hu⟩ * ⟨v, hsub hv⟩ := rfl
      exact h1 ▸ Subalgebra.mul_mem _ ihu ihv
  exact ⟨FL, inferInstance, inferInstance, inferInstance, inferInstance,
    galois_tower_finish hp h ha_ne hirr_α hβ'p hβ'p2 htop_K⟩
