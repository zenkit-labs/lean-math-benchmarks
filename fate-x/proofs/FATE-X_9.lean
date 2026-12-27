import Mathlib

/--
Let $G$ be a finite group and let $\mathrm{Syl}_p(G)$ denote its set of Sylow $p$-subgroups.
	Suppose that $S$ and $T$ are distinct members of
	$\mathrm{Syl}_p(G)$ chosen so that $\#(S \cap T)$ is maximal
among all such intersections. Prove that the normalizer $N_G(S \cap  T)$ does not admit normal
Sylow $p$-subgroup.-/
theorem sylow_subgroup_not_normal_of_maximal_intersection (G : Type) [Finite G] [Group G]
    (p : ℕ) [Fact (Nat.Prime p)] (S T : Sylow p G) (h_ne : S ≠ T)
    (h_maximal : ∀ (S' T' : Sylow p G), S' ≠ T' →
    ((S' : Set G) ⊓ T').ncard ≤ ((S : Set G) ⊓ T).ncard) :
    ∀ (P : Sylow p ((S : Subgroup G) ⊓ T).normalizer), ¬ P.Normal := by
  intro P hP
  let D : Subgroup G := (S : Subgroup G) ⊓ T
  let N : Subgroup G := D.normalizer
  have hD_le_N : D ≤ N := Subgroup.le_normalizer
  -- Helper: if A and B are distinct Sylow p-subgroups, then A ⊓ B < A ⊓ (A ⊓ B).normalizer
  have h_strict : ∀ (A B : Sylow p G), A ≠ B →
      (A : Subgroup G) ⊓ B < (A : Subgroup G) ⊓ ((A : Subgroup G) ⊓ B).normalizer := by
    intro A B hAB
    let H : Subgroup G := (A : Subgroup G) ⊓ B
    have hH_le_A : H ≤ (A : Subgroup G) := inf_le_left
    have hH_lt_A : H < (A : Subgroup G) := by
      refine lt_of_le_of_ne hH_le_A ?_
      intro heq
      have hAleB : (A : Subgroup G) ≤ (B : Subgroup G) := by
        rw [← heq]
        exact inf_le_right
      have heq' : (B : Subgroup G) = (A : Subgroup G) := A.is_maximal' B.isPGroup' hAleB
      apply hAB
      exact SetLike.ext (fun x => by change x ∈ (A : Subgroup G) ↔ x ∈ (B : Subgroup G); rw [heq'])
    have hHA_lt_top : H.subgroupOf (A : Subgroup G) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply ne_of_lt hH_lt_A
      apply le_antisymm hH_le_A
      intro x hxA
      have : (⟨x, hxA⟩ : (A : Subgroup G)) ∈ H.subgroupOf (A : Subgroup G) := by
        rw [htop]
        trivial
      exact this
    haveI : Group.IsNilpotent (A : Subgroup G) := A.isPGroup'.isNilpotent
    have hnc : NormalizerCondition (A : Subgroup G) := normalizerCondition_of_isNilpotent
    have hlt_norm := hnc (H.subgroupOf (A : Subgroup G)) hHA_lt_top
    obtain ⟨⟨a, haA⟩, ha_norm, ha_not⟩ := SetLike.exists_of_lt hlt_norm
    refine lt_of_le_of_ne (le_inf hH_le_A Subgroup.le_normalizer) ?_
    intro heq
    apply ha_not
    change a ∈ (A : Subgroup G) ⊓ B
    rw [heq]
    refine ⟨haA, ?_⟩
    change a ∈ ((A : Subgroup G) ⊓ B).normalizer
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · intro hgH
      have hgA : g ∈ (A : Subgroup G) := hH_le_A hgH
      have hmem := (Subgroup.mem_normalizer_iff.mp ha_norm) ⟨g, hgA⟩
      have h1 : (⟨a, haA⟩ : (A : Subgroup G)) * ⟨g, hgA⟩ * ⟨a, haA⟩⁻¹ ∈ H.subgroupOf (A : Subgroup G) :=
        hmem.mp hgH
      exact h1
    · intro hgH
      have hgA : g ∈ (A : Subgroup G) := by
        have h1 : a * g * a⁻¹ ∈ (A : Subgroup G) := hH_le_A hgH
        have h2 : a⁻¹ * (a * g * a⁻¹) * a ∈ (A : Subgroup G) :=
          (A : Subgroup G).mul_mem ((A : Subgroup G).mul_mem ((A : Subgroup G).inv_mem haA) h1) haA
        simpa [mul_assoc] using h2
      have hmem := (Subgroup.mem_normalizer_iff.mp ha_norm) ⟨g, hgA⟩
      exact hmem.mpr hgH
  have hD_lt_SN : D < (S : Subgroup G) ⊓ N := h_strict S T h_ne
  have hD_lt_TN : D < (T : Subgroup G) ⊓ N := by
    have h := h_strict T S h_ne.symm
    simpa [D, N, inf_comm] using h
  -- Both (S ⊓ N).subgroupOf N and (T ⊓ N).subgroupOf N are p-subgroups of N
  have hSN_pgroup : IsPGroup p (((S : Subgroup G) ⊓ N).subgroupOf N) := by
    refine IsPGroup.of_injective S.isPGroup'
      ((N.subtype.comp (((S : Subgroup G) ⊓ N).subgroupOf N).subtype).codRestrict (S : Subgroup G)
        (fun x => x.2.1))
      (fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun z : (S : Subgroup G) => (z : G)) hab)))
  have hTN_pgroup : IsPGroup p (((T : Subgroup G) ⊓ N).subgroupOf N) := by
    refine IsPGroup.of_injective T.isPGroup'
      ((N.subtype.comp (((T : Subgroup G) ⊓ N).subgroupOf N).subtype).codRestrict (T : Subgroup G)
        (fun x => x.2.1))
      (fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun z : (T : Subgroup G) => (z : G)) hab)))
  -- Since P is normal in N, P is the unique Sylow p-subgroup of N
  haveI : Unique (Sylow p N) := P.unique_of_normal hP
  obtain ⟨Q₁, hQ₁⟩ := hSN_pgroup.exists_le_sylow
  obtain ⟨Q₂, hQ₂⟩ := hTN_pgroup.exists_le_sylow
  have hSN_le_P : ((S : Subgroup G) ⊓ N).subgroupOf N ≤ P := by
    rwa [Subsingleton.elim Q₁ P] at hQ₁
  have hTN_le_P : ((T : Subgroup G) ⊓ N).subgroupOf N ≤ P := by
    rwa [Subsingleton.elim Q₂ P] at hQ₂
  -- Push P to a p-subgroup of G
  let PG : Subgroup G := (P : Subgroup N).map N.subtype
  have hPG_pgroup : IsPGroup p PG := P.isPGroup'.map N.subtype
  obtain ⟨U, hU⟩ := hPG_pgroup.exists_le_sylow
  have hSN_le_U : (S : Subgroup G) ⊓ N ≤ U := by
    intro x hx
    apply hU
    exact ⟨⟨x, hx.2⟩, hSN_le_P hx, rfl⟩
  have hTN_le_U : (T : Subgroup G) ⊓ N ≤ U := by
    intro x hx
    apply hU
    exact ⟨⟨x, hx.2⟩, hTN_le_P hx, rfl⟩
  by_cases hUS : U = S
  · -- Then U ≠ T, so T ⊓ U strictly contains D = S ⊓ T
    have hUT : T ≠ U := by
      rw [hUS]
      exact h_ne.symm
    have h_sub : ((S : Set G) ⊓ T) ⊂ ((T : Set G) ⊓ U) := by
      have h1 : D < (T : Subgroup G) ⊓ U := lt_of_lt_of_le hD_lt_TN (le_inf inf_le_left hTN_le_U)
      exact SetLike.coe_ssubset_coe.mpr h1
    have h_lt := Set.ncard_lt_ncard h_sub (Set.toFinite _)
    have h_le := h_maximal T U hUT
    omega
  · -- U ≠ S, so S ⊓ U strictly contains D = S ⊓ T
    have hSU : S ≠ U := fun h => hUS h.symm
    have h_sub : ((S : Set G) ⊓ T) ⊂ ((S : Set G) ⊓ U) := by
      have h1 : D < (S : Subgroup G) ⊓ U := lt_of_lt_of_le hD_lt_SN (le_inf inf_le_left hSN_le_U)
      exact SetLike.coe_ssubset_coe.mpr h1
    have h_lt := Set.ncard_lt_ncard h_sub (Set.toFinite _)
    have h_le := h_maximal S U hSU
    omega
