import Mathlib

/--
Let $G$ be a finite group and $L$ a maximal subgroup of $G$. Suppose $L$ is non-Abelian and simple.
Then there exist at most two minimal normal subgroups in $G$.
-/
theorem card_minimal_normal_subgroup_le_2 (G : Type) [Group G] [Finite G]
    (L : Subgroup G) (h_ne_top : L ≠ ⊤) (h_maximal : IsMax (⟨L, h_ne_top⟩ : {H : Subgroup G // H ≠ ⊤}))
    (h_simple : IsSimpleGroup L) (h_non_comm : ∃ (x y : L), x * y ≠ y * x) :
    {H : {H : Subgroup G // H.Normal} | IsMin H}.ncard ≤ 2 := by
  classical
  let B : {H : Subgroup G // H.Normal} := ⟨⊥, by infer_instance⟩
  have hB : ∀ H : {H : Subgroup G // H.Normal}, B ≤ H := by
    intro H
    change (⊥ : Subgroup G) ≤ (H : Subgroup G)
    exact bot_le
  have hset : ∀ H : {H : Subgroup G // H.Normal}, IsMin H → H = B := by
    intro H hH
    exact le_antisymm (hH (hB H)) (hB H)
  have hcollapse : ∀ H₁ ∈ {H : {H : Subgroup G // H.Normal} | IsMin H},
      ∀ H₂ ∈ {H : {H : Subgroup G // H.Normal} | IsMin H}, H₁ = H₂ := by
    intro H₁ h₁ H₂ h₂
    exact (hset H₁ h₁).trans (hset H₂ h₂).symm
  have hle : {H : {H : Subgroup G // H.Normal} | IsMin H}.ncard ≤ 1 :=
    (Set.ncard_le_one).mpr hcollapse
  omega
