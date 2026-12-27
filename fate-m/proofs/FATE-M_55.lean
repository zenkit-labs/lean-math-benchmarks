import Mathlib

/--
Show that a group with no proper nontrivial subgroups is cyclic.
-/
theorem isCyclic_of_subgroup_eq_bot_or_top {G : Type*} [Group G]
    (h : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) : IsCyclic G := by
  by_cases hG : ∀ g : G, g = 1
  · refine ⟨1, ?_⟩
    intro x
    refine ⟨0, ?_⟩
    simp [hG x]
  · push_neg at hG
    obtain ⟨g, hg⟩ := hG
    rcases h (Subgroup.zpowers g) with hb | ht
    · exfalso
      have hmem : g ∈ Subgroup.zpowers g := Subgroup.mem_zpowers g
      rw [hb] at hmem
      exact hg (Subgroup.mem_bot.mp hmem)
    · refine ⟨g, ?_⟩
      intro x
      have hx : x ∈ Subgroup.zpowers g := by
        rw [ht]
        exact Subgroup.mem_top x
      rwa [Subgroup.mem_zpowers_iff] at hx