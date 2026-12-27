import Mathlib

/--
A finite group cannot be isomorphic to a proper subgroup of itself.
-/
theorem not_mulEquiv_subgroup_of_finite {G : Type} [Fintype G][Group G] (H : Subgroup G)
    (h1 : H < ⊤) : Nonempty (G ≃* H) → False:= by
  intro ⟨e⟩
  haveI : Fintype H := Fintype.ofFinite H
  have hcard : Fintype.card H = Fintype.card G := by
    simpa [Fintype.card_congr e.toEquiv]
  have hbij : Function.Bijective (Subtype.val : H → G) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨Subtype.val_injective, hcard⟩
  have htop : H = ⊤ := by
    ext x
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨y, hy⟩ := hbij.2 x
    rw [← hy]
    exact y.2
  exact h1.ne htop
