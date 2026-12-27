import Mathlib

/--
Prove that if $H$ is a subgroup of $G$ then $\langle H\rangle=H$.
-/
theorem Subgroup.closure_eq_self {G : Type*} [Group G] (H : Subgroup G) :
    Subgroup.closure H.carrier = H := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    exact subset_rfl
  · exact Subgroup.subset_closure
