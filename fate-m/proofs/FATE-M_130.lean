import Mathlib

/--
Let $G$ be a group, and $A$ is a subgroup of $G$. Show that $Z(G) \leq N_{G}(A)$.
-/
theorem subgroup_center_le_normalizer {G : Type*} [Group G] (A : Subgroup G) :
    (Subgroup.center G) ≤ (Subgroup.normalizer A) := by
  intro h hh n
  have hcomm : h * n = n * h := (Subgroup.mem_center_iff.mp hh n).symm
  suffices h * n * h⁻¹ = n by rw [this]
  calc
    h * n * h⁻¹ = n * h * h⁻¹ := by rw [hcomm]
    _ = n := by group
