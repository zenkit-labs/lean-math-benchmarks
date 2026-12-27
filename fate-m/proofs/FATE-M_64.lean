import Mathlib

/--
Suppose that $G$ is a group and $g, h \in G$. Prove that $g x=h$ has a unique solution;
likewise, prove that $x g=h$ has a unique solution.
-/
theorem existUnique_inverse {G : Type*} [Group G] (g h : G) :
    ∃! x, g * x = h ∧ ∃! x, x * g = h := by
  refine ⟨g⁻¹ * h, ⟨?_, ?_⟩, ?_⟩
  · group
  · refine ⟨h * g⁻¹, ?_, ?_⟩
    · group
    · intro y hy
      calc
        y = y * (g * g⁻¹) := by group
        _ = (y * g) * g⁻¹ := by group
        _ = h * g⁻¹ := by rw [hy]
  · intro y hy
    calc
      y = g⁻¹ * (g * y) := by group
      _ = g⁻¹ * h := by rw [hy.1]
