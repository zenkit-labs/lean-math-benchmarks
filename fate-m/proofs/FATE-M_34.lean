import Mathlib

/--
Prove that $C_{G}(A)=\left\{g \in G \mid g^{-1} a g=a\right.$ for all $\left.a \in A\right\}$.
-/
theorem Subgroup.centralizer_eq {G : Type*} {A : Set G} [Group G] :
    Subgroup.centralizer A = {g : G | ∀ a ∈ A, g⁻¹ * a * g = a} := by
  ext g
  simp only [Set.mem_setOf_eq, Subgroup.mem_centralizer_iff]
  constructor
  · intro h a ha
    have h' := h a ha
    calc
      g⁻¹ * a * g = g⁻¹ * (a * g) := by group
      _ = g⁻¹ * (g * a) := by rw [h']
      _ = a := by group
  · intro h a ha
    have h' := h a ha
    symm
    calc
      g * a = g * (g⁻¹ * a * g) := by rw [h']
      _ = a * g := by group