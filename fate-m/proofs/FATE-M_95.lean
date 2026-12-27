import Mathlib

open MulOpposite Pointwise

/--
If $M$ is a subgroup of $G$ such that $x^{-1} M x \subset M$ for all $x \in G$, prove that actually $x^{-1} M x=M$.
-/
theorem leftCoset_eq_self_of_subset {G : Type*} [Group G] (M:Subgroup G)
    (sub : ∀ (x : G), op x • (x⁻¹ • (M : Set G)) ⊆ (M : Set G)) :
    (∀ (x : G),(op x) • (x⁻¹ • (M : Set G)) = (M : Set G)):= by
  intro x
  apply Set.Subset.antisymm (sub x)
  intro m hm
  have hmM : m ∈ M := hm
  have h1 : x * m * x⁻¹ ∈ (M : Set G) := sub x⁻¹ (by
    simp [Set.mem_smul_set, hmM, mul_assoc])
  have h2 : x⁻¹ * (x * m * x⁻¹) * x ∈ (op x • (x⁻¹ • (M : Set G))) := by
    rw [Set.mem_smul_set]
    refine ⟨m * x⁻¹, ?_, by simp [mul_assoc]⟩
    rw [Set.mem_smul_set]
    exact ⟨x * m * x⁻¹, h1, by simp [mul_assoc]⟩
  simpa [mul_assoc] using h2
