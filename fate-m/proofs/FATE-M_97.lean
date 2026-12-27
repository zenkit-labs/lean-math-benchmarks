import Mathlib

/--
Let $G$ be a group such that all subgroups of $G$ are normal in $G$. If $a, b \in G$,
prove that $b a=a^{j} b$ for some $j$.
-/
theorem mul_eq_pow_mul_of_normal (G : Type*) [Group G] (h : ∀ N : Subgroup G, N.Normal) :
    ∀ a b : G, ∃ j : ℤ, b * a = a ^ j * b := by
  intro a b
  have hmem : b * a * b⁻¹ ∈ Subgroup.zpowers a :=
    (h (Subgroup.zpowers a)).conj_mem a (Subgroup.mem_zpowers a) b
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨j, hj⟩ := hmem
  refine ⟨j, ?_⟩
  calc
    b * a = (b * a * b⁻¹) * b := by group
    _ = a ^ j * b := by rw [← hj]
