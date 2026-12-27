import Mathlib

/--
Let $\phi: G \rightarrow G^{\prime}$ be a group homomorphism. Show that $ab\in \operatorname{Ker}\phi$ if and only if $ba\in \operatorname{Ker}\phi$.
-/
theorem mul_mem_ker_comm {G G' : Type*} [Group G] [Group G'] (f : G →* G') {a b : G} :
    (a * b ∈ f.ker)  ↔ (b * a ∈ f.ker) := by
  simp only [MonoidHom.mem_ker, map_mul]
  constructor
  · intro h
    rw [eq_inv_of_mul_eq_one_right h, inv_mul_cancel]
  · intro h
    rw [eq_inv_of_mul_eq_one_right h, inv_mul_cancel]
