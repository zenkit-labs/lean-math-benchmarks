import Mathlib

/--
If $N \triangleleft G$, let $B(N)=\{x \in G \mid x a=a x$ for all $a \in N\}$.
Prove that $B(N) \triangleleft G$.
-/
theorem centralizer_normal (G : Type) [Group G] (N : Subgroup G) [nh : N.Normal] :
    (Subgroup.centralizer (N : Set G)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  intro a ha
  have hb : g⁻¹ * a * g ∈ N := nh.conj_mem' a ha g
  have h := hx _ hb
  calc
    a * (g * x * g⁻¹) = g * ((g⁻¹ * a * g) * x) * g⁻¹ := by group
    _ = g * (x * (g⁻¹ * a * g)) * g⁻¹ := by rw [h]
    _ = (g * x * g⁻¹) * a := by group
