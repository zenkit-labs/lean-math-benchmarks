import Mathlib

open Pointwise

/--
Show that if $H$ and $K$ are normal subgroups of a group $G$ such that $H \cap K=\{e\}$, then
$h k=k h$ for all $h \in H$ and $k \in K$.
-/
theorem mul_comm_of_normal_inf_eq_bot {G : Type*} [Group G] (N K : Subgroup G)
    [nN : N.Normal] [nK : K.Normal] (h1 : N ⊓ K = ⊥)
    {n k : G} (nin : n ∈ N) (kin : k ∈ K) : n * k = k * n := by
  have hK : n * k * n⁻¹ ∈ K := nK.conj_mem k kin n
  have hcommK : n * k * n⁻¹ * k⁻¹ ∈ K := mul_mem hK (inv_mem kin)
  have hN : k * n⁻¹ * k⁻¹ ∈ N := nN.conj_mem n⁻¹ (inv_mem nin) k
  have hcommN' : n * (k * n⁻¹ * k⁻¹) ∈ N := mul_mem nin hN
  have hcommN : n * k * n⁻¹ * k⁻¹ ∈ N := by
    rw [← mul_assoc, ← mul_assoc] at hcommN'
    exact hcommN'
  have hmem : n * k * n⁻¹ * k⁻¹ ∈ N ⊓ K := ⟨hcommN, hcommK⟩
  rw [h1] at hmem
  have heq : n * k * n⁻¹ * k⁻¹ = 1 := Subgroup.mem_bot.mp hmem
  have h2 : n * k * n⁻¹ = k := by
    calc
      n * k * n⁻¹ = n * k * n⁻¹ * 1 := (mul_one _).symm
      _ = n * k * n⁻¹ * (k⁻¹ * k) := by rw [inv_mul_cancel]
      _ = n * k * n⁻¹ * k⁻¹ * k := (mul_assoc (n * k * n⁻¹) k⁻¹ k).symm
      _ = 1 * k := by rw [heq]
      _ = k := one_mul k
  calc
    n * k = n * k * 1 := (mul_one _).symm
    _ = n * k * (n⁻¹ * n) := by rw [inv_mul_cancel]
    _ = n * k * n⁻¹ * n := (mul_assoc (n * k) n⁻¹ n).symm
    _ = k * n := by rw [h2]
