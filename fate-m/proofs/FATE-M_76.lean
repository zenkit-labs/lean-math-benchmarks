import Mathlib

open Pointwise

/--
If $H$ is a subgroup of $G$ and two cosets of $H$ share an element, then these two cosets are equal.
-/
theorem cosets_eq_of_inter_ne_empty {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    (a • (H : Set G)) ∩ (b • (H : Set G)) ≠ ∅ →
    QuotientGroup.mk (s := H) a = QuotientGroup.mk (s := H) b  := by
  intro hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  rw [Set.mem_inter_iff] at hx
  rw [Set.mem_smul_set] at hx
  obtain ⟨h1, hh1, hx1⟩ := hx.1
  obtain ⟨h2, hh2, hx2⟩ := hx.2
  have heq : b * h2 = a * h1 := by
    change b • h2 = a • h1
    exact hx2.trans hx1.symm
  have hmem : a⁻¹ * b ∈ H := by
    have hcalc : a⁻¹ * b = h1 * h2⁻¹ := by
      have := congrArg (fun y => a⁻¹ * y * h2⁻¹) heq
      simpa [mul_assoc] using this
    rw [hcalc]
    exact H.mul_mem hh1 (H.inv_mem hh2)
  rw [QuotientGroup.eq]
  exact hmem
