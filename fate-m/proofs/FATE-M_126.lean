import Mathlib

/--
Suppose $N \triangleleft G, N \cap[G, G]=\{1\}$. Then $N \leqslant Z(G)$.
-/
theorem le_center_of_inf_commutator_eq_bot {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal]
    (h : N ⊓ (commutator G) = ⊥) : N ≤ Subgroup.center G := by
  intro n hn
  rw [Subgroup.mem_center_iff]
  intro g
  have hNmem : ⁅n, g⁆ ∈ N := by
    have hconj : g * n⁻¹ * g⁻¹ ∈ N := hN.conj_mem n⁻¹ (N.inv_mem hn) g
    simpa [commutatorElement, mul_assoc] using N.mul_mem hn hconj
  have hcomm : ⁅n, g⁆ ∈ commutator G := by
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (show n ∈ (⊤ : Subgroup G) from trivial)
      (show g ∈ (⊤ : Subgroup G) from trivial)
  have hbot : ⁅n, g⁆ ∈ (⊥ : Subgroup G) := by
    have hm : ⁅n, g⁆ ∈ N ⊓ commutator G := ⟨hNmem, hcomm⟩
    simpa [h] using hm
  have hcomm_one : ⁅n, g⁆ = 1 := by simpa using hbot
  have hcomm' : n * g * n⁻¹ * g⁻¹ = 1 := by
    simpa [commutatorElement] using hcomm_one
  have h1 : n * g * n⁻¹ = g := by
    have := congrArg (fun x => x * g) hcomm'
    simpa [mul_assoc] using this
  have h2 : n * g = g * n := by
    have := congrArg (fun x => x * n) h1
    simpa [mul_assoc] using this
  exact h2.symm
