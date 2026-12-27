import Mathlib

/--
Give an example of $\alpha, \beta, \gamma \in S_{5}$, none of which is the identity (1),
with $\alpha \beta=\beta \alpha$ and $\alpha \gamma=\gamma \alpha$,
but with $\beta \gamma \neq \gamma \beta$.
-/
theorem equiv_not_commutative : ∃ α β γ : Equiv.Perm (Fin 5), α ≠ 1 ∧ β ≠ 1 ∧ γ ≠ 1 ∧
    α * β = β * α ∧ α * γ = γ * α ∧ β * γ ≠ γ * β := by
  refine ⟨Equiv.swap (0 : Fin 5) 1, Equiv.swap (2 : Fin 5) 3, Equiv.swap (2 : Fin 5) 4,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_arg (fun f : Equiv.Perm (Fin 5) => f 0) h
    simp [Equiv.swap_apply_def] at h0
  · intro h
    have h2 := congr_arg (fun f : Equiv.Perm (Fin 5) => f 2) h
    simp [Equiv.swap_apply_def] at h2
  · intro h
    have h2 := congr_arg (fun f : Equiv.Perm (Fin 5) => f 2) h
    simp [Equiv.swap_apply_def] at h2
  · ext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  · ext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  · intro h
    have h2 := congr_arg (fun f : Equiv.Perm (Fin 5) => f 2) h
    simp [Equiv.swap_apply_def] at h2
