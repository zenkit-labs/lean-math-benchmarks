import Mathlib

/--
If $a$ and $b$ are positive integers with $(a, b)=1$, and if $a b$ is a square,
prove that both $a$ and $b$ are squares.
-/
theorem isSquare_of_mul_isSquare_of_isCoprime {a b : ℤ} (hab : IsCoprime a b)
    (pos : a > 0 ∧ b > 0) (hn : IsSquare (a * b)) : IsSquare a ∧ IsSquare b := by
  obtain ⟨c, hc⟩ := hn
  have hsq : a * b = c ^ 2 := by simpa [pow_two] using hc
  have aux : ∀ {x y : ℤ}, IsCoprime x y → 0 < x → x * y = c ^ 2 → IsSquare x := by
    intro x y hxy hx hmul
    obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hxy hmul
    rcases Int.associated_iff.mp hd with h1 | h1
    · exact ⟨d, by linarith [sq d]⟩
    · nlinarith [sq_nonneg d]
  exact ⟨aux hab pos.1 hsq, aux hab.symm pos.2 (by rw [mul_comm, hsq])⟩
