import Mathlib

/--
If $a^{2}=0$ in $R$, show that $a x+x a$ commutes with $a$.
-/
theorem commute_of_pow_two_zero (R : Type) [Ring R] (a : R) (h : a ^ 2 = 0) :
    ∀ x : R, Commute (a * x + x * a) a := by
  intro x
  rw [Commute, SemiconjBy]
  have haa : a * a = 0 := by simpa [pow_two] using h
  calc
    (a * x + x * a) * a = a * x * a + x * (a * a) := by
      simp [add_mul, mul_assoc]
    _ = a * x * a := by simp [haa]
    _ = a * (a * x + x * a) := by
      rw [mul_add, ← mul_assoc, haa, zero_mul, zero_add, mul_assoc]
