import Mathlib

/--
Show that if $(a * b)^{2}=a^{2} * b^{2}$ for $a$ and $b$ in a group $G$, then $a * b=b * a$.
-/
theorem mul_comm_of_relation {G : Type*} [Group G] (a b : G) (h : (a * b) ^ 2 = a ^ 2 * b ^ 2) :
    a * b = b * a := by
  have h2 : (a * b) * (a * b) = (a * a) * (b * b) := by simpa [pow_two] using h
  have h3 : b * a = a * b := by
    calc b * a = a⁻¹ * ((a * b) * (a * b)) * b⁻¹ := by group
    _ = a⁻¹ * ((a * a) * (b * b)) * b⁻¹ := by rw [h2]
    _ = a * b := by group
  exact h3.symm
