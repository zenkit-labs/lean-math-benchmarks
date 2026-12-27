import Mathlib

/--
If $R$ is a ring and $e \in R$ is such that $e^{2}=e$, show that $(x e-e x e)^{2}=0$ for every $x \in R$.
-/
theorem pow_two_zero_of_relations {R : Type*} [Ring R] (e : R) (h : e * e = e) :
    ∀ x : R, (x * e - e * x * e) ^ 2 = 0 := by
  intro x
  have h1 : x * e - e * x * e = (x - e * x) * e := by noncomm_ring
  have h2 : e * (x - e * x) = 0 := by
    rw [mul_sub, ← mul_assoc, h, sub_self]
  rw [h1, sq]
  calc
    ((x - e * x) * e) * ((x - e * x) * e)
        = (x - e * x) * (e * (x - e * x)) * e := by noncomm_ring
    _ = 0 := by rw [h2]; simp
