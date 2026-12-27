import Mathlib

/- Let $R$ be a ring with $1 \neq 0$.\nFor two elements $a,b \in R$, if $1-ab$ is a unit,
then $1-ba$ is a unit. -/
theorem isUnit_one_sub_mul {R : Type} [Ring R] [Nontrivial R] {a b : R} (h : IsUnit (1 - a * b)) :
    IsUnit (1 - b * a) := by
  obtain ⟨u, hu⟩ := h
  let v : R := ↑u⁻¹
  have h1 : (1 - a * b) * v = 1 := by
    dsimp [v]
    rw [← hu]
    exact Units.mul_inv u
  have h2 : v * (1 - a * b) = 1 := by
    dsimp [v]
    rw [← hu]
    exact Units.inv_mul u
  have hv1 : v - (a * b) * v = 1 := by
    simpa [sub_mul] using h1
  have hv2 : v - v * (a * b) = 1 := by
    simpa [mul_sub] using h2
  have habv : (a * b) * v = v * (a * b) := by
    have e3 : v - (a * b) * v = v - v * (a * b) := by rw [hv1, hv2]
    exact sub_right_injective e3
  have hxw : (1 - b * a) * (1 + b * v * a) = 1 := by
    have e : (1 - b * a) * (1 + b * v * a) = 1 - b * a + b * (v - (a * b) * v) * a := by
      noncomm_ring
    rw [e, hv1]
    simp
  have hwx : (1 + b * v * a) * (1 - b * a) = 1 := by
    have e1 : (1 + b * v * a) * (1 - b * a) =
        1 - b * a + b * v * a - b * (v * (a * b)) * a := by
      noncomm_ring
    rw [e1, ← habv]
    have e2 : 1 - b * a + b * v * a - b * ((a * b) * v) * a =
        1 - b * a + b * (v - (a * b) * v) * a := by
      noncomm_ring
    rw [e2, hv1]
    simp
  exact ⟨Units.mk (1 - b * a) (1 + b * v * a) hxw hwx, rfl⟩
