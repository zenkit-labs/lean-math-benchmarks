import Mathlib

theorem pow_add_pow_eq {R : Type*} (a b : R) [Ring R]
    (h : a * b = - (b * a)) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 ∧ (a - b) ^ 2 = a ^ 2 + b ^ 2 := by
  constructor
  · have : (a + b) ^ 2 = a ^ 2 + a * b + b * a + b ^ 2 := by noncomm_ring
    rw [this, h]; noncomm_ring
  · have : (a - b) ^ 2 = a ^ 2 - a * b - b * a + b ^ 2 := by noncomm_ring
    rw [this, h]; noncomm_ring
