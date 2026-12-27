import Mathlib

theorem fate_x_13_is_false :
    ¬ (∀ {R : Type} [Ring R], ¬ IsField R → (∀ x : R, ¬ IsUnit x → x^2 = x) → ∀ x : R, x^2 = x) := by
  intro H
  have hnotfield : ¬ IsField (Quaternion ℝ) := by
    intro hf
    have hc := hf.mul_comm (⟨0, 1, 0, 0⟩ : Quaternion ℝ) ⟨0, 0, 1, 0⟩
    have h1 : (⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ : Quaternion ℝ).imK = 1 := by simp
    have h2 : (⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ : Quaternion ℝ).imK = -1 := by simp
    rw [hc] at h1
    linarith
  have h2 : ∀ x : Quaternion ℝ, ¬ IsUnit x → x^2 = x := by
    intro x hx
    have hx0 : x = 0 := by
      by_contra hne
      exact hx (isUnit_iff_ne_zero.mpr hne)
    simp [hx0]
  have hbad := H hnotfield h2 (2 : Quaternion ℝ)
  have hre : ((2 : Quaternion ℝ)^2).re = (2 : Quaternion ℝ).re := congrArg QuaternionAlgebra.re hbad
  norm_num [sq] at hre

#print axioms fate_x_13_is_false
