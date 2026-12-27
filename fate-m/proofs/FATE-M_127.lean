import Mathlib

/--
Let $G$ be a monoid with identity. An element $b \in G$ is the inverse of $a \in G$ if and only if
the following relations hold:
\[ a b a = a \quad \text{and} \quad a b^2 a = 1. \]
-/
theorem inverse_iff_relations {G : Type*} [Monoid G] (a b : G) :
    (b * a = 1 ∧ a * b = 1) ↔ (a * b * a = a ∧ a * b ^ 2 * a = 1) := by
  constructor
  · rintro ⟨hba, hab⟩
    refine ⟨?_, ?_⟩
    · calc
        a * b * a = a * (b * a) := by rw [mul_assoc]
        _ = a := by rw [hba, mul_one]
    · calc
        a * b ^ 2 * a = (a * b) * (b * a) := by simp [pow_two, mul_assoc]
        _ = 1 := by rw [hab, hba, one_mul]
  · rintro ⟨h1, h2⟩
    have hxy : (a * b) * (b * a) = 1 := by
      simpa [pow_two, mul_assoc] using h2
    have hxidem : (a * b) * (a * b) = a * b := by
      calc
        (a * b) * (a * b) = a * b * a * b := by simp [mul_assoc]
        _ = a * b := by rw [h1]
    have hx1 : a * b = 1 := by
      calc
        a * b = (a * b) * 1 := by rw [mul_one]
        _ = (a * b) * ((a * b) * (b * a)) := by rw [← hxy]
        _ = ((a * b) * (a * b)) * (b * a) := by rw [← mul_assoc]
        _ = (a * b) * (b * a) := by rw [hxidem]
        _ = 1 := hxy
    have hy1 : b * a = 1 := by
      simpa [hx1] using hxy
    exact ⟨hy1, hx1⟩
