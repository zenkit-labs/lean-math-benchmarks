import Mathlib

/--
Let $R$ be a ring, and suppose that $a^3=a, \forall a\in R$. Prove that $R$ is commutative.
-/
theorem commutative_of_relations {R : Type*} [Ring R] : (∀ a : R, a ^ 3 = a) →
    ∀ (a b : R), a * b = b * a := by
  intro h a b
  have hred : ∀ z : R, z * z = 0 → z = 0 := by
    intro z hz
    calc
      z = z ^ 3 := (h z).symm
      _ = z * z * z := by rw [pow_succ, pow_two]
      _ = 0 := by rw [hz, zero_mul]
  have hidem_central : ∀ e : R, e * e = e → ∀ y : R, e * y = y * e := by
    intro e he y
    have h1 : (e * y * (1 - e)) * (e * y * (1 - e)) = 0 := by
      have hsub : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
      calc
        (e * y * (1 - e)) * (e * y * (1 - e))
            = e * y * ((1 - e) * e) * y * (1 - e) := by noncomm_ring
        _ = 0 := by rw [hsub]; noncomm_ring
    have h2 : e * y * (1 - e) = 0 := hred _ h1
    have h3 : ((1 - e) * y * e) * ((1 - e) * y * e) = 0 := by
      have hsub : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
      calc
        ((1 - e) * y * e) * ((1 - e) * y * e)
            = (1 - e) * y * (e * (1 - e)) * y * e := by noncomm_ring
        _ = 0 := by rw [hsub]; noncomm_ring
    have h4 : (1 - e) * y * e = 0 := hred _ h3
    calc
      e * y = e * y * e + e * y * (1 - e) := by noncomm_ring
      _ = e * y * e := by rw [h2, add_zero]
      _ = e * y * e + (1 - e) * y * e := by rw [h4, add_zero]
      _ = y * e := by noncomm_ring
  have hsq : ∀ x y : R, x ^ 2 * y = y * x ^ 2 := by
    intro x
    apply hidem_central (x ^ 2)
    calc
      x ^ 2 * x ^ 2 = x ^ 3 * x := by noncomm_ring
      _ = x * x := by rw [h x]
      _ = x ^ 2 := by rw [pow_two]
  have h2a : (2 * a) * b = b * (2 * a) := by
    have h1 : (a + 1) ^ 2 * b = b * (a + 1) ^ 2 := hsq (a + 1) b
    have h2 : a ^ 2 * b = b * a ^ 2 := hsq a b
    have h3 : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by noncomm_ring
    rw [h3] at h1
    calc
      (2 * a) * b = (a ^ 2 + 2 * a + 1) * b - a ^ 2 * b - b := by noncomm_ring
      _ = b * (a ^ 2 + 2 * a + 1) - b * a ^ 2 - b := by rw [h1, h2]
      _ = b * (2 * a) := by noncomm_ring
  have h3a_eq : 3 * a = -(3 * a ^ 2) := by
    have hcube : (a + a ^ 2) ^ 3 = a + a ^ 2 := h (a + a ^ 2)
    have hpow4 : a ^ 4 = a ^ 2 := by
      calc
        a ^ 4 = a ^ 3 * a := by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
        _ = a * a := by rw [h a]
        _ = a ^ 2 := by rw [pow_two]
    have hpow5 : a ^ 5 = a := by
      calc
        a ^ 5 = a ^ 4 * a := by rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ]
        _ = a ^ 2 * a := by rw [hpow4]
        _ = a ^ 3 := by noncomm_ring
        _ = a := h a
    have hpow6 : a ^ 6 = a ^ 2 := by
      calc
        a ^ 6 = a ^ 5 * a := by rw [show (6 : ℕ) = 5 + 1 from rfl, pow_succ]
        _ = a * a := by rw [hpow5]
        _ = a ^ 2 := by rw [pow_two]
    have hexp : (a + a ^ 2) ^ 3 = a ^ 3 + 3 * a ^ 4 + 3 * a ^ 5 + a ^ 6 := by noncomm_ring
    rw [hexp, h a, hpow4, hpow5, hpow6] at hcube
    have hsum : 3 * a + 3 * a ^ 2 = 0 := by
      calc
        3 * a + 3 * a ^ 2 = (a + 3 * a ^ 2 + 3 * a + a ^ 2) - (a + a ^ 2) := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hcube
    exact eq_neg_of_add_eq_zero_left hsum
  have h3a : (3 * a) * b = b * (3 * a) := by
    rw [h3a_eq]
    calc
      -(3 * a ^ 2) * b = -(3 * (a ^ 2 * b)) := by noncomm_ring
      _ = -(3 * (b * a ^ 2)) := by rw [hsq a b]
      _ = b * -(3 * a ^ 2) := by noncomm_ring
  calc
    a * b = (3 * a) * b - (2 * a) * b := by noncomm_ring
    _ = b * (3 * a) - b * (2 * a) := by rw [h3a, h2a]
    _ = b * a := by noncomm_ring
