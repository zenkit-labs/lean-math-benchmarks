import Mathlib

private lemma conj_pow_left_aux {G : Type*} [Group G] (a b : G)
    (ha : Commute a ⁅a, b⁆) :
    ∀ m : ℕ, a ^ m * b * (a ^ m)⁻¹ = ⁅a, b⁆ ^ m * b := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      have hc : a * ⁅a, b⁆ ^ m * a⁻¹ = ⁅a, b⁆ ^ m := by
        rw [(ha.pow_right m).eq]; group
      have hb : a * b * a⁻¹ = ⁅a, b⁆ * b := by
        simp [commutatorElement, mul_assoc]
      calc
        a ^ (m + 1) * b * (a ^ (m + 1))⁻¹
            = a * (a ^ m * b * (a ^ m)⁻¹) * a⁻¹ := by
                rw [pow_succ']; group
        _ = a * (⁅a, b⁆ ^ m * b) * a⁻¹ := by rw [ih]
        _ = (a * ⁅a, b⁆ ^ m * a⁻¹) * (a * b * a⁻¹) := by group
        _ = ⁅a, b⁆ ^ m * (⁅a, b⁆ * b) := by rw [hc, hb]
        _ = ⁅a, b⁆ ^ (m + 1) * b := by rw [pow_succ]; group

private lemma commutator_left_pow {G : Type*} [Group G] (a b : G)
    (ha : Commute a ⁅a, b⁆) :
    ∀ m : ℕ, ⁅a ^ m, b⁆ = ⁅a, b⁆ ^ m := by
  intro m
  simp only [commutatorElement]
  rw [conj_pow_left_aux a b ha m]
  group

private lemma conj_pow_right_aux {G : Type*} [Group G] (x y : G)
    (h : Commute y ⁅x, y⁆) :
    ∀ n : ℕ, y ^ n * x * (y ^ n)⁻¹ = ⁅x, y⁆⁻¹ ^ n * x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hc : Commute y ⁅x, y⁆⁻¹ := h.inv_right
      have hcp : y * ⁅x, y⁆⁻¹ ^ n * y⁻¹ = ⁅x, y⁆⁻¹ ^ n := by
        rw [(hc.pow_right n).eq]; group
      have hb : y * x * y⁻¹ = ⁅x, y⁆⁻¹ * x := by
        simp [commutatorElement, mul_assoc]; group
      calc
        y ^ (n + 1) * x * (y ^ (n + 1))⁻¹
            = y * (y ^ n * x * (y ^ n)⁻¹) * y⁻¹ := by
                rw [pow_succ']; group
        _ = y * (⁅x, y⁆⁻¹ ^ n * x) * y⁻¹ := by rw [ih]
        _ = (y * ⁅x, y⁆⁻¹ ^ n * y⁻¹) * (y * x * y⁻¹) := by group
        _ = ⁅x, y⁆⁻¹ ^ n * (⁅x, y⁆⁻¹ * x) := by rw [hcp, hb]
        _ = ⁅x, y⁆⁻¹ ^ (n + 1) * x := by rw [pow_succ]; group

private lemma commutator_right_pow {G : Type*} [Group G] (x y : G)
    (h : Commute y ⁅x, y⁆) :
    ∀ n : ℕ, ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
  intro n
  have h1 := congrArg Inv.inv (conj_pow_right_aux x y h n)
  simp only [mul_inv_rev, inv_inv, inv_pow] at h1
  simp only [commutatorElement]
  have h2 : y ^ n * x⁻¹ * (y ^ n)⁻¹ = x⁻¹ * ⁅x, y⁆ ^ n := by
    simpa [mul_assoc] using h1
  calc
    x * y ^ n * x⁻¹ * (y ^ n)⁻¹
        = x * (y ^ n * x⁻¹ * (y ^ n)⁻¹) := by group
    _ = x * (x⁻¹ * ⁅x, y⁆ ^ n) := by rw [h2]
    _ = ⁅x, y⁆ ^ n := by group

theorem pow_commutator_eq_commutator_pow_mul {G : Type*} [Group G] (a b : G)
    (ha : Commute a ⁅a, b⁆) (hb : Commute b ⁅a, b⁆) :
    ∀ m n : ℕ, ⁅a ^ m, b ^ n⁆ = ⁅a, b⁆ ^ (m * n) := by
  intro m n
  have h1 : ⁅a ^ m, b⁆ = ⁅a, b⁆ ^ m := commutator_left_pow a b ha m
  have h2 : Commute b ⁅a ^ m, b⁆ := by
    rw [h1]; exact hb.pow_right m
  rw [commutator_right_pow (a ^ m) b h2, h1, ← pow_mul]
