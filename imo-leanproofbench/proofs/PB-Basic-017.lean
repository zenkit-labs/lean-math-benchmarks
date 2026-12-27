import Mathlib

/-
Find all non-negative integer $n$ such that $A_n = 1 + 3^{20(n^2+n+1)} + 9^{14(n^2+n+1)}$ is a prime number.

-/
theorem PBBasic017
    (A : ℕ → ℕ)
    (hA : ∀ n, A n = 1 + 3 ^ (20 * (n ^ 2 + n + 1))
      + 9 ^ (14 * (n ^ 2 + n + 1))) :
    {n | (A n).Prime} = {} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro hp
  set m : ℕ := n ^ 2 + n + 1
  set x : ℕ := 3 ^ (4 * m)
  have hmpos : 1 ≤ m := by dsimp [m]; omega
  have hx1 : 1 ≤ x := by
    dsimp [x]
    exact Nat.one_le_pow (4 * m) 3 (by norm_num)
  have hx2 : 1 ≤ x ^ 2 := by
    exact one_le_pow₀ hx1
  have hpow9 : 9 ^ (14 * m) = 3 ^ (28 * m) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have hx5 : x ^ 5 = 3 ^ (20 * m) := by
    dsimp [x]
    rw [← pow_mul]
    congr 1
    ring
  have hx7 : x ^ 7 = 3 ^ (28 * m) := by
    dsimp [x]
    rw [← pow_mul]
    congr 1
    ring
  have hAeq : A n = x ^ 7 + x ^ 5 + 1 := by
    rw [hA n]
    change 1 + 3 ^ (20 * m) + 9 ^ (14 * m) = x ^ 7 + x ^ 5 + 1
    rw [hpow9, ← hx7, ← hx5]
    ring
  let q : ℕ := x ^ 4 * (x - 1) + x * (x ^ 2 - 1) + 1
  have hmul : (x ^ 2 + x + 1) * q = x ^ 7 + x ^ 5 + 1 := by
    apply Nat.cast_injective (R := ℤ)
    simp only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      Nat.cast_sub hx1, Nat.cast_sub hx2]
    ring
  have hdvd : x ^ 2 + x + 1 ∣ A n := by
    rw [hAeq]
    exact ⟨q, hmul.symm⟩
  have hdgt : 1 < x ^ 2 + x + 1 := by
    have hx2pos : 0 < x ^ 2 := by positivity
    omega
  have hdlt : x ^ 2 + x + 1 < A n := by
    rw [hAeq]
    have hx3 : 3 ≤ x := by
      dsimp [x]
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (4 * m) := by
            exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hx_sq_le : 3 * x ≤ x ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right x hx3
    have hx_x1_le : x + 1 ≤ x ^ 2 := by omega
    have h1 : x ^ 2 + x + 1 ≤ 2 * x ^ 2 := by omega
    have h2 : 2 * x ^ 2 < 3 * x ^ 2 := by
      have hx2pos : 0 < x ^ 2 := by positivity
      omega
    have h3 : 3 * x ^ 2 ≤ x ^ 3 := by
      calc 3 * x ^ 2 ≤ x * x ^ 2 := Nat.mul_le_mul_right _ hx3
        _ = x ^ 3 := by ring
    have hd_lt_x3 : x ^ 2 + x + 1 < x ^ 3 := by omega
    have hx4pos : 1 ≤ x ^ 4 := one_le_pow₀ hx1
    have hx3_le_x7 : x ^ 3 ≤ x ^ 7 := by
      calc x ^ 3 = x ^ 3 * 1 := by rw [mul_one]
        _ ≤ x ^ 3 * x ^ 4 := Nat.mul_le_mul_left _ hx4pos
        _ = x ^ 7 := by ring
    omega
  have hdiv := hp.eq_one_or_self_of_dvd (x ^ 2 + x + 1) hdvd
  rcases hdiv with h1 | hself
  · omega
  · omega
