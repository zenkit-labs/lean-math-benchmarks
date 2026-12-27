import Mathlib

private lemma pb023_c_lt_a {a b c : ℕ} (hb : 0 < b)
    (h : 2 ^ a + 1 = 7 ^ b + 2 ^ c) : c < a := by
  by_contra hle
  push_neg at hle
  have h1 : 2 ^ a ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hle
  have h2 : 7 ^ 1 ≤ 7 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  linarith

private lemma pb023_two_pow_mod_zero {n m : ℕ} (h : m ≤ n) : 2 ^ n % 2 ^ m = 0 := by
  have heq : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [heq, Nat.mul_mod_right]

private lemma pb023_pow_mod_one_of_dvd {x n m k : ℕ} (hm : 1 < m)
    (hord : x ^ k % m = 1) (hd : k ∣ n) : x ^ n % m = 1 := by
  rcases hd with ⟨q, rfl⟩
  rw [pow_mul, Nat.pow_mod, hord, one_pow]
  exact Nat.mod_eq_of_lt hm

private lemma pb023_pow_mod_rem {x n m k : ℕ} (hm : 1 < m)
    (hord : x ^ k % m = 1) (hn : x ^ n % m = 1) : x ^ (n % k) % m = 1 := by
  have hdiv := Nat.div_add_mod n k
  have h1 : x ^ n = (x ^ k) ^ (n / k) * x ^ (n % k) := by
    conv_lhs => rw [← hdiv, pow_add, pow_mul]
  rw [h1, Nat.mul_mod, Nat.pow_mod, hord, one_pow] at hn
  rw [Nat.mod_eq_of_lt hm, one_mul, Nat.mod_mod] at hn
  exact hn

private lemma pb023_odd_b {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 2 ^ a + 1 = 7 ^ b + 2 ^ c) (hbO : Odd b) : a = 3 ∧ b = 1 ∧ c = 1 := by
  have hca := pb023_c_lt_a hb h
  rcases hbO with ⟨k, rfl⟩
  have hc1 : c = 1 := by
    by_contra hcne
    have h2c : 2 ^ c % 4 = 0 := by simpa using pb023_two_pow_mod_zero (by omega : 2 ≤ c)
    have h2a : 2 ^ a % 4 = 0 := by simpa using pb023_two_pow_mod_zero (by omega : 2 ≤ a)
    have h7 : 7 ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hm := congrArg (· % 4) h
    dsimp only at hm
    rw [Nat.add_mod (2 ^ a), Nat.add_mod (7 ^ (2 * k + 1)), h2a, h7, h2c] at hm
    norm_num at hm
  subst hc1
  have ha3 : a ≤ 3 := by
    by_contra ha4
    push_neg at ha4
    have h2a : 2 ^ a % 16 = 0 := by simpa using pb023_two_pow_mod_zero ha4
    have h7 : 7 ^ (2 * k + 1) % 16 = 7 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hm := congrArg (· % 16) h
    dsimp only at hm
    rw [Nat.add_mod (2 ^ a), Nat.add_mod (7 ^ (2 * k + 1)), h2a, h7] at hm
    norm_num at hm
  have h7ge : 7 ≤ 7 ^ (2 * k + 1) := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 7) (by omega : 1 ≤ 2 * k + 1)
  have ha_eq : a = 3 := by
    interval_cases a <;> (norm_num at h; try linarith)
  subst ha_eq
  have hk0 : k = 0 := by
    by_contra hkpos
    have h3 : 7 ^ 3 ≤ 7 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h h3
    linarith
  subst hk0
  exact ⟨rfl, rfl, rfl⟩

private lemma pb023_even_b_odd_half {a k c : ℕ} (ha : 0 < a) (hk : 0 < k) (hc : 0 < c)
    (h : 2 ^ a + 1 = 7 ^ (2 * k) + 2 ^ c) (hkO : Odd k) :
    a = 6 ∧ 2 * k = 2 ∧ c = 4 := by
  have hca := pb023_c_lt_a (by omega) h
  rcases hkO with ⟨t, rfl⟩
  have h7ge : 49 ≤ 7 ^ (2 * (2 * t + 1)) := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 7) (by omega : 2 ≤ 2 * (2 * t + 1))
  have ha5 : 5 ≤ a := by
    by_contra ha4
    push_neg at ha4
    have h2a : 2 ^ a ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2c : 1 ≤ 2 ^ c := Nat.one_le_pow _ _ (by norm_num)
    norm_num at h2a
    linarith
  have hc4 : c = 4 := by
    by_contra hcne
    rcases lt_or_gt_of_ne hcne with hlt | hgt
    · have h2a16 : 2 ^ a % 16 = 0 := by simpa using pb023_two_pow_mod_zero (by omega : 4 ≤ a)
      have h7mod16 : 7 ^ (2 * (2 * t + 1)) % 16 = 1 := by
        rw [pow_mul, Nat.pow_mod]
        norm_num
      have hm := congrArg (· % 16) h
      dsimp only at hm
      rw [Nat.add_mod (2 ^ a), Nat.add_mod (7 ^ (2 * (2 * t + 1))), h2a16, h7mod16] at hm
      interval_cases c <;> norm_num at hm
    · have h2c32 : 2 ^ c % 32 = 0 := by simpa using pb023_two_pow_mod_zero (by omega : 5 ≤ c)
      have h2a32 : 2 ^ a % 32 = 0 := by simpa using pb023_two_pow_mod_zero ha5
      have h7mod32 : 7 ^ (2 * (2 * t + 1)) % 32 = 17 := by
        rw [show 2 * (2 * t + 1) = 4 * t + 2 by ring, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      have hm := congrArg (· % 32) h
      dsimp only at hm
      rw [Nat.add_mod (2 ^ a), Nat.add_mod (7 ^ (2 * (2 * t + 1))), h2a32, h7mod32, h2c32] at hm
      norm_num at hm
  subst hc4
  have ha_even : Even a := by
    by_contra ha_odd
    rw [Nat.not_even_iff_odd] at ha_odd
    rcases ha_odd with ⟨u, rfl⟩
    have h7mod3 : 7 ^ (2 * (2 * t + 1)) % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have h2mod3 : 2 ^ (2 * u + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hm := congrArg (· % 3) h
    dsimp only at hm
    rw [Nat.add_mod (2 ^ (2 * u + 1)), Nat.add_mod (7 ^ (2 * (2 * t + 1))), h2mod3, h7mod3] at hm
    norm_num at hm
  rcases ha_even with ⟨u, rfl⟩
  set X := 2 ^ u with hX_def
  set Y := 7 ^ (2 * t + 1) with hY_def
  have hsq : X ^ 2 = Y ^ 2 + 15 := by
    have h1 : 2 ^ (u + u) = X ^ 2 := by rw [hX_def, ← pow_mul, mul_two]
    have h2 : 7 ^ (2 * (2 * t + 1)) = Y ^ 2 := by rw [hY_def, ← pow_mul, mul_comm]
    linarith
  have hYge : 7 ≤ Y := by
    simpa [hY_def] using Nat.pow_le_pow_right (by norm_num : 0 < 7) (by omega : 1 ≤ 2 * t + 1)
  have hYltX : Y < X := by
    by_contra hle
    push_neg at hle
    have := Nat.pow_le_pow_left hle 2
    linarith
  have hdiff_mul : (X + Y) * (X - Y) = 15 := by
    rw [← Nat.sq_sub_sq, hsq]
    omega
  have hsum_eq : X + Y = 15 := by
    have hle : X + Y ≤ (X + Y) * (X - Y) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hdiff_eq : X - Y = 1 := by
    rw [hsum_eq] at hdiff_mul
    omega
  have hXeq : 2 ^ u = 8 := by omega
  have hYeq : 7 ^ (2 * t + 1) = 7 := by omega
  have hu3 : u = 3 := by
    have hle : u ≤ 3 := by
      by_contra hgt; push_neg at hgt
      have : 2 ^ 4 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hgt
      linarith
    interval_cases u <;> norm_num at hXeq <;> rfl
  have ht0 : t = 0 := by
    by_contra htpos
    have : 7 ^ 3 ≤ 7 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    linarith
  subst hu3
  subst ht0
  exact ⟨rfl, rfl, rfl⟩

private lemma pb023_div4_b {a b c : ℕ} (hb : 0 < b)
    (h : 2 ^ a + 1 = 7 ^ b + 2 ^ c) (h4 : 4 ∣ b) : False := by
  have hca := pb023_c_lt_a hb h
  set d := a - c with hd_def
  have h2d_ge : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have h7b_ge : 1 ≤ 7 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have hfac : 2 ^ c * (2 ^ d - 1) = 7 ^ b - 1 := by
    have h2a : 2 ^ a = 2 ^ c * 2 ^ d := by rw [← pow_add, Nat.add_sub_of_le hca.le]
    rw [Nat.mul_sub, mul_one, ← h2a]
    omega
  have h5d : 5 ∣ d := by
    have h7b : 7 ^ b % 25 = 1 :=
      pb023_pow_mod_one_of_dvd (by omega) (by norm_num : 7 ^ 4 % 25 = 1) h4
    have h25_dvd : 25 ∣ 2 ^ c * (2 ^ d - 1) := by
      rw [hfac]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hcop : Nat.Coprime 25 (2 ^ c) := (by norm_num : Nat.Coprime 25 2).pow_right c
    have h25_2d : 25 ∣ 2 ^ d - 1 := hcop.dvd_of_dvd_mul_left h25_dvd
    have h2d : 2 ^ d % 25 = 1 := by omega
    have h16d : 16 ^ d % 25 = 1 := by
      have h1 : 16 ^ d = (2 ^ d) ^ 4 := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h1, Nat.pow_mod, h2d]
    have hrem : 16 ^ (d % 5) % 25 = 1 :=
      pb023_pow_mod_rem (by omega) (by norm_num : 16 ^ 5 % 25 = 1) h16d
    have hlt : d % 5 < 5 := Nat.mod_lt d (by omega)
    have hd0 : d % 5 = 0 := by
      interval_cases d % 5 <;> (try rfl) <;> norm_num at hrem
    exact Nat.dvd_of_mod_eq_zero hd0
  have h3b : 3 ∣ b := by
    have h2d : 2 ^ d % 31 = 1 :=
      pb023_pow_mod_one_of_dvd (by omega) (by norm_num : 2 ^ 5 % 31 = 1) h5d
    have h31_dvd : 31 ∣ 7 ^ b - 1 := by
      rw [← hfac]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) (2 ^ c)
    have h7b : 7 ^ b % 31 = 1 := by omega
    have h5b : 5 ^ b % 31 = 1 := by
      have h1 : (7 ^ 5) ^ b % 31 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, Nat.pow_mod, h7b]
      rw [Nat.pow_mod, show 7 ^ 5 % 31 = 5 by norm_num] at h1
      exact h1
    have hrem : 5 ^ (b % 3) % 31 = 1 :=
      pb023_pow_mod_rem (by omega) (by norm_num : 5 ^ 3 % 31 = 1) h5b
    have hlt : b % 3 < 3 := Nat.mod_lt b (by omega)
    have hb0 : b % 3 = 0 := by
      interval_cases b % 3 <;> (try rfl) <;> norm_num at hrem
    exact Nat.dvd_of_mod_eq_zero hb0
  have h3d : 3 ∣ d := by
    have h7b : 7 ^ b % 9 = 1 :=
      pb023_pow_mod_one_of_dvd (by omega) (by norm_num : 7 ^ 3 % 9 = 1) h3b
    have h9_dvd : 9 ∣ 2 ^ c * (2 ^ d - 1) := by
      rw [hfac]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hcop : Nat.Coprime 9 (2 ^ c) := (by norm_num : Nat.Coprime 9 2).pow_right c
    have h9_2d : 9 ∣ 2 ^ d - 1 := hcop.dvd_of_dvd_mul_left h9_dvd
    have h2d : 2 ^ d % 9 = 1 := by omega
    have h4d : 4 ^ d % 9 = 1 := by
      have h1 : 4 ^ d = (2 ^ d) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h1, Nat.pow_mod, h2d]
    have hrem : 4 ^ (d % 3) % 9 = 1 :=
      pb023_pow_mod_rem (by omega) (by norm_num : 4 ^ 3 % 9 = 1) h4d
    have hlt : d % 3 < 3 := Nat.mod_lt d (by omega)
    have hd0 : d % 3 = 0 := by
      interval_cases d % 3 <;> (try rfl) <;> norm_num at hrem
    exact Nat.dvd_of_mod_eq_zero hd0
  have h2d : 2 ^ d % 7 = 1 :=
    pb023_pow_mod_one_of_dvd (by omega) (by norm_num : 2 ^ 3 % 7 = 1) h3d
  have h7_sub : 7 ∣ 7 ^ b - 1 := by
    rw [← hfac]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) (2 ^ c)
  have h7_pow : 7 ∣ 7 ^ b := dvd_pow_self 7 (by omega)
  have h7_1 : 7 ∣ 1 := by
    have : 7 ^ b - (7 ^ b - 1) = 1 := by omega
    rw [← this]
    exact Nat.dvd_sub h7_pow h7_sub
  omega

/-
Suppose $a, b, c$ are positive integers such that $2^a + 1 = 7^b + 2^c$. Find all possible values of $(a, b, c)$.

-/
theorem PBBasic023 :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ 2 ^ a + 1 = 7 ^ b + 2 ^ c}
      = {(3,1,1), (6,2,4)} := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, hc, h⟩
    rcases Nat.even_or_odd b with ⟨k, rfl⟩ | hbO
    · rw [← two_mul] at hb h ⊢
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hkO
      · exfalso
        exact pb023_div4_b hb h ⟨m, by ring⟩
      · exact Or.inr (pb023_even_b_odd_half ha (by omega) hc h hkO)
    · exact Or.inl (pb023_odd_b ha hb hc h hbO)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
