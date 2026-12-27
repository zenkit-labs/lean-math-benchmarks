import Mathlib

/-
Define the sequence $x_1 = 6$ and $x_n = 2^{x_{n-1}} + 2$ for all integers $n \ge 2$. Prove that $x_{n-1}$ divides $x_n$ for all integers $n \ge 2$.
-/
private lemma dvd_two_pow_add_one_of_odd {d k : ℕ} (hk : Odd k) :
    2 ^ d + 1 ∣ 2 ^ (d * k) + 1 := by
  have h := hk.nat_add_dvd_pow_add_pow (x := 2 ^ d) (y := 1)
  simpa [pow_mul] using h

private lemma four_of_mod {a : ℕ} (h : a % 4 = 2) : ∃ p, a = 4 * p + 2 := by
  refine ⟨a / 4, ?_⟩
  have := Nat.div_add_mod a 4
  omega

theorem PBBasic021
    (x : ℕ → ℕ) (hx₁ : x 1 = 6)
    (hx_rec : ∀ n ≥ 1, x (n + 1) = 2 ^ (x n) + 2)
    (n : ℕ) (hn : 1 ≤ n) :
    x n ∣ x (n + 1) := by
  have hmod4 : ∀ m ≥ 1, 2 ≤ x m ∧ x m % 4 = 2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [hx₁]
      norm_num
    | succ k hk ih =>
      rw [hx_rec k hk]
      have h4 : 4 ∣ 2 ^ (x k) := by
        have h := pow_dvd_pow 2 ih.1
        simpa using h
      obtain ⟨q, hq⟩ := h4
      omega
  have hmain : ∀ m ≥ 1, x m ∣ x (m + 1) ∧ (x m - 1) ∣ (x (m + 1) - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hx2 : x 2 = 66 := by
        rw [hx_rec 1 le_rfl, hx₁]
        norm_num
      rw [hx₁, hx2]
      norm_num
    | succ k hk ih =>
      rcases ih with ⟨hdvd1, hdvd2⟩
      set a := x k
      set b := x (k + 1)
      set c := x (k + 2)
      have hb_eq : b = 2 ^ a + 2 := hx_rec k hk
      have hc_eq : c = 2 ^ b + 2 := hx_rec (k + 1) (by omega)
      have ha2 : 2 ≤ a := (hmod4 k hk).1
      have ham : a % 4 = 2 := (hmod4 k hk).2
      have hb2 : 2 ≤ b := (hmod4 (k + 1) (by omega)).1
      have hbm : b % 4 = 2 := (hmod4 (k + 1) (by omega)).2
      have hbm1 : b - 1 = 2 ^ a + 1 := by
        have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        omega
      have hcm1 : c - 1 = 2 ^ b + 1 := by
        have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        omega
      obtain ⟨p, hp⟩ : ∃ p, a = 4 * p + 2 := four_of_mod ham
      obtain ⟨q, hq⟩ : ∃ q, b = 4 * q + 2 := four_of_mod hbm
      constructor
      · -- b ∣ c
        obtain ⟨t, ht⟩ := hdvd2
        have ht_odd : Odd t := by
          rw [Nat.odd_iff]
          by_contra hne
          have htm : t % 2 = 0 := by omega
          obtain ⟨v, hv⟩ : ∃ v, t = 2 * v := ⟨t / 2, by omega⟩
          obtain ⟨u, hu⟩ : ∃ u, a - 1 = 2 * u + 1 := ⟨2 * p, by omega⟩
          obtain ⟨w, hw⟩ : ∃ w, b - 1 = 2 * w + 1 := ⟨2 * q, by omega⟩
          rw [hv, hu, hw] at ht
          have hh : (2 * u + 1) * (2 * v) = 2 * (v * (2 * u + 1)) := by ring
          rw [hh] at ht
          omega
        have hstep : 2 ^ (a - 1) + 1 ∣ 2 ^ ((a - 1) * t) + 1 :=
          dvd_two_pow_add_one_of_odd ht_odd
        rw [← ht] at hstep
        have hb_fac : b = 2 * (2 ^ (a - 1) + 1) := by
          have h1 : 2 ^ a = 2 * 2 ^ (a - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ']
          omega
        have hc_fac : c = 2 * (2 ^ (b - 1) + 1) := by
          have h1 : 2 ^ b = 2 * 2 ^ (b - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b), pow_succ']
          omega
        rw [hb_fac, hc_fac]
        exact mul_dvd_mul_left 2 hstep
      · -- (b - 1) ∣ (c - 1)
        obtain ⟨t, ht⟩ := hdvd1
        have ht_odd : Odd t := by
          rw [Nat.odd_iff]
          by_contra hne
          have htm : t % 2 = 0 := by omega
          obtain ⟨v, hv⟩ : ∃ v, t = 2 * v := ⟨t / 2, by omega⟩
          rw [hv, hp, hq] at ht
          have hh : (4 * p + 2) * (2 * v) = 4 * (v * (2 * p + 1)) := by ring
          rw [hh] at ht
          omega
        have hstep : 2 ^ a + 1 ∣ 2 ^ (a * t) + 1 :=
          dvd_two_pow_add_one_of_odd ht_odd
        rw [← ht] at hstep
        rw [hbm1, hcm1]
        exact hstep
  exact (hmain n hn).1
