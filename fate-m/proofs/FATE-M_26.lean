import Mathlib

private lemma eq_zero_of_pow_eq_zero_dom {R : Type*} [Ring R] [IsDomain R] {x : R} :
    ∀ {k : ℕ}, x ^ k = 0 → x = 0
  | 0, h => by simp at h
  | k + 1, h => by
      rw [pow_succ] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact eq_zero_of_pow_eq_zero_dom h'
      · exact h'

private lemma eq_of_pow_eq_of_coPrime_aux {R : Type*} [Ring R] [IsDomain R] (a b : R) :
    ∀ (k m n : ℕ), m + n = k → 0 < m → 0 < n → m.Coprime n →
      a ^ m = b ^ m → a ^ n = b ^ n → a = b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro m n hk hm hn hcop h₁ h₂
      by_cases ha : a = 0
      · subst a
        have hbpow : b ^ m = 0 := by
          have h0 : (0 : R) ^ m = 0 := zero_pow hm.ne'
          rw [h0] at h₁
          exact h₁.symm
        have hb : b = 0 := eq_zero_of_pow_eq_zero_dom hbpow
        exact hb.symm
      · have hb : b ≠ 0 := by
          intro hb0
          have h0 : b ^ m = 0 := by rw [hb0, zero_pow hm.ne']
          have hapow : a ^ m = 0 := h₁.trans h0
          exact ha (eq_zero_of_pow_eq_zero_dom hapow)
        by_cases hmn : m = n
        · subst n
          have hm1 : m = 1 := by
            rw [Nat.coprime_iff_gcd_eq_one] at hcop
            simpa using hcop
          subst m
          simpa using h₁
        · rcases lt_or_gt_of_ne hmn with hlt | hgt
          · -- m < n, set d = n - m
            let d := n - m
            have hd_pos : 0 < d := by omega
            have hn_eq : n = m + d := by omega
            have hcop_d : m.Coprime d := by
              have hgmn : Nat.gcd m n = 1 := by
                rw [Nat.coprime_iff_gcd_eq_one] at hcop
                exact hcop
              have hgm : Nat.gcd m d ∣ m := Nat.gcd_dvd_left m d
              have hgd : Nat.gcd m d ∣ d := Nat.gcd_dvd_right m d
              have hgn : Nat.gcd m d ∣ n := by
                rw [hn_eq]
                exact dvd_add hgm hgd
              have hg1 : Nat.gcd m d ∣ 1 := by
                rw [← hgmn]
                exact Nat.dvd_gcd hgm hgn
              have hgd1 : Nat.gcd m d = 1 := Nat.dvd_one.mp hg1
              rw [Nat.coprime_iff_gcd_eq_one]
              exact hgd1
            have hd_pow : a ^ d = b ^ d := by
              have hh := h₂
              rw [hn_eq, pow_add, pow_add] at hh
              have hbm : b ^ m ≠ 0 := pow_ne_zero m hb
              rw [h₁] at hh
              exact mul_left_cancel₀ hbm hh
            have hlt_sum : m + d < k := by
              rw [← hk]
              omega
            exact ih (m + d) hlt_sum m d rfl hm hd_pos hcop_d h₁ hd_pow
          · -- n < m, set d = m - n
            let d := m - n
            have hd_pos : 0 < d := by omega
            have hm_eq : m = d + n := by omega
            have hcop_d : d.Coprime n := by
              have hgmn : Nat.gcd m n = 1 := by
                rw [Nat.coprime_iff_gcd_eq_one] at hcop
                exact hcop
              have hgd : Nat.gcd d n ∣ d := Nat.gcd_dvd_left d n
              have hgn : Nat.gcd d n ∣ n := Nat.gcd_dvd_right d n
              have hgm : Nat.gcd d n ∣ m := by
                rw [hm_eq]
                exact dvd_add hgd hgn
              have hg1 : Nat.gcd d n ∣ 1 := by
                rw [← hgmn]
                exact Nat.dvd_gcd hgm hgn
              have hgd1 : Nat.gcd d n = 1 := Nat.dvd_one.mp hg1
              rw [Nat.coprime_iff_gcd_eq_one]
              exact hgd1
            have hd_pow : a ^ d = b ^ d := by
              have hh := h₁
              rw [hm_eq, pow_add, pow_add] at hh
              have hbn : b ^ n ≠ 0 := pow_ne_zero n hb
              rw [h₂] at hh
              exact mul_right_cancel₀ hbn hh
            have hlt_sum : d + n < k := by
              rw [← hk]
              omega
            exact ih (d + n) hlt_sum d n rfl hd_pos hn hcop_d hd_pow h₂

/--
Suppose $D$ is integral domain, $m$ and $n$ are coprime positive integers.
Prove that for any $a, b \in D$, if $a^{m}=b^{m}$ and $a^{n}=b^{n}$, we have $a=b$
-/
theorem eq_of_pow_eq_of_coPrime {R : Type*} [Ring R] [IsDomain R] (a b : R) (m n : ℕ) (hm : m > 0)
    (hn : n > 0) (hmn : m.Coprime n) (h₁ : a ^ m = b ^ m) (h₂ : a ^ n = b ^ n) : a = b := by
  exact eq_of_pow_eq_of_coPrime_aux a b (m + n) m n rfl hm hn hmn h₁ h₂
