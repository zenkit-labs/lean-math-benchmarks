import Mathlib

/-
Let $n$ be a positive integer that has a remainder of 6 when divided by 7. Let $d$ be any divisor of $n$.
Define $c$ such that when the expression $\left(d+\frac{n}{d}\right)^{2}$ is divided by $n$, the remainder is $n-c$.
What is the smallest possible value of $c$ among all $d$ and $n$ satisfying the conditions above?
(Note that the remainder when a positive integer $a$ is divided by a positive integer $b$ is the value of $r$ in the expression $a=b q+r, 0 \leq r \leq b-1$.)
-/

private lemma classify (c k : ℕ) (hc : c = 1 ∨ c = 2) :
    ∀ b a : ℕ, 0 < b → 0 < a → a ≤ b →
      a ^ 2 + b ^ 2 + c = k * a * b → k = c + 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb ha hle h
    by_cases ha1 : a = 1
    · subst a
      have hbdvd : b ∣ 1 + c := by
        have h1 : b * k = b * b + (1 + c) := by
          calc b * k = k * 1 * b := by ring
            _ = 1 ^ 2 + b ^ 2 + c := h.symm
            _ = b * b + (1 + c) := by ring
        have hd1 : b ∣ b * b + (1 + c) := ⟨k, h1.symm⟩
        have hd2 : b ∣ b * b := ⟨b, rfl⟩
        exact (Nat.dvd_add_right hd2).mp hd1
      rcases hc with rfl | rfl
      · have hble : b ≤ 2 := Nat.le_of_dvd (by norm_num) hbdvd
        interval_cases b <;> omega
      · have hble : b ≤ 3 := Nat.le_of_dvd (by norm_num) hbdvd
        interval_cases b <;> omega
    · have ha2 : 2 ≤ a := by omega
      have hablt : a < b := by
        by_contra hnot
        have habeq : a = b := by omega
        subst habeq
        have ha2dvd : a ^ 2 ∣ c := by
          have hd1 : a ^ 2 ∣ a ^ 2 + a ^ 2 + c := ⟨k, by linarith [h]⟩
          have hd2 : a ^ 2 ∣ a ^ 2 + a ^ 2 := ⟨2, by ring⟩
          exact (Nat.dvd_add_right hd2).mp hd1
        have hle_c : a ^ 2 ≤ c := Nat.le_of_dvd (by omega) ha2dvd
        have h4 : 4 ≤ a ^ 2 := by nlinarith
        omega
      have hkb : b < k * a := by
        have h1 : b * b < b * (k * a) := by
          have h2 : b * (k * a) = a ^ 2 + b ^ 2 + c := by
            calc b * (k * a) = k * a * b := by ring
              _ = a ^ 2 + b ^ 2 + c := h.symm
          have h3 : b * b = b ^ 2 := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left h1
      let b' := k * a - b
      have hb'pos : 0 < b' := by omega
      have hb'sum : b' + b = k * a := by omega
      have hb'prod : b' * b = a ^ 2 + c := by
        have h1 : b' * b + b ^ 2 = k * a * b := by
          calc b' * b + b ^ 2 = (b' + b) * b := by ring
            _ = k * a * b := by rw [hb'sum]
        omega
      have hb'lt : b' < a := by
        by_contra hge
        have hge' : a ≤ b' := by omega
        by_cases hbeq : b' = a
        · rw [hbeq] at hb'prod
          have hadvd : a ∣ c := by
            have hd1 : a ∣ a ^ 2 + c := ⟨b, by rw [← hb'prod]⟩
            have hd2 : a ∣ a ^ 2 := ⟨a, by ring⟩
            exact (Nat.dvd_add_right hd2).mp hd1
          have hale : a ≤ c := Nat.le_of_dvd (by omega) hadvd
          have ha_eq : a = 2 := by omega
          have hc_eq : c = 2 := by omega
          subst ha_eq hc_eq
          have hb_eq : b = 3 := by omega
          subst hb_eq
          omega
        · have hb'ge : a + 1 ≤ b' := by omega
          have hbge : a + 1 ≤ b := by omega
          have hmul : (a + 1) * (a + 1) ≤ b' * b := Nat.mul_le_mul hb'ge hbge
          have hexp : (a + 1) * (a + 1) = a ^ 2 + 2 * a + 1 := by ring
          omega
      have hb'eq : b' ^ 2 + a ^ 2 + c = k * b' * a := by
        calc b' ^ 2 + a ^ 2 + c = b' ^ 2 + b' * b := by omega
          _ = b' * (b' + b) := by ring
          _ = b' * (k * a) := by rw [hb'sum]
          _ = k * b' * a := by ring
      exact ih a hablt b' ha hb'pos (le_of_lt hb'lt) hb'eq

private lemma classify_symm (c k a b : ℕ) (hc : c = 1 ∨ c = 2)
    (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 + b ^ 2 + c = k * a * b) : k = c + 2 := by
  rcases le_total a b with hle | hle
  · exact classify c k hc b a hb ha hle h
  · exact classify c k hc a b ha hb hle (by linarith)

private lemma mod7_no_sol_1 :
    ∀ x y : ZMod 7, x * y = 6 → x ^ 2 + y ^ 2 + 1 ≠ 3 * x * y := by decide

private lemma mod7_no_sol_2 :
    ∀ x y : ZMod 7, x * y = 6 → x ^ 2 + y ^ 2 + 2 ≠ 4 * x * y := by decide

theorem PBAdvanced017
    (r : ℕ → ℕ → ℕ) (hr : ∀ n d, r n d = (d + (n / d : ℕ)) ^ 2 % n) :
    IsLeast {(n - r n d : ℕ) | (n : ℕ) (d : ℕ) (_ : n % 7 = 6) (_ : d ∣ n)} 3 := by
  constructor
  · exact ⟨76, 4, by norm_num, by norm_num, by rw [hr]; norm_num⟩
  · rintro _ ⟨n, d, hn, hd, rfl⟩
    have hn_pos : 0 < n := by omega
    let a := d
    let b := n / d
    have hab : a * b = n := Nat.mul_div_cancel' hd
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hab; omega
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hab; omega
    have hr_lt : r n d < n := by
      rw [hr]
      exact Nat.mod_lt _ hn_pos
    by_contra hlt
    have hc_cases : n - r n d = 1 ∨ n - r n d = 2 := by omega
    set c := n - r n d
    have hrc : r n d + c = n := by omega
    let q := (a + b) ^ 2 / n
    have hdiv : n * q + r n d = (a + b) ^ 2 := by
      rw [hr]
      exact Nat.div_add_mod ((a + b) ^ 2) n
    have hexp : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * n := by
      calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
        _ = a ^ 2 + b ^ 2 + 2 * n := by rw [hab]
    have hnq : n * (q + 1) = a ^ 2 + b ^ 2 + c + 2 * n := by
      linarith
    have hq2 : 2 ≤ q + 1 := by
      by_contra hlt2
      have hq1 : q + 1 ≤ 1 := by omega
      have hle1 : n * (q + 1) ≤ n * 1 := Nat.mul_le_mul_left n hq1
      omega
    let k := q + 1 - 2
    have hkab : a ^ 2 + b ^ 2 + c = k * a * b := by
      have hk2 : k + 2 = q + 1 := by omega
      have h1 : n * k + 2 * n = n * (q + 1) := by
        calc n * k + 2 * n = n * (k + 2) := by ring
          _ = n * (q + 1) := by rw [hk2]
      have h2 : a ^ 2 + b ^ 2 + c = n * k := by omega
      calc a ^ 2 + b ^ 2 + c = n * k := h2
        _ = (a * b) * k := by rw [hab]
        _ = k * a * b := by ring
    have hk_eq : k = c + 2 := classify_symm c k a b hc_cases ha_pos hb_pos hkab
    have hmod7 : (a : ZMod 7) * (b : ZMod 7) = 6 := by
      have h1 : (a : ZMod 7) * (b : ZMod 7) = (n : ZMod 7) := by
        rw [← Nat.cast_mul, hab]
      rw [h1]
      have hndiv : n = 7 * (n / 7) + 6 := by omega
      conv_lhs => rw [hndiv]
      push_cast
      have h7 : (7 : ZMod 7) = 0 := by decide
      rw [h7, zero_mul, zero_add]
    have hcast := congrArg (fun m : ℕ => (m : ZMod 7)) hkab
    rw [hk_eq] at hcast
    push_cast at hcast
    rcases hc_cases with hc1 | hc2
    · rw [hc1] at hcast
      norm_num at hcast
      exact mod7_no_sol_1 (a : ZMod 7) (b : ZMod 7) hmod7 hcast
    · rw [hc2] at hcast
      norm_num at hcast
      exact mod7_no_sol_2 (a : ZMod 7) (b : ZMod 7) hmod7 hcast
