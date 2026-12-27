import Mathlib

/--
Counterexample proving that the exact Lean formalization of FATE-M_42
(`orderOf_prod_lt_orderOf_mul`) is mathematically FALSE as stated.

Informal statement:
  Suppose (c, d) ∈ G × H, where c has order m and d has order n.
  If m and n are not relatively prime (hence have a common factor q > 1),
  then the order of (c, d) is less than m * n.

Formalization bug:
  The Lean statement omits finite-order hypotheses (`IsOfFinOrder c` / `IsOfFinOrder d`,
  or `0 < orderOf c` and `0 < orderOf d`).
  In Mathlib, an element of infinite order has junk value `orderOf c = 0`, and
  `Nat.gcd 0 2 = 2 > 1`. Taking `G = Multiplicative ℤ`, `c = Multiplicative.ofAdd 1`
  (`orderOf c = 0`) and `H = ℤˣ`, `d = -1` (`orderOf d = 2`), the hypothesis
  `(orderOf c).gcd (orderOf d) > 1` holds (`2 > 1`), while the RHS is
  `(orderOf c) * (orderOf d) = 0 * 2 = 0`, making `orderOf (c, d) < 0` impossible.
-/
theorem fate_m_42_counterexample :
    ¬ (∀ (G H : Type) [Group G] [Group H] (c : G) (d : H),
      (orderOf c).gcd (orderOf d) > 1 →
      orderOf (c, d) < (orderOf c) * (orderOf d)) := by
  intro hall
  let c : Multiplicative ℤ := Multiplicative.ofAdd 1
  let d : ℤˣ := -1
  have hc : orderOf c = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n hn hpow
    have h1 : (n : ℤ) = 0 := by
      simpa [c, Int.toAdd_pow] using congrArg Multiplicative.toAdd hpow
    omega
  have hd : orderOf d = 2 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hpos => ?_⟩
    interval_cases m
    decide
  have hgcd : (orderOf c).gcd (orderOf d) > 1 := by
    rw [hc, hd]
    decide
  have hlt := hall (Multiplicative ℤ) ℤˣ c d hgcd
  rw [hc, zero_mul] at hlt
  exact Nat.not_lt_zero _ hlt

theorem fate_m_42_corrected (G H : Type*) [Group G] [Group H] (c : G) (d : H)
    (hm : 0 < orderOf c) (hn : 0 < orderOf d)
    (h : (orderOf c).gcd (orderOf d) > 1) :
    orderOf (c, d) < (orderOf c) * (orderOf d) := by
  set m := orderOf c
  set n := orderOf d
  set l := Nat.lcm m n
  have hc : c ^ l = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left m n)
  have hd : d ^ l = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right m n)
  have hpair : (c, d) ^ l = 1 := by ext <;> simp [hc, hd]
  have hdvd : orderOf (c, d) ∣ l := orderOf_dvd_iff_pow_eq_one.mpr hpair
  have hlpos : 0 < l := Nat.lcm_pos hm hn
  have hle : orderOf (c, d) ≤ l := Nat.le_of_dvd hlpos hdvd
  have heq : m.gcd n * l = m * n := Nat.gcd_mul_lcm m n
  have hlt : l < m * n := by nlinarith
  exact lt_of_le_of_lt hle hlt

#print axioms fate_m_42_counterexample
#print axioms fate_m_42_corrected
