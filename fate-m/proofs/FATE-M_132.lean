import Mathlib

/--
Show that a ring $R$ has no nonzero nilpotent element if and only if 0 is the only solution
of $x^{2}=0$ in $R$.
-/
theorem has_no_nilpotent_iff_zero_of_pow_two_zero {R : Type*} [Ring R] :
    (∀ x : R, ∀ k : ℕ, x ≠ 0 → x ^ k ≠ 0) ↔ (∀ x : R, x ^ 2 = 0 → x = 0) := by
  constructor
  · intro h x hx
    by_contra hne
    exact h x 2 hne hx
  · intro h x k hx
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      match k with
      | 0 =>
        have h1 : (1 : R) = 0 := by simpa using hk
        have hx0 : x = 0 := by
          calc x = x * 1 := (mul_one x).symm
            _ = x * 0 := by rw [h1]
            _ = 0 := mul_zero x
        exact hx hx0
      | 1 =>
        exact hx (by simpa using hk)
      | n + 2 =>
        rcases Nat.even_or_odd (n + 2) with hm | hm
        · rcases hm with ⟨m, hm⟩
          have hsq : (x ^ m) ^ 2 = 0 := by
            rw [← pow_mul]
            rw [show m * 2 = n + 2 by omega]
            exact hk
          have hxm : x ^ m = 0 := h (x ^ m) hsq
          exact (ih m (by omega)) hxm
        · rcases hm with ⟨m, hm⟩
          have hk1 : x ^ (n + 2 + 1) = 0 := by
            rw [pow_succ, hk, zero_mul]
          have hsq : (x ^ (m + 1)) ^ 2 = 0 := by
            rw [← pow_mul]
            rw [show (m + 1) * 2 = n + 2 + 1 by omega]
            exact hk1
          have hxm : x ^ (m + 1) = 0 := h (x ^ (m + 1)) hsq
          exact (ih (m + 1) (by omega)) hxm
