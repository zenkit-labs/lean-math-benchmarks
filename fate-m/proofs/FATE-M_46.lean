import Mathlib

open Polynomial

/--
Suppose $a(x)$ and $b(x)$ have degree $ < n$. If $a(c)=b(c)$ for $n$ values of $c$,
prove that $a(x)=b(x)$.
-/
theorem Polynomial.eq_of_roots_eq {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (a b : R[X])
    (ha : degree a < n) (hb : degree b < n) (hc : Multiset.card (roots (a - b)) = n) : a = b := by
  by_contra hne
  have h : a - b ≠ 0 := sub_ne_zero_of_ne hne
  have h1 : (Multiset.card (roots (a - b)) : WithBot ℕ) ≤ degree (a - b) := card_roots h
  have h2 : degree (a - b) ≤ max (degree a) (degree b) := degree_sub_le a b
  have h3 : max (degree a) (degree b) < (n : WithBot ℕ) := max_lt ha hb
  have h4 : (n : WithBot ℕ) ≤ degree (a - b) := by
    rw [← hc]
    exact h1
  exact (not_lt_of_ge h4) (lt_of_le_of_lt h2 h3)
