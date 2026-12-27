import Mathlib

/--
If $G$ is a finite group where every non-identity element is a generator of $G$,
show that the order of $G$ is prime or $1$.
-/
theorem card_prime_or_one_of_generator {G : Type*} [Group G] [Fintype G]
    (h : ∀ x : G, x ≠ 1 → Subgroup.zpowers x = ⊤) :
    (Fintype.card G).Prime ∨ Fintype.card G = 1 := by
  by_cases hn1 : Fintype.card G = 1
  · exact Or.inr hn1
  · left
    obtain ⟨x, hxne⟩ : ∃ x : G, x ≠ 1 := by
      by_contra hnone
      push_neg at hnone
      exact hn1 ((Fintype.card_eq_one_iff).mpr ⟨1, fun y => hnone y⟩)
    have hxorder : orderOf x = Fintype.card G := by
      have h1 : Nat.card (Subgroup.zpowers x) = orderOf x := Nat.card_zpowers x
      rw [h x hxne, Subgroup.card_top, Nat.card_eq_fintype_card] at h1
      exact h1.symm
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨d, hd⟩ := hpdvd
    rw [hd] at hn1 hxorder ⊢
    by_cases hd1 : d = 1
    · subst d
      simpa using hp
    · exfalso
      have hprodpos : 0 < p * d := by
        have hpc := Fintype.card_pos (α := G)
        rwa [hd] at hpc
      have hdpos : 0 < d := Nat.pos_of_ne_zero fun hd0 => by
        rw [hd0, mul_zero] at hprodpos
        exact (lt_irrefl 0) hprodpos
      have hdvd : d ∣ p * d := dvd_mul_left d p
      have horder_d : orderOf x ≠ 0 := by
        rw [hxorder]
        exact Nat.mul_ne_zero hp.ne_zero (Nat.pos_iff_ne_zero.mp hdpos)
      have hpoword : orderOf (x ^ p) = d := by
        have htmp := orderOf_pow_orderOf_div (x := x) (n := d) horder_d (by
          rw [hxorder]; exact hdvd)
        rw [hxorder] at htmp
        have hdiv : p * d / d = p := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_cancel_left p hdpos
        rwa [hdiv] at htmp
      have hyne : x ^ p ≠ 1 := by
        intro hy
        have h1 : orderOf (x ^ p) = 1 := by rw [hy, orderOf_one]
        exact hd1 (hpoword.symm.trans h1)
      have hcardy : Nat.card (Subgroup.zpowers (x ^ p)) = p * d := by
        rw [h (x ^ p) hyne, Subgroup.card_top, Nat.card_eq_fintype_card, hd]
      rw [Nat.card_zpowers, hpoword] at hcardy
      have hdlt : d < p * d := by
        have hle : d + d ≤ p * d := by
          calc d + d = 2 * d := by ring
            _ ≤ p * d := Nat.mul_le_mul_right d hp.two_le
        exact lt_of_lt_of_le (by omega) hle
      exact (Nat.ne_of_lt hdlt) hcardy
