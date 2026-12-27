import Mathlib

open Classical

/--
If $|G|=p^{3}$ and $|Z(G)| \geq p^{2}$, prove that $G$ is abelian.
-/
theorem commutative_of_center_card_eq_prime_pow_three {G : Type*} {p : ℕ} [Group G] [Fintype G]
    (pp : p.Prime) (p3 : Fintype.card G = p ^ 3) (p2 : Fintype.card (Subgroup.center G) ≥ p ^ 2) :
    ∀ a b : G, a * b = b * a := by
  let Z := Subgroup.center G
  have hmul : Fintype.card (G ⧸ Z) * Fintype.card Z = p ^ 3 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    simp only [Nat.card_eq_fintype_card, p3] at h
    exact h.symm
  have hdvd : Fintype.card (G ⧸ Z) ∣ p ^ 3 := ⟨Fintype.card Z, hmul.symm⟩
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow pp).mp hdvd
  have hle_p : Fintype.card (G ⧸ Z) ≤ p := by
    have h1 : Fintype.card (G ⧸ Z) * p ^ 2 ≤ p * p ^ 2 := by
      calc Fintype.card (G ⧸ Z) * p ^ 2
          ≤ Fintype.card (G ⧸ Z) * Fintype.card Z := Nat.mul_le_mul_left _ p2
        _ = p ^ 3 := hmul
        _ = p * p ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos pp.pos 2)
  have hk_le1 : k ≤ 1 := by
    have : p ^ k ≤ p ^ 1 := by simpa [hk] using hle_p
    exact (Nat.pow_le_pow_iff_right pp.one_lt).mp this
  have hcyc : IsCyclic (G ⧸ Z) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le1 with rfl | rfl
    · have : Subsingleton (G ⧸ Z) :=
        Fintype.card_le_one_iff_subsingleton.mp (by simpa using hk.le)
      exact isCyclic_of_subsingleton
    · haveI : Fact p.Prime := ⟨pp⟩
      exact isCyclic_of_prime_card (by simpa using hk)
  exact commutative_of_cyclic_center_quotient (QuotientGroup.mk' Z) (by simp [Z])
