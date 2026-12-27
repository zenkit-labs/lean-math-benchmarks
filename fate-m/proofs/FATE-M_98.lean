import Mathlib

open Classical

/--
Prove that a group of order $p^{2}, p$ a prime, has a normal subgroup of order $p$.
-/
theorem exist_subgroup_normal_of_card_prime_pow_two {G : Type*} {p : ℕ} [Group G] [Fintype G]
    (pp : p.Prime) (ord : Fintype.card G = p ^ 2) :
    ∃ P : Subgroup G, (P.Normal) ∧ (Fintype.card P = p) := by
  haveI : Fact p.Prime := ⟨pp⟩
  have hG : Nat.card G = p ^ 2 := by rw [Nat.card_eq_fintype_card, ord]
  have hpG : IsPGroup p G := IsPGroup.of_card hG
  haveI : Nontrivial G :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [ord]; nlinarith [pp.two_le])
  let Z := Subgroup.center G
  have hZ_gt1 : 1 < Fintype.card Z :=
    Fintype.one_lt_card_iff_nontrivial.mpr hpG.center_nontrivial
  have hmul : Fintype.card (G ⧸ Z) * Fintype.card Z = p ^ 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    simp only [Nat.card_eq_fintype_card, ord] at h
    exact h.symm
  have hdvd : Fintype.card (G ⧸ Z) ∣ p ^ 2 := ⟨Fintype.card Z, hmul.symm⟩
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow pp).mp hdvd
  have hlt : Fintype.card (G ⧸ Z) < p ^ 2 := by
    have hpos : 0 < Fintype.card (G ⧸ Z) := Fintype.card_pos
    nlinarith
  have hk_le1 : k ≤ 1 := by
    rw [hk] at hlt
    have hk_lt2 : k < 2 := (Nat.pow_lt_pow_iff_right pp.one_lt).mp hlt
    omega
  have hcyc : IsCyclic (G ⧸ Z) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le1 with rfl | rfl
    · have : Subsingleton (G ⧸ Z) :=
        Fintype.card_le_one_iff_subsingleton.mp (by simpa using hk.le)
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card (by simpa using hk)
  have hcomm : ∀ a b : G, a * b = b * a :=
    commutative_of_cyclic_center_quotient (QuotientGroup.mk' Z) (by simp [Z])
  have hdvd_p : p ∣ Fintype.card G := by
    rw [ord]
    exact dvd_pow_self p (by decide)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd_p
  refine ⟨Subgroup.zpowers g, ?_, ?_⟩
  · refine ⟨fun n hn x => ?_⟩
    rw [hcomm x n, mul_inv_cancel_right]
    exact hn
  · rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg]
