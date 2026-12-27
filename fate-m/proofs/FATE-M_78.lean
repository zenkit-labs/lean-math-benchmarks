import Mathlib

/--
Let $G$ be a group of order $p^{2}$, where $p$ is prime.
Show that every proper subgroup of $G$ is cyclic.
-/
theorem Subgroup.isCyclic_of_card_eq_primt_pow_two {G : Type*} [Group G] [Fintype G] (p : ℕ)
    (hp : Nat.Prime p) (h : Fintype.card G = p ^ 2) : ∀ H : Subgroup G, H < ⊤ → IsCyclic H := by
  intro H hH
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hHne : H ≠ ⊤ := ne_of_lt hH
  have hcardG : Nat.card G = p ^ 2 := by rw [Nat.card_eq_fintype_card, h]
  have hdvd : Nat.card H ∣ p ^ 2 := by
    simpa [h] using Subgroup.card_subgroup_dvd_card H
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hklt : k < 2 := by
    by_contra hkge
    have hk_eq : k = 2 := by omega
    have hcardH : Nat.card H = p ^ 2 := by rw [hk, hk_eq]
    exact hHne (Subgroup.eq_top_of_card_eq H (by rw [hcardH, hcardG]))
  interval_cases k
  · have hcardH : Nat.card H = 1 := by simpa using hk
    have hbot : H = ⊥ := Subgroup.eq_bot_of_card_eq H hcardH
    rw [hbot]
    infer_instance
  · have hcardH : Nat.card H = p := by simpa using hk
    exact isCyclic_of_prime_card hcardH
