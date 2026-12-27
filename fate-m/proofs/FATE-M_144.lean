import Mathlib

open Classical

/--
Let $G$ be a finite group, and let $H$ and $K$ be subgroups of $G$. Prove the following:
Suppose $H$ and $K$ are not equal, and both have order the same prime number $p$.
Then $H \cap K=\{e\}$.
-/
theorem inf_eq_bot_of_card_prime {G : Type} [Group G] [Fintype G] (p : ℕ) (H K : Subgroup G) [Fact p.Prime]
    (hH : Fintype.card H = p) (hK : Fintype.card K = p) (h : H ≠ K) :
    H ⊓ K = (⊥ : Subgroup G) := by
  have hLdvd : Nat.card ↥(H ⊓ K) ∣ p := by
    have hd := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ K ≤ H)
    simpa [Nat.card_eq_fintype_card, hH] using hd
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hLdvd with h1 | hp
  · exact Subgroup.card_eq_one.1 h1
  · exfalso
    have hLH : H ⊓ K = H := by
      apply Subgroup.eq_of_le_of_card_ge (inf_le_left : H ⊓ K ≤ H)
      rw [Nat.card_eq_fintype_card, hH, hp]
    have hLK : H ⊓ K = K := by
      apply Subgroup.eq_of_le_of_card_ge (inf_le_right : H ⊓ K ≤ K)
      rw [Nat.card_eq_fintype_card, hK, hp]
    exact h (hLH.symm.trans hLK)
