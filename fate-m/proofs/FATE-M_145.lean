import Mathlib

/--
Prove that the order of any $p$-group is a power of $p$.
-/
theorem IsPGroup.card_eq_pow {p : ℕ} {G : Type*} [h₁ : Group G] [Fact (Nat.Prime p)]
    [h₂ : Fintype G] (h : IsPGroup p G) : ∃ n : ℕ, Fintype.card G = p ^ n := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p) (G := G)).mp h
  exact ⟨n, by simpa [Nat.card_eq_fintype_card] using hn⟩