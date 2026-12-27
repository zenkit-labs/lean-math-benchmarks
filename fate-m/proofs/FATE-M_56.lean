import Mathlib

/--
Show that $\mathbb{Z}_{p}$ has no proper nontrivial subgroups if $p$ is a prime number.
-/
theorem ZMod.subgroup_eq_bot_or_top_of_prime {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    (p : ℕ) [Fact p.Prime] (hGp : Fintype.card G = p) : H = ⊥ ∨ H = ⊤ := by
  have hdvd : Nat.card H ∣ p := by
    simpa [Nat.card_eq_fintype_card, hGp] using Subgroup.card_subgroup_dvd_card H
  rcases (Nat.dvd_prime (Fact.out (p := p.Prime))).mp hdvd with h1 | hp
  · exact Or.inl (Subgroup.card_eq_one.mp h1)
  · right
    apply Subgroup.eq_top_of_card_eq (H := H)
    simpa [Nat.card_eq_fintype_card, hGp] using hp
