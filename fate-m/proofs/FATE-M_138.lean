import Mathlib

/--
Prove that a finite $p$-group $G$ is simple if and only if $|G|=p$.
-/
theorem IsPGroup.isSimpleGroup_iff_card_eq_prime {G : Type*} [Group G] [Fintype G] {p : ℕ}
    [Fact (Nat.Prime p)] (h : IsPGroup p G) : IsSimpleGroup G ↔ Fintype.card G = p := by
  constructor
  · intro hG
    haveI : (Subgroup.center G).Normal := inferInstance
    have hcenter := hG.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance
    have hlt : (⊥ : Subgroup G) < Subgroup.center G := h.bot_lt_center
    have htop : Subgroup.center G = ⊤ := by
      rcases hcenter with hbot | htop
      · rw [hbot] at hlt
        exact absurd hlt (lt_irrefl ⊥)
      · exact htop
    letI : CommGroup G := { ‹Group G› with
      mul_comm := fun x y ↦ by
        have hx : x ∈ Subgroup.center G := by
          rw [htop]
          exact Subgroup.mem_top x
        exact (Subgroup.mem_center_iff.mp hx y).symm }
    have hprime : Nat.Prime (Nat.card G) := IsSimpleGroup.prime_card
    obtain ⟨n, hn⟩ := h.exists_card_eq
    have hprime_pow : Nat.Prime (p ^ n) := by simpa [← hn] using hprime
    have hn0 : n ≠ 0 := by
      rintro rfl
      norm_num at hprime_pow
    have hpdvd : p ∣ Nat.card G := by
      rw [hn]
      exact dvd_pow_self p hn0
    rcases hprime.eq_one_or_self_of_dvd p hpdvd with hp1 | hq
    · exact absurd hp1 (Fact.out : Nat.Prime p).ne_one
    · simpa [Nat.card_eq_fintype_card] using hq.symm
  · intro hcard
    exact isSimpleGroup_of_prime_card (p := p) (by simpa [Nat.card_eq_fintype_card] using hcard)
