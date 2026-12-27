import Mathlib

/--
Suppose $|G|=p^2q$ where $p>q$ are primes. Let $P$ be a Sylow $p$-subgroup of $G$, then $P\lhd G$.
-/
theorem Sylow.normal_of_card_eq_p_pow_two_q {G : Type} [Group G] [Fintype G]
    {p q : ℕ} (pp : Nat.Prime p) (pq : Nat.Prime q)
    (h₁ : Fintype.card G = p ^ 2 * q) (h₂ : q < p) (P : Sylow p G): P.Normal := by
  haveI : Fact p.Prime := ⟨pp⟩
  have hG : Nat.card G = p ^ 2 * q := by rw [Nat.card_eq_fintype_card, h₁]
  have hidx_dvd_G : (P : Subgroup G).index ∣ p ^ 2 * q := by
    refine ⟨Nat.card (P : Subgroup G), ?_⟩
    rw [Subgroup.index_mul_card, hG]
  have hcop : Nat.Coprime (P : Subgroup G).index (p ^ 2) :=
    ((pp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left 2).symm
  have hidx_dvd_q : (P : Subgroup G).index ∣ q :=
    hcop.dvd_of_dvd_mul_left hidx_dvd_G
  have hsylow_dvd_q : Nat.card (Sylow p G) ∣ q :=
    (Sylow.card_dvd_index P).trans hidx_dvd_q
  have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hcard_one : Nat.card (Sylow p G) = 1 := by
    rcases (Nat.dvd_prime pq).mp hsylow_dvd_q with h | h
    · exact h
    · exfalso
      rw [h] at hmod
      change q % p = 1 % p at hmod
      rw [Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt pp.one_lt] at hmod
      exact pq.ne_one hmod
  rw [Sylow.card_eq_index_normalizer P, Subgroup.index_eq_one,
      Subgroup.normalizer_eq_top_iff] at hcard_one
  exact hcard_one
