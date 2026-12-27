import Mathlib

/--
Let $A$ be a normal subgroup of a group $G$, and suppose that $b \in G$ is an element of
prime order $p$, and that $b \notin A$. Show that $A \cap(b)=(e)$.
-/
theorem inf_zpowers_eq_bot_of_orderOr_prime {G : Type*} [Group G] (A : Subgroup G) [A.Normal]
    (b : G) (hb : (orderOf b).Prime) (h4 : b ∉ A) : A ⊓ (Subgroup.zpowers b) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  obtain ⟨hxA, hxzp⟩ := hx
  rcases (Subgroup.mem_zpowers_iff.mp hxzp) with ⟨k, rfl⟩
  by_contra hne
  have hbpow : b ^ (orderOf b : ℤ) = 1 := by
    rw [zpow_natCast, pow_orderOf_eq_one]
  have hpow : (b ^ k) ^ orderOf b = 1 := by
    rw [← zpow_natCast]
    calc
      (b ^ k) ^ (orderOf b : ℤ) = b ^ (k * (orderOf b : ℤ)) :=
        (zpow_mul b k (orderOf b : ℤ)).symm
      _ = b ^ ((orderOf b : ℤ) * k) := by rw [mul_comm]
      _ = (b ^ (orderOf b : ℤ)) ^ k := zpow_mul b (orderOf b : ℤ) k
      _ = 1 := by rw [hbpow, one_zpow]
  have hdiv : orderOf (b ^ k) ∣ orderOf b := orderOf_dvd_of_pow_eq_one hpow
  have hord_ne_one : orderOf (b ^ k) ≠ 1 := by
    intro h
    exact hne (orderOf_eq_one_iff.mp h)
  rcases (Nat.dvd_prime hb).mp hdiv with h1 | hp
  · exact hord_ne_one h1
  have hordx : orderOf (b ^ k) = orderOf b := hp
  haveI : Finite (Subgroup.zpowers b) := by
    apply (Nat.card_pos_iff.mp ?_).2
    rw [Nat.card_zpowers]
    exact Nat.pos_of_ne_zero hb.ne_zero
  have hle : Subgroup.zpowers (b ^ k) ≤ Subgroup.zpowers b := by
    rw [Subgroup.zpowers_le]
    exact (Subgroup.mem_zpowers_iff).mpr ⟨k, rfl⟩
  have hcard : Nat.card (Subgroup.zpowers b) ≤ Nat.card (Subgroup.zpowers (b ^ k)) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, ← hordx]
  have heq : Subgroup.zpowers (b ^ k) = Subgroup.zpowers b :=
    Subgroup.eq_of_le_of_card_ge hle hcard
  apply h4
  have hleA : Subgroup.zpowers (b ^ k) ≤ A :=
    (Subgroup.zpowers_le (g := b ^ k) (H := A)).mpr hxA
  have hb_mem : b ∈ Subgroup.zpowers (b ^ k) := by
    rw [heq]
    exact Subgroup.mem_zpowers b
  exact hleA hb_mem
