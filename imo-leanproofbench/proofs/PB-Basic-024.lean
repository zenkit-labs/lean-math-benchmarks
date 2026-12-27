import Mathlib

/-
Find all non-negative integers $a, b, c$ such that $20^a + b^4=2024^c$

-/
private lemma no_mod11 (a b : ℕ) :
    (20 : ZMod 11) ^ a + (b : ZMod 11) ^ 4 ≠ 0 := by
  have h20 : (20 : ZMod 11) = 9 := by decide
  have h95 : (9 : ZMod 11) ^ 5 = 1 := by decide
  have hpow : (20 : ZMod 11) ^ a = (9 : ZMod 11) ^ (a % 5) := by
    conv_lhs => rw [h20, ← Nat.div_add_mod a 5, pow_add, pow_mul, h95, one_pow, one_mul]
  rw [hpow]
  have hfin : ∀ r : Fin 5, ∀ x : ZMod 11, (9 : ZMod 11) ^ r.val + x ^ 4 ≠ 0 := by decide
  exact hfin ⟨a % 5, Nat.mod_lt a (by omega)⟩ (b : ZMod 11)

theorem PBBasic024 :
    {(a, b, c) : ℕ × ℕ × ℕ | 20 ^ a + b ^ 4 = 2024 ^ c}
      = {(0, 0, 0)} := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hc : c = 0 := by
      by_contra hc
      have hz : (20 : ZMod 11) ^ a + (b : ZMod 11) ^ 4 = (2024 : ZMod 11) ^ c := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod 11)) h
        push_cast at hcast
        exact hcast
      have h2024 : (2024 : ZMod 11) = 0 := by decide
      rw [h2024, zero_pow hc] at hz
      exact no_mod11 a b hz
    subst hc
    simp only [pow_zero] at h
    have ha : a = 0 := by
      by_contra ha
      have hapos : 1 ≤ a := Nat.pos_of_ne_zero ha
      have hle : 20 ≤ 20 ^ a := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 20) hapos
      omega
    subst ha
    norm_num at h
    exact ⟨rfl, h, rfl⟩
  · intro h
    rcases h with ⟨rfl, rfl, rfl⟩
    norm_num
