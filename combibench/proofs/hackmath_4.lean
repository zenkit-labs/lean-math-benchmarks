import Mathlib

abbrev hackmath_4_solution : ℕ := 13

/--
How many people must be in a group for at least two of them to be born in the same month?
-/
theorem hackmath_4 : IsLeast {n | ∀ f : Fin n → Fin 12, ∃ a b, a ≠ b ∧ f a = f b} hackmath_4_solution := by
  constructor
  · intro f
    exact Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  · intro n hn
    change 13 ≤ n
    by_contra h
    have hlt : n < 13 := by omega
    have hle : n ≤ 12 := by omega
    let f : Fin n → Fin 12 := Fin.castLE hle
    obtain ⟨a, b, hab, heq⟩ := hn f
    apply hab
    apply Fin.ext
    have hv := congrArg Fin.val heq
    simpa [f] using hv
