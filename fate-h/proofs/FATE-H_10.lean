import Mathlib

/- prove that the last two digits of $3^{3^{100}} is 03-/
theorem three_pow_three_pow_mod_100 : 3 ^ (3 ^ 100) % 100 = 3 := by
  have h20 : (3 : ZMod 100) ^ 20 = 1 := by
    decide
  have h100 : (3 ^ 100) ≡ 1 [MOD 20] := by
    have h4 : 3 ^ 4 ≡ 1 [MOD 20] := by
      norm_num [Nat.ModEq]
    have h := h4.pow 25
    simpa [pow_mul] using h
  have h100mod : (3 ^ 100) % 20 = 1 := by
    simpa [Nat.ModEq] using h100
  have hz : (3 : ZMod 100) ^ (3 ^ 100) = 3 := by
    calc
      (3 : ZMod 100) ^ (3 ^ 100)
          = (3 : ZMod 100) ^ ((3 ^ 100) % 20) := by
              exact pow_eq_pow_mod (3 ^ 100) h20
      _ = (3 : ZMod 100) ^ 1 := by rw [h100mod]
      _ = 3 := by simp
  have hmod : 3 ^ (3 ^ 100) ≡ 3 [MOD 100] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hz
  simpa [Nat.ModEq] using hmod
