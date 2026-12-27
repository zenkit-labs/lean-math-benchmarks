import Mathlib

private lemma numDerangements_mod_two (n : ℕ) :
    numDerangements n % 2 = (n + 1) % 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [numDerangements_zero]
    | 1 => simp [numDerangements_one]
    | k + 2 =>
      have hk := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      rw [numDerangements_add_two, Nat.mul_mod, Nat.add_mod (numDerangements k), hk, hk1]
      have : ((k + 1) % 2 + (k + 1 + 1) % 2) % 2 = 1 := by omega
      rw [this]
      omega

/--
Prove that $D_{n}$ is an even number if and only if $n$ is an odd number.
-/
theorem brualdi_ch6_21 (n : ℕ) : Even (numDerangements n) ↔ Odd n := by
  rw [Nat.even_iff, Nat.odd_iff, numDerangements_mod_two]
  omega
