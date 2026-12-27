import Mathlib

/--
If $p$ is a prime, show that the only solutions of $x^{2} \equiv 1 \bmod p$ are $x \equiv$
$1 \bmod p$ or $x \equiv-1 \bmod p$.
-/
theorem pow_two_mod_prime_one {p : ℕ} [Fact p.Prime] (x : ℕ) :
    x ^ 2 ≡ 1 [MOD p] → x - 1 ≡ 0 [MOD p] ∨ x + 1 ≡ 0 [MOD p] := by
  intro h
  have hp : p.Prime := Fact.out
  have hZ : (x : ZMod p) ^ 2 = 1 := by
    have h' := (ZMod.natCast_eq_natCast_iff (x ^ 2) 1 p).2 h
    simpa using h'
  have hfac : ((x : ZMod p) - 1) * ((x : ZMod p) + 1) = 0 := by
    calc
      ((x : ZMod p) - 1) * ((x : ZMod p) + 1)
          = (x : ZMod p) ^ 2 - 1 := by ring
      _ = 0 := by rw [hZ]; ring
  rcases mul_eq_zero.mp hfac with hminus | hplus
  · left
    have hxZ : (x : ZMod p) = 1 := sub_eq_zero.mp hminus
    have hxge : 1 ≤ x := by
      by_contra hlt
      have hx0 : x = 0 := by omega
      subst x
      have hc : ((0 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hxZ
      have hm := (ZMod.natCast_eq_natCast_iff 0 1 p).1 hc
      have hm' : (0 : ℕ) % p = 1 % p := hm
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at hm'
      omega
    have hsub : ((x - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hxge]
      rw [hxZ]
      norm_num
    exact (ZMod.natCast_eq_natCast_iff (x - 1) 0 p).1 (by simpa using hsub)
  · right
    have hm : (((x + 1 : ℕ) : ZMod p) = 0) := by
      simpa using hplus
    exact (ZMod.natCast_eq_natCast_iff (x + 1) 0 p).1 (by simpa using hm)
