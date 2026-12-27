import Mathlib

local instance (p : Nat.Primes) : NeZero p.1 := ⟨p.2.ne_zero⟩
local instance (p : Nat.Primes) : IsDomain (ZMod p) := @ZMod.instIsDomain p ⟨p.2⟩

/-- Counterexample showing `FATE-X_23` (`ratio_tendsto_one_of_irreducible`) is false as stated:
the constant polynomial `f = Polynomial.C (2 : ℤ)` is irreducible in `ℤ[X]` (since `2` is prime in `ℤ`),
yet `(Polynomial.C 2).rootSet (ZMod p) = ∅` for every prime `p`, so the ratio is identically `0`
and its right limit at `1` is `0 ≠ 1`. -/
theorem not_ratio_tendsto_one_of_irreducible :
    ¬ (∀ (f : Polynomial ℤ), Irreducible f →
      Function.rightLim
        (fun (s : ℝ) ↦
          (tsum (fun p : Nat.Primes ↦ (f.rootSet (ZMod p)).ncard * ((p : ℝ) ^ (-s)))) /
          (tsum (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s)))) 1 = 1) := by
  intro h
  have h2 : Irreducible (Polynomial.C (2 : ℤ)) :=
    (Polynomial.prime_C_iff.mpr Int.prime_two).irreducible
  have hlim := h (Polynomial.C (2 : ℤ)) h2
  have hfun :
      (fun (s : ℝ) ↦
        (tsum (fun p : Nat.Primes ↦ ((Polynomial.C (2 : ℤ)).rootSet (ZMod p)).ncard * ((p : ℝ) ^ (-s)))) /
        (tsum (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s)))) = fun _ ↦ (0 : ℝ) := by
    funext s
    have hroot : ∀ p : Nat.Primes, ((Polynomial.C (2 : ℤ)).rootSet (ZMod p)).ncard = 0 := fun p => by
      rw [Polynomial.rootSet_C, Set.ncard_empty]
    simp only [hroot, Nat.cast_zero, zero_mul, tsum_zero, zero_div]
  rw [hfun] at hlim
  have hne : nhdsWithin (1 : ℝ) (Set.Ioi 1) ≠ ⊥ :=
    (nhdsWithin_Ioi_neBot (le_refl (1 : ℝ))).ne
  have h0 : Function.rightLim (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 :=
    rightLim_eq_of_tendsto hne tendsto_const_nhds
  linarith

#print axioms not_ratio_tendsto_one_of_irreducible
