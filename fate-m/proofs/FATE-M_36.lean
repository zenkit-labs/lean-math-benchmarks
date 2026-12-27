import Mathlib

/--
Assume $R$ is commutative. Prove that if $P$ is a prime ideal of $R$ and $P$ contains no zero
divisors then $R$ is an integral domain.
-/
theorem isDomain_of_ideal_isPrime_noZeroDivisors {R : Type*} [CommRing R]
    {P : Ideal R} [Nontrivial P] (_ : P.IsPrime)
    (hz : ∀ a : P, ∀ b : R, a * b = 0 → a = 0 ∨ b = 0) : IsDomain R := by
  have hP : P.IsPrime := ‹P.IsPrime›
  haveI hR : Nontrivial R := by
    obtain ⟨p, hp⟩ := exists_ne (0 : P)
    refine ⟨⟨(p : R), 0, ?_⟩⟩
    intro h
    apply hp
    exact Subtype.ext h
  haveI hNZ : NoZeroDivisors R := by
    refine ⟨fun {a b} hab => ?_⟩
    have hmem : a * b ∈ P := by
      rw [hab]
      exact P.zero_mem
    rcases hP.mem_or_mem hmem with ha | hb
    · rcases hz ⟨a, ha⟩ b (by simpa using hab) with h0 | h0
      · exact Or.inl (congrArg Subtype.val h0)
      · exact Or.inr h0
    · rcases hz ⟨b, hb⟩ a (by simpa [mul_comm] using hab) with h0 | h0
      · exact Or.inr (congrArg Subtype.val h0)
      · exact Or.inl h0
  exact IsDomain.mk
