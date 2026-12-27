import Mathlib

/--
Prove that in a Boolean ring, every prime ideal is a maximal ideal.
-/
theorem BooleanRing.isMaximal_of_isPrime {R : Type*} [BooleanRing R] {I : Ideal R}
    (hi : I.IsPrime) : I.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    exact hi.ne_top' ((Ideal.eq_top_iff_one I).mpr h1)
  · intro J x hIJ hx hxJ
    have hmem : x * (1 + x) ∈ I := by
      rw [BooleanRing.mul_one_add_self x]
      exact I.zero_mem
    have h1x : 1 + x ∈ I := (hi.mem_or_mem hmem).resolve_left hx
    have hsum : x + (1 + x) ∈ J := J.add_mem hxJ (hIJ h1x)
    have hxadd : x + (1 + x) = (1 : R) := by
      rw [add_comm (1 : R) x, ← add_assoc, BooleanRing.add_self, zero_add]
    simpa [hxadd] using hsum