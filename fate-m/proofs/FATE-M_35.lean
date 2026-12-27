import Mathlib

open ComplexConjugate

/--
Prove that the set of complex numbers fixed conjugation is the set of real numbers
-/
theorem conj_fixedPoint_eq : {z : ℂ | conj z = z} = {z : ℂ | ∃ (x : ℝ), z = x} := by
  ext z
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    have him : -z.im = z.im := by
      simpa using congrArg Complex.im h
    have hzero : z.im = 0 := by linarith
    refine ⟨z.re, ?_⟩
    apply Complex.ext <;> simp [hzero]
  · rintro ⟨x, rfl⟩
    simp
