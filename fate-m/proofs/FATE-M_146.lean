import Mathlib

open Polynomial

/--
Suppose $R$ is a commutative ring. Prove that if $f(x)\in R[x]$ is a zero divisor, then exist $a\in R^*$ such that $af(x)=0$.
-/
theorem exists_nonzero_scalar_mul_zero_of_zeroDivisor {R : Type*} [CommRing R] (f : R[X]) (_ : f ≠ 0)
    (h : ∃ g : R[X], g ≠ 0 ∧ g * f = 0) : ∃ a : R, a ≠ 0 ∧ C a * f = 0 := by
  by_contra H
  have hfmem : f ∈ nonZeroDivisors R[X] := by
    rw [Polynomial.mem_nonZeroDivisors_iff]
    intro a ha
    rw [smul_eq_C_mul] at ha
    by_contra ha0
    exact H ⟨a, ha0, ha⟩
  obtain ⟨g, hg, hgf⟩ := h
  have hg0 : g = 0 := (mem_nonZeroDivisors_iff.mp hfmem) g hgf
  exact hg hg0
