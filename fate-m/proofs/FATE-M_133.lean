import Mathlib

open Polynomial

/--
$\mathbb{Q}[x] /\left\langle x^{2}-5 x+6\right\rangle$ is not a field.
-/
theorem not_isField_quotient_ideal_span : ¬ IsField (ℚ[X] ⧸ Ideal.span {(X ^ 2 - 5 * X + 6 : ℚ[X])}) := by
  intro hF
  set I : Ideal ℚ[X] := Ideal.span {(X ^ 2 - 5 * X + 6 : ℚ[X])}
  letI : Field (ℚ[X] ⧸ I) := hF.toField
  set p : ℚ[X] := X ^ 2 - 5 * X + 6
  have hp : (X - 2) * (X - 3) = p := by
    simp [p]
    ring
  have hmul : (Ideal.Quotient.mk I (X - 2)) * (Ideal.Quotient.mk I (X - 3)) = 0 := by
    rw [← map_mul, hp]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.mem_span_singleton_self p)
  have hzero := mul_eq_zero.mp hmul
  rcases hzero with h2 | h3
  · have hmem : X - (2 : ℚ[X]) ∈ I := (Ideal.Quotient.eq_zero_iff_mem).1 h2
    rcases (Ideal.mem_span_singleton.1 hmem) with ⟨a, ha⟩
    have he := congrArg (fun f : ℚ[X] => eval (3 : ℚ) f) ha
    simp [p] at he
    norm_num at he
  · have hmem : X - (3 : ℚ[X]) ∈ I := (Ideal.Quotient.eq_zero_iff_mem).1 h3
    rcases (Ideal.mem_span_singleton.1 hmem) with ⟨a, ha⟩
    have he := congrArg (fun f : ℚ[X] => eval (2 : ℚ) f) ha
    simp [p] at he
    norm_num at he
