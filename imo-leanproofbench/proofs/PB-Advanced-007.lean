import Mathlib

open Polynomial

private lemma iter_symbolic (Q h f : ℝ[X]) (hf : h.comp f = Q.comp h) (k : ℕ) :
    ((fun p : ℝ[X] => Q.comp p)^[k] h).comp f =
      Q.comp ((fun p : ℝ[X] => Q.comp p)^[k] h) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [comp_assoc, ih, ← comp_assoc]

private lemma iter_deg (Q h : ℝ[X]) (hQ : Q.natDegree = 2) (hh : h.natDegree = 1) :
    ∀ k : ℕ, ((fun p : ℝ[X] => Q.comp p)^[k] h).natDegree = 2 ^ k := by
  intro k
  induction k with
  | zero => simpa using hh
  | succ k ih =>
      rw [Function.iterate_succ_apply', natDegree_comp, hQ, ih]
      ring

/--
Prove that there exist two real-coefficient polynomials $P(x)$ and $Q(x)$ satisfying the following condition:

(Condition) The degree of the polynomial $P(x)$ is at least 2024, the degree of $Q(x)$ is at least 2, and for any real number $x$, the following holds:

\[
P(Q(x)-x-1)=Q(P(x))
\]
-/
theorem PBAdvanced007 : ∃ P Q : ℝ[X],
    2024 ≤ P.natDegree ∧ 2 ≤ Q.natDegree ∧ P.comp (Q - X - 1) = Q.comp P := by
  let Q : ℝ[X] := X ^ 2 + C (7 / 2 : ℝ) * X
  let h : ℝ[X] := X - C (1 / 2 : ℝ)
  let f : ℝ[X] := Q - X - 1
  have hQdeg : Q.natDegree = 2 := by
    simp only [Q]
    compute_degree!
  have hhdeg : h.natDegree = 1 := by
    simp only [h]
    compute_degree!
  have hf : h.comp f = Q.comp h := by
    apply Polynomial.funext
    intro x
    simp [h, f, Q]
    ring
  let P : ℝ[X] := (fun p : ℝ[X] => Q.comp p)^[11] h
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · have := iter_deg Q h hQdeg hhdeg 11
    simp only [P]
    rw [this]
    norm_num
  · rw [hQdeg]
  · have := iter_symbolic Q h f hf 11
    simpa [P, f] using this
