import Mathlib

open Polynomial

/--
If $D$ is an integral domain but not a field, then the polynomial ring $D[x]$ is not a principal
ideal domain (PID).
-/
theorem Polynomial.not_isPrincipalIdealRing {D : Type*} [CommRing D] [IsDomain D] (not_field : ¬ IsField D) : ¬ (IsPrincipalIdealRing D[X]) := by
  intro hpid
  have ha_ex : ∃ a : D, a ≠ 0 ∧ ∀ b : D, a * b ≠ 1 := by
    by_contra h
    push_neg at h
    exact not_field ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun ha => h _ ha⟩
  rcases ha_ex with ⟨a, ha0, hna⟩
  let I : Ideal D[X] := Ideal.span {C a, X}
  haveI : I.IsPrincipal := hpid.principal I
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span ({g} : Set D[X]) at hg
  have hCa : C a ∈ Ideal.span ({g} : Set D[X]) := by
    rw [← hg]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hX : (X : D[X]) ∈ Ideal.span ({g} : Set D[X]) := by
    rw [← hg]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hCa
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hX
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hr
    exact X_ne_zero hr
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    exact C_ne_zero.mpr ha0 hk
  have hdegCa : (C a : D[X]).natDegree = g.natDegree + k.natDegree := by
    rw [hk, natDegree_mul hg0 hk0]
  rw [natDegree_C] at hdegCa
  have hdg0 : g.natDegree = 0 := by omega
  have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hdg0
  have hunit_coeff : (1 : D) = g.coeff 0 * r.coeff 1 := by
    have hcoeff := congrArg (fun p : D[X] => p.coeff 1) hr
    dsimp only at hcoeff
    rw [coeff_X_one, hgC, coeff_C_mul] at hcoeff
    exact hcoeff
  have h1_mem : (1 : D[X]) ∈ I := by
    rw [hg]
    refine Ideal.mem_span_singleton.mpr ⟨C (r.coeff 1), ?_⟩
    rw [hgC, ← C_mul, ← hunit_coeff, map_one]
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp h1_mem
  have heval := congrArg (Polynomial.eval (0 : D)) hpq
  rw [eval_add, eval_mul, eval_mul, eval_C, eval_X, eval_one, mul_zero, add_zero] at heval
  exact hna (p.eval 0) (by rw [mul_comm, heval])
