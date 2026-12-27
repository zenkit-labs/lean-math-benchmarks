import Mathlib

open Polynomial
/--Let $K$ be a finite extension of a field $F$, and let $f(x) \in K[x]$. Prove that there exists a
nonzero polynomial $g(x) \in K[x]$ such that $f(x)g(x) \in F[x]$.-/
theorem exists_mul_eq_map_algebraMap {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (f : K[X]) : ∃ g ≠ 0, ∃ h : F[X], f * g = h.map (algebraMap F K) := by
  by_cases hf : f = 0
  · exact ⟨1, one_ne_zero, 0, by simp [hf]⟩
  let a : K := f.leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  let q : K[X] := C a⁻¹ * f
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ ha
  by_cases hq1 : q = 1
  · refine ⟨C a⁻¹, by simp [ha], 1, ?_⟩
    rw [mul_comm]
    simpa [q] using hq1
  let I : Ideal K[X] := Ideal.span ({f} : Set K[X])
  have hI_eq : I = Ideal.span ({q} : Set K[X]) := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨C a, ?_⟩
      dsimp only [q]
      rw [mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, map_one, one_mul]
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨C a⁻¹, by dsimp only [q]; ring⟩
  let A := K[X] ⧸ I
  let mk : K[X] →ₐ[K] A := Ideal.Quotient.mkₐ K I
  have hfinK : Module.Finite K A := by
    classical
    rw [Module.finite_def]
    let S : Finset A := Finset.univ.image (fun i : Fin q.natDegree => mk (X ^ (i : ℕ)))
    refine ⟨S, ?_⟩
    rw [eq_top_iff]
    intro x _
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    let r : K[X] := p %ₘ q
    have hpr : Ideal.Quotient.mk I p = Ideal.Quotient.mk I r := by
      rw [Ideal.Quotient.eq, hI_eq, Ideal.mem_span_singleton]
      have hdiv := Polynomial.modByMonic_add_div p hq_monic
      refine ⟨p /ₘ q, ?_⟩
      linear_combination -hdiv
    rw [hpr]
    change mk r ∈ Submodule.span K (S : Set A)
    by_cases hr0 : r = 0
    · rw [hr0, map_zero]
      exact Submodule.zero_mem _
    · have hr_deg : r.natDegree < q.natDegree := Polynomial.natDegree_modByMonic_lt p hq_monic hq1
      rw [r.as_sum_range_C_mul_X_pow]
      rw [map_sum]
      refine Submodule.sum_mem _ ?_
      intro i hi
      rw [Finset.mem_range] at hi
      have hiq : i < q.natDegree := lt_of_lt_of_le hi hr_deg
      rw [map_mul]
      have hC : mk (C (r.coeff i)) = algebraMap K A (r.coeff i) := mk.commutes (r.coeff i)
      rw [hC, ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨⟨i, hiq⟩, rfl⟩
  haveI : Module.Finite K A := hfinK
  haveI : Module.Finite F A := Module.Finite.trans K A
  haveI : Algebra.IsIntegral F A := Algebra.IsIntegral.of_finite F A
  let α : A := mk X
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  rcases hα_int with ⟨h, hh_monic, hh_eval⟩
  have hhK_eval : aeval α (h.map (algebraMap F K)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact hh_eval
  have haeval_mk : ∀ p : K[X], aeval α p = mk p := by
    intro p
    induction p using Polynomial.induction_on' with
    | h_add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, hp₁, hp₂]
    | h_monomial n c =>
      simp only [aeval_monomial, α]
      rw [← mk.commutes c, ← map_pow, ← map_mul, Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
  have hmk0 : Ideal.Quotient.mk I (h.map (algebraMap F K)) = 0 := by
    change mk (h.map (algebraMap F K)) = 0
    rw [← haeval_mk, hhK_eval]
  rw [Ideal.Quotient.eq_zero_iff_mem] at hmk0
  rw [Ideal.mem_span_singleton] at hmk0
  rcases hmk0 with ⟨g, hg⟩
  have hhK_ne : h.map (algebraMap F K) ≠ 0 := by
    intro h0
    exact hh_monic.ne_zero (Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective (by simpa using h0))
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hhK_ne
    rw [hg, h0, mul_zero]
  exact ⟨g, hg_ne, h, hg.symm⟩
