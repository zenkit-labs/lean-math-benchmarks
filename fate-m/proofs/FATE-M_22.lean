import Mathlib

/--
Prove that an algebraically closed field must be an infinite field.
-/
theorem infinite_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F] : Infinite F := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  haveI : Fintype F := Fintype.ofFinite F
  let q : Polynomial F := ∏ x : F, (Polynomial.X - Polynomial.C x)
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
  have hq_natDeg : q.natDegree = Fintype.card F := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
    simp [Polynomial.natDegree_X_sub_C]
  have hq_deg : q.degree = (Fintype.card F : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_natDeg]
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hdeg_lt : (1 : Polynomial F).degree < q.degree := by
    rw [Polynomial.degree_one, hq_deg]
    exact_mod_cast (by omega : (0 : ℕ) < Fintype.card F)
  let p : Polynomial F := q + 1
  have hp_deg : p.degree ≠ 0 := by
    rw [show p = q + 1 from rfl, Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt, hq_deg]
    intro h0
    have : Fintype.card F = 0 := by exact_mod_cast h0
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
  have hqr : Polynomial.eval r q = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have hpr : Polynomial.eval r p = 1 := by
    simp [p, hqr]
  rw [Polynomial.IsRoot.def, hpr] at hr
  exact one_ne_zero hr
