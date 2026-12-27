import Mathlib

open MeasureTheory ProbabilityTheory ENNReal

noncomputable abbrev hackmath_5_solution : ENNReal := (1 / 2 : ENNReal)

/--
There are 10 red marbles, 6 green marbles, and 4 blue marbles in a box. What is the probability of picking the next red marble?
-/
theorem hackmath_5 : uniformOn (Ω := (Fin 20)) ⊤ {i | i.1 < 10} = hackmath_5_solution := by
  rw [Set.top_eq_univ, uniformOn_univ]
  have hcount : Measure.count {i : Fin 20 | i.1 < 10} = 10 := by
    rw [Measure.count_apply (MeasurableSet.of_discrete)]
    rw [Set.encard_eq_coe_toFinset_card]
    have hc : ({i : Fin 20 | i.1 < 10} : Set (Fin 20)).toFinset.card = 10 := by
      have heq : ({i : Fin 20 | i.1 < 10} : Set (Fin 20)).toFinset =
          Finset.univ.filter (fun i : Fin 20 => i.1 < 10) := by
        ext i; simp
      rw [heq]
      decide
    rw [hc]
    norm_num
  rw [hcount]
  simp only [Fintype.card_fin, Nat.cast_ofNat, hackmath_5_solution]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one]
  rw [show (20 : ENNReal) = 2 * 10 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
