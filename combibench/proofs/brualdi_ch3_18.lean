import Mathlib

private lemma quadrant_coord_diff_le_one
    {x y x' y' : ℝ}
    (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (hy0 : 0 ≤ y) (hy2 : y ≤ 2)
    (hx'0 : 0 ≤ x') (hx'2 : x' ≤ 2)
    (hy'0 : 0 ≤ y') (hy'2 : y' ≤ 2)
    (hq :
      (if x ≤ 1 then (if y ≤ 1 then (0 : Fin 4) else 1)
       else (if y ≤ 1 then 2 else 3)) =
      (if x' ≤ 1 then (if y' ≤ 1 then (0 : Fin 4) else 1)
       else (if y' ≤ 1 then 2 else 3))) :
    |x - x'| ≤ 1 ∧ |y - y'| ≤ 1 := by
  by_cases hx : x ≤ 1 <;> by_cases hy : y ≤ 1 <;>
  by_cases hx' : x' ≤ 1 <;> by_cases hy' : y' ≤ 1 <;>
  simp [hx, hy, hx', hy'] at hq
  all_goals
    first
    | contradiction
    | (constructor <;> rw [abs_le] <;> constructor <;> linarith)

/--
Prove that of any five points chosen within a square of side length 2 , there are two whose distance apart is at most $\sqrt{2}$.
-/
theorem brualdi_ch3_18
    (points : Fin 5 → (EuclideanSpace ℝ (Fin 2)))
    (h_points : ∀ i, 0 ≤ ((points i) 0) ∧ ((points i) 0) ≤ 2 ∧ 0 ≤ ((points i) 1) ∧ ((points i) 1) ≤ 2) :
    ∃ i j, i ≠ j ∧ dist (points i) (points j) ≤ √2 := by
  let q : Fin 5 → Fin 4 := fun k =>
    if (points k) 0 ≤ 1 then
      if (points k) 1 ≤ 1 then 0 else 1
    else
      if (points k) 1 ≤ 1 then 2 else 3
  obtain ⟨i, j, hij, hq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt q (by norm_num : Fintype.card (Fin 4) < Fintype.card (Fin 5))
  have hi := h_points i
  have hj := h_points j
  obtain ⟨hi0, hi2, hi1_0, hi1_2⟩ := hi
  obtain ⟨hj0, hj2, hj1_0, hj1_2⟩ := hj
  have hdiff := quadrant_coord_diff_le_one
    (x := (points i) 0) (y := (points i) 1)
    (x' := (points j) 0) (y' := (points j) 1)
    hi0 hi2 hi1_0 hi1_2 hj0 hj2 hj1_0 hj1_2 hq
  have hd0 : dist ((points i) 0) ((points j) 0) ≤ 1 := by
    rw [Real.dist_eq]
    exact hdiff.1
  have hd1 : dist ((points i) 1) ((points j) 1) ≤ 1 := by
    rw [Real.dist_eq]
    exact hdiff.2
  refine ⟨i, j, hij, ?_⟩
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]
  have hsq0 : dist ((points i) 0) ((points j) 0) ^ 2 ≤ 1 := by
    nlinarith [dist_nonneg (x := (points i) 0) (y := (points j) 0)]
  have hsq1 : dist ((points i) 1) ((points j) 1) ^ 2 ≤ 1 := by
    nlinarith [dist_nonneg (x := (points i) 1) (y := (points j) 1)]
  linarith
