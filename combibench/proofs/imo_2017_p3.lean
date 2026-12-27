import Mathlib

abbrev imo_2017_p3_solution : Bool := false

/--
A hunter and an invisible rabbit play a game in the Euclidean plane. The rabbit's starting point, $A_0$, and the hunter's starting point, $B_0$, are the same. After $n-1$ rounds of the game, the rabbit is at point $A_{n-1}$ and the hunter is at point $B_{n-1}$. In the nth round of the game, three things occur in order. (i) The rabbit moves invisibly to a point $A_n$ such that the distance between $A_{n-1}$ and $A_n$ is exactly 1. (ii) A tracking device reports a point $P_n$ to the hunter. The only guarantee provided by the tracking device is that the distance between $P_n$ and $A_n$ is at most 1. (iii) The hunter moves visibly to a point $B_n$ such that the distance between $B_{n-1}$ and $B_n$ is exactly 1. Is it always possible, no matter how the rabbit moves, and no matter what points are reported by the tracking device, for the hunter to choose her moves so that after $10^9$ rounds she can ensure that the distance between her and the rabbit is at most 100?
-/
theorem imo_2017_p3 (start : EuclideanSpace ℝ (Fin 2)) : imo_2017_p3_solution =
    ∀ (A : ℕ → EuclideanSpace ℝ (Fin 2)),
      A 0 = (fun x => if x = 0 then start 1 else start 2) →
      ∀ n, dist (A n) (A (n + 1)) = 1 →
      (∃ (P : ℕ → EuclideanSpace ℝ (Fin 2)), ∀ n > 0, dist (P n) (A n) ≤ 1) →
      (∃ (B : ℕ → EuclideanSpace ℝ (Fin 2)),
        B 0 = (fun x => if x = 0 then start 1 else start 2) ∧ ∀ n, dist (B n) (B (n + 1)) = 1 ∧
        dist (A (10 ^ 9)) (B (10 ^9)) ≤ 100) := by
  simp only [imo_2017_p3_solution, Bool.false_eq_true]
  apply eq_iff_iff.mpr
  refine ⟨False.elim, fun h => ?_⟩
  let p0 : EuclideanSpace ℝ (Fin 2) := (fun x => if x = 0 then start 1 else start 2)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let A : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
    if n = 0 then p0 else if n = 1 then p0 + e0 else p0 + (10 ^ 10 : ℝ) • e0
  have he0 : ‖e0‖ = 1 := by
    simp [e0, EuclideanSpace.norm_single]
  have hA0 : A 0 = p0 := by simp [A]
  have hstep0 : dist (A 0) (A 1) = 1 := by
    simp only [A, ↓reduceIte, Nat.one_ne_zero]
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, he0]
  have hP : ∃ (P : ℕ → EuclideanSpace ℝ (Fin 2)), ∀ n > 0, dist (P n) (A n) ≤ 1 := by
    refine ⟨A, fun n _ => ?_⟩
    rw [dist_self]
    norm_num
  obtain ⟨B, hB0, hB⟩ := h A hA0 0 hstep0 hP
  have hBdist : ∀ k : ℕ, dist (B 0) (B k) ≤ (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc dist (B 0) (B (k + 1))
          ≤ dist (B 0) (B k) + dist (B k) (B (k + 1)) := dist_triangle _ _ _
        _ ≤ (k : ℝ) + 1 := by linarith [(hB k).1]
        _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hB9 : dist p0 (B (10 ^ 9)) ≤ (10 ^ 9 : ℝ) := by
    have h1 : B 0 = p0 := hB0
    rw [← h1]
    exact le_trans (hBdist (10 ^ 9)) (by norm_num)
  have hAB9 : dist (A (10 ^ 9)) (B (10 ^ 9)) ≤ 100 := (hB 0).2
  have hA9 : dist p0 (A (10 ^ 9)) = (10 ^ 10 : ℝ) := by
    have hne0 : (10 ^ 9 : ℕ) ≠ 0 := by norm_num
    have hne1 : (10 ^ 9 : ℕ) ≠ 1 := by norm_num
    simp only [A, hne0, hne1, ↓reduceIte]
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, he0, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : dist p0 (A (10 ^ 9)) ≤ dist p0 (B (10 ^ 9)) + dist (A (10 ^ 9)) (B (10 ^ 9)) := by
    rw [dist_comm (A (10 ^ 9)) (B (10 ^ 9))]
    exact dist_triangle _ _ _
  linarith
