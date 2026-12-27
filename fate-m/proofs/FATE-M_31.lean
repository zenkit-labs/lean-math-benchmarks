import Mathlib

/--
Show that $G L_{n}(F)$ is non-abelian for any $n \geq 2$ and any $F$.
-/
theorem GL_not_commutative {F : Type*} [Field F] {n : ℕ} (h : n ≥ 2) :
    ∃ a b : (GL (Fin n) F) , a * b ≠ b * a := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let i : Fin n := ⟨0, hn0⟩
  let j : Fin n := ⟨1, hn1⟩
  have hij : i ≠ j := by
    intro e
    have := congrArg Fin.val e
    simp [i, j] at this
  have hji : j ≠ i := hij.symm
  let E : Matrix (Fin n) (Fin n) F := fun x y => if x = i ∧ y = j then 1 else 0
  let G : Matrix (Fin n) (Fin n) F := fun x y => if x = j ∧ y = i then 1 else 0
  have hEE : E * E = 0 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkj : k = j
    · subst hkj
      simp [E, hji]
    · simp [E, hkj]
  have hGG : G * G = 0 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst hki
      simp [G, hij]
    · simp [G, hki]
  have hEG : E * G = fun x y => if x = i ∧ y = i then 1 else 0 := by
    ext x y
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · simp only [E, G]
      by_cases hx : x = i <;> by_cases hy : y = i <;> simp [hx, hy]
    · intro k _ hkj
      simp [E, hkj]
    · intro hjx
      exact absurd (Finset.mem_univ j) hjx
  have hGE : G * E = fun x y => if x = j ∧ y = j then 1 else 0 := by
    ext x y
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp only [G, E]
      by_cases hx : x = j <;> by_cases hy : y = j <;> simp [hx, hy]
    · intro k _ hki
      simp [G, hki]
    · intro hix
      exact absurd (Finset.mem_univ i) hix
  have hE1 : (1 + E) * (1 - E) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hEE, sub_zero]
    exact sub_add_cancel 1 E
  have hE2 : (1 - E) * (1 + E) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hEE, add_zero]
    exact add_sub_cancel_right 1 E
  have hG1 : (1 + G) * (1 - G) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hGG, sub_zero]
    exact sub_add_cancel 1 G
  have hG2 : (1 - G) * (1 + G) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hGG, add_zero]
    exact add_sub_cancel_right 1 G
  let a : GL (Fin n) F := Units.mk (1 + E) (1 - E) hE1 hE2
  let b : GL (Fin n) F := Units.mk (1 + G) (1 - G) hG1 hG2
  refine ⟨a, b, ?_⟩
  intro heq
  have hv : ((a * b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      ((b * a : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := congrArg Units.val heq
  have hEq : ((1 + E) * (1 + G)) i i = ((1 + G) * (1 + E)) i i := by
    have hEntry := congrArg (fun M : Matrix (Fin n) (Fin n) F => M i i) hv
    simpa [a, b] using hEntry
  have hL : ((1 + E) * (1 + G)) i i = 1 + 1 := by
    have hexp : (1 + E) * (1 + G) = 1 + E + G + E * G := by
      rw [add_mul, one_mul, mul_add, mul_one]; abel
    rw [hexp]
    simp [Matrix.add_apply, Matrix.one_apply, hEG, E, G, hij, hji]
  have hR : ((1 + G) * (1 + E)) i i = 1 := by
    have hexp : (1 + G) * (1 + E) = 1 + E + G + G * E := by
      rw [add_mul, one_mul, mul_add, mul_one]; abel
    rw [hexp]
    simp [Matrix.add_apply, Matrix.one_apply, hGE, E, G, hij, hji]
  rw [hL, hR] at hEq
  simp at hEq
