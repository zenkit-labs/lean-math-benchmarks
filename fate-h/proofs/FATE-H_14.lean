import Mathlib

private lemma strict_upper_pow_entry_eq_zero {S : Type} [Ring S] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) S) (hA : ∀ (i : Fin n), ∀ (j : Fin n), i ≥ j → A i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), (i : ℕ) + k > (j : ℕ) → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
      intro i j hij
      have hne : i ≠ j := by
        intro he
        subst he
        omega
      simp [Matrix.one_apply, hne]
  | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero ?_
      intro l hl
      by_cases hlt : (i : ℕ) + k > (l : ℕ)
      · rw [ih i l hlt, zero_mul]
      · have hjl : j ≤ l := by
          have : (j : ℕ) ≤ (i : ℕ) + k := by omega
          have : (j : ℕ) ≤ (l : ℕ) := by omega
          exact Fin.le_def.mpr this
        rw [hA l j hjl, mul_zero]

/-- Let $S$ be any ring and let $n>2$ be an integer.
Propose a proof that if $A$ is any strictly upper triangular matrix in $M_n(S)$, then $A^n = 0$.
(A strictly upper triangular matrix is one whose entries on and below the main diagonal are all
zero.) -/
theorem pow_eq_zero_of_strictly_upper_triangle {S : Type} [Ring S] (n : ℕ) (hn : 2 < n)
    (A : Matrix (Fin n) (Fin n) S) (hA : ∀ (i : Fin n), ∀ (j : Fin n), i ≥ j → A i j = 0) :
    A ^ n = 0 := by
  ext i j
  have hij : (i : ℕ) + n > (j : ℕ) := by
    have : (j : ℕ) < n := j.isLt
    omega
  exact strict_upper_pow_entry_eq_zero A hA n i j hij
