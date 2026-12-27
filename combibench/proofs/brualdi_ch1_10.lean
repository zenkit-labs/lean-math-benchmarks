import Mathlib

structure IsMagicSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Prop where
  mem : ∀ i j, M i j ∈ Finset.Icc 1 (n * n)
  pairwise : ∀ i j i' j', i ≠ i' ∨ j ≠ j' → M i j ≠ M i' j'
  same_sum : ∃ s, (∀ i, ∑ j, M i j = s) ∧ (∀ j, ∑ i, M i j = s) ∧ (∑ i, M i i.rev = s) ∧ ∑ i, M i i = s

/--
Verify that there is no magic square of order 2.
-/
theorem brualdi_ch1_10 : ¬∃ (M : Matrix (Fin 2) (Fin 2) ℕ), IsMagicSquare M := by
  rintro ⟨M, hM⟩
  obtain ⟨s, hrow, hcol, -, -⟩ := hM.same_sum
  have h1 := hrow 0
  have h2 := hcol 0
  simp [Fin.sum_univ_two] at h1 h2
  have heq : M 0 1 = M 1 0 := by omega
  exact hM.pairwise 0 1 1 0 (by decide) heq
