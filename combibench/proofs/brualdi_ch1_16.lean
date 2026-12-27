import Mathlib

structure IsMagicSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Prop where
  mem : ∀ i j, M i j ∈ Finset.Icc 1 (n * n)
  pairwise : ∀ i j i' j', i ≠ i' ∨ j ≠ j' → M i j ≠ M i' j'
  same_sum : ∃ s, (∀ i, ∑ j, M i j = s) ∧ (∀ j, ∑ i, M i j = s) ∧ (∑ i, M i i.rev = s) ∧ ∑ i, M i i = s

abbrev replace {n : ℕ}: Matrix (Fin n) (Fin n) ℕ → Matrix (Fin n) (Fin n) ℕ :=
  fun A i j ↦ n^2 + 1 - A i j

private lemma sum_replace {n : ℕ} (f : Fin n → ℕ)
    (hf : ∀ j, f j ≤ n ^ 2 + 1) :
    ∑ j, (n ^ 2 + 1 - f j) = n * (n ^ 2 + 1) - ∑ j, f j := by
  have hsum : (∑ j : Fin n, (n ^ 2 + 1 - f j)) + (∑ j : Fin n, f j) =
      ∑ j : Fin n, (n ^ 2 + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact Nat.sub_add_cancel (hf j)
  have hc : (∑ _j : Fin n, (n ^ 2 + 1)) = n * (n ^ 2 + 1) := by simp
  omega

theorem brualdi_ch1_16 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (hM : IsMagicSquare M) :
    IsMagicSquare (replace M) := by
  have hn2 : n ^ 2 = n * n := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have h := hM.mem i j
    simp only [Finset.mem_Icc] at h
    simp only [replace, Finset.mem_Icc]
    rw [hn2]
    omega
  · intro i j i' j' hij hEq
    apply hM.pairwise i j i' j' hij
    have h1 := hM.mem i j
    have h2 := hM.mem i' j'
    simp only [Finset.mem_Icc] at h1 h2
    simp only [replace] at hEq
    rw [hn2] at hEq
    omega
  · obtain ⟨s, hrow, hcol, hdiagrev, hdiag⟩ := hM.same_sum
    refine ⟨n * (n ^ 2 + 1) - s, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [sum_replace]
      · rw [hrow i]
      · intro j
        have h := hM.mem i j
        simp only [Finset.mem_Icc] at h
        rw [hn2]
        omega
    · intro j
      rw [sum_replace]
      · rw [hcol j]
      · intro i
        have h := hM.mem i j
        simp only [Finset.mem_Icc] at h
        rw [hn2]
        omega
    · rw [sum_replace]
      · rw [hdiagrev]
      · intro i
        have h := hM.mem i i.rev
        simp only [Finset.mem_Icc] at h
        rw [hn2]
        omega
    · rw [sum_replace]
      · rw [hdiag]
      · intro i
        have h := hM.mem i i
        simp only [Finset.mem_Icc] at h
        rw [hn2]
        omega