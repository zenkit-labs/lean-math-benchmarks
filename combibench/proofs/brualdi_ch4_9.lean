import Mathlib

def invNum {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ x ∈ Equiv.Perm.finPairsLT n, if σ x.fst ≤ σ x.snd then 1 else 0

private lemma card_finPairsLT (n : ℕ) :
    (Equiv.Perm.finPairsLT n).card = n * (n - 1) / 2 := by
  simp [Equiv.Perm.finPairsLT]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n]
  exact Finset.sum_range_id n

private lemma invNum_le_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    invNum σ ≤ (Equiv.Perm.finPairsLT n).card := by
  calc
    invNum σ = ∑ x ∈ Equiv.Perm.finPairsLT n, (if σ x.fst ≤ σ x.snd then 1 else 0) := rfl
    _ ≤ ∑ x ∈ Equiv.Perm.finPairsLT n, 1 := by
      refine Finset.sum_le_sum ?_
      intro x _
      split_ifs <;> omega
    _ = (Equiv.Perm.finPairsLT n).card := by simp

private lemma invNum_revPerm (n : ℕ) :
    invNum (Fin.revPerm : Equiv.Perm (Fin n)) = (Equiv.Perm.finPairsLT n).card := by
  rw [invNum]
  trans ∑ x ∈ Equiv.Perm.finPairsLT n, 1
  · refine Finset.sum_congr rfl ?_
    intro x hx
    have hx' : x.snd < x.fst := Equiv.Perm.mem_finPairsLT.mp hx
    simp [le_of_lt hx']
  · simp

/--
Show that the largest number of inversions of a permutation of ${1, 2, ... , n}$ equals $\frac{n(n -1)}{2}$.
-/
theorem brualdi_ch4_9 (n : ℕ) :
    IsGreatest {k | ∃ σ : Equiv.Perm (Fin n), k = invNum σ} (n * (n - 1) / 2) := by
  constructor
  · refine ⟨(Fin.revPerm : Equiv.Perm (Fin n)), ?_⟩
    rw [invNum_revPerm, card_finPairsLT]
  · intro k hk
    rcases hk with ⟨σ, rfl⟩
    rw [← card_finPairsLT]
    exact invNum_le_card σ
