import Mathlib

abbrev brualdi_ch2_36_solution {k} : (Fin k → ℕ) → ℕ :=
  fun n => ∏ i : Fin k, (n i + 1)

/--
Determine the total number of combinations (of any size) of a multiset of objects of $k$ different types with finite repetition numbers $n_{1}, n_{2}, \ldots, n_{k}$, respectively.
-/
theorem brualdi_ch2_36 {k : ℕ} (n : Fin k → ℕ)
    (sols : Finset (Fin k → ℕ))
    (h_sols : ∀ f, f ∈ sols ↔ (∀ i, f i ≤ n i)) :
    sols.card = brualdi_ch2_36_solution n := by
  let T : Finset (Fin k → ℕ) :=
    Fintype.piFinset (fun i : Fin k => Finset.range (n i + 1))
  have hT : sols = T := by
    ext f
    rw [h_sols f]
    simp [T, Nat.lt_succ_iff]
  rw [hT]
  simp [T, brualdi_ch2_36_solution]
