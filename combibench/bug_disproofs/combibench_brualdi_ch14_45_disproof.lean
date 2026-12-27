import Mathlib

/-- Formal disproof of `brualdi_ch14_45`: for any odd prime `n` (e.g. `n = 3`),
`i = n ∈ Finset.Icc 1 n` gives `(finRotate n) ^ n = 1`, which is not a cycle
(`Equiv.Perm.IsCycle.ne_one`). The statement erroneously used `Icc 1 n` instead of `Icc 1 (n - 1)`. -/
theorem brualdi_ch14_45_disproof :
    ¬ (∀ {n : ℕ} (_ : Odd n) (_ : Nat.Prime n),
      ∀ i ∈ Finset.Icc 1 n, ((finRotate n) ^ i).IsCycle) := by
  intro H
  have hcyc := H (n := 3) (by decide) (by decide) 3 (by simp)
  have hpow : (finRotate 3) ^ 3 = 1 := by decide
  rw [hpow] at hcyc
  exact hcyc.ne_one rfl

#print axioms brualdi_ch14_45_disproof
