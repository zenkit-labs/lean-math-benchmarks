import Mathlib

structure PascalIndex (n : ℕ) where
  (i : ℕ) (j : ℕ)
  (i_le_n : i ≤ n)
  (j_le_i : j < i)

def IsAntiPascal (n : ℕ) (values : PascalIndex n → ℤ) : Prop :=
  ∀ index : PascalIndex n,
    if h : index.i < n then
      values index =
        abs (
          values { i := index.i + 1, j := index.j, i_le_n := by omega, j_le_i := by linarith [index.j_le_i] } -
          - values { i := index.i + 1, j := index.j + 1, i_le_n := by omega, j_le_i := by linarith [index.j_le_i] }
        )
    else
      true

abbrev imo_2018_p3_solution : Bool := false

/--
An anti-Pascal triangle is an equilateral triangular array of numbers such that, except for the numbers in the bottom row, each number is the absolute value of the difference of the two numbers immediately below it. For example, the following is an anti-Pascal triangle with four rows which contains every integer from $1$ to $10$ \[4\]\[2\quad 6\]\[5\quad 7 \quad 1\] \[8\quad 3 \quad 10 \quad 9\] Does there exist an anti-Pascal triangle with $2018$ rows which contains every integer from $1$ to $1 + 2 + 3 + \dots + 2018$?
-/
theorem imo_2018_p3 : imo_2018_p3_solution = ∃ values, IsAntiPascal 2018 values ∧
    Finset.Icc (1 : ℤ) (∑ i ∈ Finset.Icc 1 2018, i) = {x | ∃ i, x = values i} := by
  simp only [imo_2018_p3_solution, Bool.false_eq_true]
  apply eq_iff_iff.mpr
  refine ⟨False.elim, ?_⟩
  rintro ⟨values, hAP, hEq⟩
  have hmem : ∀ idx : PascalIndex 2018,
      1 ≤ values idx ∧ values idx ≤ ∑ i ∈ Finset.Icc (1 : ℤ) 2018, i := by
    intro idx
    have h1 : values idx ∈ ({x | ∃ i, x = values i} : Set ℤ) := ⟨idx, rfl⟩
    rw [← hEq] at h1
    simpa [Finset.mem_Icc] using h1
  have hsum_le : (∑ i ∈ Finset.Icc (1 : ℤ) 2018, i) ≤ 2018 * 2018 := by
    calc (∑ i ∈ Finset.Icc (1 : ℤ) 2018, i)
        ≤ ∑ _i ∈ Finset.Icc (1 : ℤ) 2018, (2018 : ℤ) :=
          Finset.sum_le_sum (fun x hx => (Finset.mem_Icc.mp hx).2)
      _ = (Finset.Icc (1 : ℤ) 2018).card * 2018 := by simp
      _ ≤ 2018 * 2018 := by simp
  have hpow : ∀ (d : ℕ), d ≤ 2017 → ∀ (idx : PascalIndex 2018),
      idx.i = 2018 - d → (2 : ℤ) ^ d ≤ values idx := by
    intro d
    induction d with
    | zero =>
      intro _ idx _
      simpa using (hmem idx).1
    | succ d ih =>
      intro hd idx hi
      have hlt : idx.i < 2018 := by omega
      have hval := hAP idx
      simp only [hlt, ↓reduceDIte] at hval
      let c1 : PascalIndex 2018 :=
        { i := idx.i + 1, j := idx.j, i_le_n := by omega, j_le_i := by linarith [idx.j_le_i] }
      let c2 : PascalIndex 2018 :=
        { i := idx.i + 1, j := idx.j + 1, i_le_n := by omega, j_le_i := by linarith [idx.j_le_i] }
      have hc1 : (2 : ℤ) ^ d ≤ values c1 := ih (by omega) c1 (by simp [c1]; omega)
      have hc2 : (2 : ℤ) ^ d ≤ values c2 := ih (by omega) c2 (by simp [c2]; omega)
      have hle : values c1 + values c2 ≤ values idx := by
        rw [hval]
        have : values c1 - -values c2 = values c1 + values c2 := by ring
        rw [this]
        exact le_abs_self _
      have h2 : (2 : ℤ) ^ (d + 1) = (2 : ℤ) ^ d + (2 : ℤ) ^ d := by ring
      linarith
  let top : PascalIndex 2018 := { i := 1996, j := 0, i_le_n := by omega, j_le_i := by omega }
  have hlo : (2 : ℤ) ^ 22 ≤ values top := hpow 22 (by omega) top (by simp [top])
  have hhi : values top ≤ 2018 * 2018 := le_trans (hmem top).2 hsum_le
  norm_num at hlo hhi
  linarith
