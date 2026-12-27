import Mathlib

abbrev hackmath_3_solution : ℕ := 24

private lemma digits10_four (n : ℕ) (h1 : 1000 ≤ n) (h2 : n ≤ 9999) :
    Nat.digits 10 n = [n % 10, (n / 10) % 10, (n / 100) % 10, (n / 1000) % 10] := by
  have hn : 0 < n := by omega
  rw [Nat.digits_def' (by norm_num) hn]
  have hq1 : 0 < n / 10 := by omega
  rw [Nat.digits_def' (by norm_num) hq1]
  have hq2 : 0 < n / 10 / 10 := by omega
  rw [Nat.digits_def' (by norm_num) hq2]
  have hq3 : 0 < n / 10 / 10 / 10 := by omega
  rw [Nat.digits_def' (by norm_num) hq3]
  have hq4 : n / 10 / 10 / 10 / 10 = 0 := by omega
  rw [hq4, Nat.digits_zero]
  have e1 : n / 10 / 10 = n / 100 := by omega
  have e2 : n / 100 / 10 = n / 1000 := by omega
  rw [e1, e2]

private def hackmath_3_set : Finset ℕ :=
  let D : Finset ℕ := {3, 5, 8, 9}
  ((D ×ˢ D ×ˢ D ×ˢ D).filter (fun t => ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset ℕ) = D)).image
    (fun t => t.1 + 10 * t.2.1 + 100 * t.2.2.1 + 1000 * t.2.2.2)

/--
How many four-digit numbers can be formed from the numbers 3 5 8 9 if they are not allowed to be repeated?
-/
theorem hackmath_3 (sol : Finset ℕ)
    (h_sol : ∀ s, s ∈ sol ↔ 1000 ≤ s ∧ s ≤ 9999 ∧ (Nat.digits 10 s).toFinset = {3, 5, 8, 9}) :
    sol.card = hackmath_3_solution := by
  have h_eq : sol = hackmath_3_set := by
    ext s
    rw [h_sol]
    constructor
    · rintro ⟨h1, h2, hd⟩
      rw [digits10_four s h1 h2] at hd
      have hd' : ({s % 10, (s / 10) % 10, (s / 100) % 10, (s / 1000) % 10} : Finset ℕ) =
          {3, 5, 8, 9} := by
        simpa using hd
      rw [hackmath_3_set]
      rw [Finset.mem_image]
      refine ⟨(s % 10, (s / 10) % 10, (s / 100) % 10, (s / 1000) % 10), ?_, by dsimp only; omega⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hd'⟩
      have hmem : ∀ x ∈ ({s % 10, (s / 10) % 10, (s / 100) % 10, (s / 1000) % 10} : Finset ℕ),
          x ∈ ({3, 5, 8, 9} : Finset ℕ) := by
        intro x hx; rwa [hd'] at hx
      refine Finset.mem_product.mpr ⟨hmem _ (by simp), Finset.mem_product.mpr ⟨hmem _ (by simp),
        Finset.mem_product.mpr ⟨hmem _ (by simp), hmem _ (by simp)⟩⟩⟩
    · intro hs
      have hvalid : ∀ x ∈ hackmath_3_set,
          1000 ≤ x ∧ x ≤ 9999 ∧ (Nat.digits 10 x).toFinset = {3, 5, 8, 9} := by
        decide
      exact hvalid s hs
  rw [h_eq]
  decide
