import Mathlib

open Finset

abbrev brualdi_ch6_9_solution : ℕ := 96

private def bc69g (p : ℕ × ℕ × ℕ) : Fin 4 → ℕ :=
  ![p.1, p.2.1, p.2.2, 20 - p.1 - p.2.1 - p.2.2]

private def bc69T : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 6) ×ˢ ((Finset.Icc 0 7) ×ˢ (Finset.Icc 4 8))).filter
    (fun p => 14 ≤ p.1 + p.2.1 + p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 18)

private lemma bc69T_card : bc69T.card = 96 := by
  decide

/--
Determine the number of integral solutions of the equation $x_{1}+x_{2}+x_{3}+x_{4}=20$ that satisfy $1 \leq x_{1} \leq 6,0 \leq x_{2} \leq 7,4 \leq x_{3} \leq 8,2 \leq x_{4} \leq 6$.
-/
theorem brualdi_ch6_9 : {x : Fin 4 → ℕ | ∑ i, x i = 20 ∧ x 0 ∈ Icc 1 6 ∧ x 1 ∈ Icc 0 7 ∧
    x 2 ∈ Icc 4 8 ∧ x 3 ∈ Icc 2 6}.ncard = brualdi_ch6_9_solution := by
  have hg : Function.Injective bc69g := by
    intro p q h
    have h0 : p.1 = q.1 := by simpa [bc69g] using congrFun h 0
    have h1 : p.2.1 = q.2.1 := by simpa [bc69g] using congrFun h 1
    have h2 : p.2.2 = q.2.2 := by simpa [bc69g] using congrFun h 2
    rcases p with ⟨p1, p2, p3⟩
    rcases q with ⟨q1, q2, q3⟩
    simp_all
  have hS : {x : Fin 4 → ℕ | ∑ i, x i = 20 ∧ x 0 ∈ Icc 1 6 ∧ x 1 ∈ Icc 0 7 ∧
      x 2 ∈ Icc 4 8 ∧ x 3 ∈ Icc 2 6} = bc69g '' (bc69T : Set (ℕ × ℕ × ℕ)) := by
    ext x
    constructor
    · rintro ⟨hsum, h0, h1, h2, h3⟩
      simp only [Fin.sum_univ_four] at hsum
      simp only [Finset.mem_Icc] at h0 h1 h2 h3
      refine ⟨(x 0, x 1, x 2), ?_, ?_⟩
      · simp only [Finset.mem_coe, bc69T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · funext i
        fin_cases i <;> simp [bc69g] <;> omega
    · rintro ⟨⟨a, b, c⟩, hp, rfl⟩
      simp only [Finset.mem_coe, bc69T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Set.mem_setOf_eq, Fin.sum_univ_four, bc69g, Finset.mem_Icc,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
  rw [hS, Set.ncard_image_of_injective _ hg, Set.ncard_coe_finset]
  exact bc69T_card
