import Mathlib

abbrev hackmath_1_solution : ℕ := 1716

private lemma count_ofFn_fin2 (n : ℕ) (f : Fin n → Fin 2) :
    (List.ofFn f).count 0 =
      (Finset.univ.filter (fun i : Fin n => f i = 0)).card := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hsplitL : (List.ofFn f).count (0 : Fin 2) =
          (if f 0 = 0 then (1 : ℕ) else 0) +
            (List.ofFn (fun i : Fin n => f i.succ)).count 0 := by
        rw [List.ofFn_succ]
        simp [List.count_cons, add_comm]
      have hsplitR :
          (Finset.univ.filter (fun i : Fin (n + 1) => f i = 0)).card =
            (if f 0 = 0 then (1 : ℕ) else 0) +
              (Finset.univ.filter (fun i : Fin n => f i.succ = 0)).card := by
        rw [Finset.card_filter]
        rw [Fin.sum_univ_succ]
        rw [← Finset.card_filter]
      rw [hsplitL, hsplitR, ih]

private lemma fin2_fun_ext_of_zero_set {n : ℕ} (f g : Fin n → Fin 2)
    (h : (Finset.univ.filter (fun i : Fin n => f i = 0)) =
         (Finset.univ.filter (fun i : Fin n => g i = 0))) : f = g := by
  funext i
  have hi : (f i = 0) ↔ (g i = 0) := by
    have := congrArg (fun s : Finset (Fin n) => i ∈ s) h
    simpa using this
  have hf2 : (f i).val < 2 := (f i).isLt
  have hg2 : (g i).val < 2 := (g i).isLt
  rw [Fin.ext_iff, Fin.ext_iff] at hi
  exact Fin.ext (by omega)

private lemma zero_filter_of_ite {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter
      (fun i : Fin n => (if i ∈ S then (0 : Fin 2) else 1) = 0)) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/--
How many ways can a teacher select a group of 6 students to sit in the front row if the class has 13 students?
-/
theorem hackmath_1 (sols : Finset (Fin 13 → Fin 2))
    (h_sols : ∀ f, f ∈ sols ↔ ((List.ofFn f).count 0 = 6)) :
    sols.card = hackmath_1_solution := by
  have h_sols_eq :
      sols = Finset.univ.filter
        (fun f : Fin 13 → Fin 2 => (List.ofFn f).count 0 = 6) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h_sols f
  rw [h_sols_eq]
  have hcard :
      (Finset.univ.filter
        (fun f : Fin 13 → Fin 2 => (List.ofFn f).count 0 = 6)).card =
      (Finset.powersetCard 6 (Finset.univ : Finset (Fin 13))).card := by
    refine Finset.card_bij
      (fun f _ => Finset.univ.filter (fun i : Fin 13 => f i = 0)) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_powersetCard]
      constructor
      · intro i hi
        simp
      · have hcount := (Finset.mem_filter.mp hf).2
        rw [← count_ofFn_fin2]
        exact hcount
    · intro f₁ _ f₂ _ h
      exact fin2_fun_ext_of_zero_set f₁ f₂ h
    · intro S hS
      refine ⟨(fun i : Fin 13 => if i ∈ S then (0 : Fin 2) else 1), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        constructor
        · simp
        · have hScard : S.card = 6 := (Finset.mem_powersetCard.mp hS).2
          rw [count_ofFn_fin2, zero_filter_of_ite, hScard]
      · exact zero_filter_of_ite S
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  change Nat.choose 13 6 = 1716
  decide
