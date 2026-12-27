import Mathlib

abbrev hackmath_8_solution : ℕ := 286

private lemma count_ofFn : ∀ {n : ℕ} (f : Fin n → Fin 2) (k : Fin 2),
    (List.ofFn f).count k = (Finset.univ.filter (fun i : Fin n => f i = k)).card
  | 0, f, k => by simp
  | n + 1, f, k => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn (fun i => f i.succ) k]
    have hcard : (Finset.univ.filter (fun i : Fin (n + 1) => f i = k)).card =
        (Finset.univ.filter (fun i : Fin n => f i.succ = k)).card + (if f 0 = k then 1 else 0) := by
      rw [Fin.univ_succ, Finset.filter_cons]
      split_ifs with h
      · rw [Finset.card_cons, Finset.filter_map, Finset.card_map]
        rfl
      · rw [Finset.filter_map, Finset.card_map]
        rfl
    rw [hcard]
    by_cases h : f 0 = k <;> simp [h]

private lemma card_filter_zero_add_one {n : ℕ} (f : Fin n → Fin 2) :
    (Finset.univ.filter (fun i : Fin n => f i = 0)).card +
    (Finset.univ.filter (fun i : Fin n => f i = 1)).card = n := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => f i = 0))
      (Finset.univ.filter (fun i : Fin n => f i = 1)) := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : Finset.univ.filter (fun i : Fin n => f i = 0) ∪
      Finset.univ.filter (fun i : Fin n => f i = 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize hx : f i = x
    fin_cases x
    · left; rfl
    · right; rfl
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/--
A ferry with a capacity of 10 people takes a group of 13 men and 7 women across a river. Find the number of ways in which the group may be taken across the if all women go on the first group.
-/
theorem hackmath_8 (sols : Finset ((Fin 13 → Fin 2) × (Fin 7 → Fin 2)))
    (h_sols : ∀ f, f ∈ sols ↔ (∀ i, f.2 i = 0) ∧ ∀ k, ((List.ofFn f.1).count k  + (List.ofFn f.2).count k = 10)) :
    sols.card = hackmath_8_solution := by
  have hbij : sols.card = ((Finset.univ : Finset (Fin 13)).powersetCard 3).card := by
    refine Finset.card_bij (fun f _ => Finset.univ.filter (fun i : Fin 13 => f.1 i = 0)) ?_ ?_ ?_
    · intro f hf
      rw [h_sols] at hf
      rcases hf with ⟨hf2, hcnt⟩
      have h0 := hcnt 0
      rw [count_ofFn f.1 0, count_ofFn f.2 0] at h0
      have hf2_card : (Finset.univ.filter (fun i : Fin 7 => f.2 i = 0)).card = 7 := by
        have : Finset.univ.filter (fun i : Fin 7 => f.2 i = 0) = Finset.univ := by
          ext i; simp [hf2 i]
        rw [this, Finset.card_univ, Fintype.card_fin]
      rw [Finset.mem_powersetCard]
      dsimp only
      exact ⟨Finset.subset_univ _, by omega⟩
    · intro f hf g hg heq
      dsimp only at heq
      rw [h_sols] at hf hg
      apply Prod.ext
      · funext i
        have hmem : (f.1 i = 0) ↔ (g.1 i = 0) := by
          have := Finset.ext_iff.mp heq i
          simpa using this
        generalize hx : f.1 i = x
        generalize hy : g.1 i = y
        rw [hx, hy] at hmem
        revert hmem
        fin_cases x <;> fin_cases y <;> decide
      · funext i
        rw [hf.1 i, hg.1 i]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      let f : (Fin 13 → Fin 2) × (Fin 7 → Fin 2) := (fun i => if i ∈ S then 0 else 1, fun _ => 0)
      have hfilt : Finset.univ.filter (fun i : Fin 13 => f.1 i = 0) = S := by
        ext i
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hi
        · simp [hi]
        · simp [hi]
      refine ⟨f, ?_, hfilt⟩
      rw [h_sols]
      refine ⟨fun _ => rfl, ?_⟩
      intro k
      rw [count_ofFn f.1 k, count_ofFn f.2 k]
      have hsum := card_filter_zero_add_one f.1
      rw [hfilt, hS.2] at hsum
      have hk : k = 0 ∨ k = 1 := by
        fin_cases k
        · left; rfl
        · right; rfl
      rcases hk with rfl | rfl
      · have h2 : (Finset.univ.filter (fun i : Fin 7 => f.2 i = 0)).card = 7 := by
          simp [f]
        rw [hfilt, hS.2, h2]
      · have h2 : (Finset.univ.filter (fun i : Fin 7 => f.2 i = 1)).card = 0 := by
          have : Finset.univ.filter (fun i : Fin 7 => f.2 i = 1) = ∅ := by
            ext i; simp [f]
          rw [this, Finset.card_empty]
        rw [h2]
        omega
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide
