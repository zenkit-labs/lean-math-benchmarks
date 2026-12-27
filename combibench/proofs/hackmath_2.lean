import Mathlib

abbrev hackmath_2_solution : ℕ := 336

private lemma count_ofFn_eq_card_filter {n : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin n → α) (x : α) :
    (List.ofFn f).count x = (Finset.univ.filter (fun i => f i = x)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ,
      ← Finset.card_filter, ih]
    by_cases h : f 0 = x
    · simp [h, Nat.add_comm]
    · simp [h]

/--
There are 8 athletes participating in a sprint competition. The referee needs to select 3 athletes and assign them specific rankings (first place, second place, and third place). How many different arrangements are possible?
-/
theorem hackmath_2 (sols : Finset (Fin 8 → Fin 4))
    (h_sols : ∀ f, f ∈ sols ↔
      ((List.ofFn f).count 0 = 1) ∧ ((List.ofFn f).count 1 = 1) ∧ ((List.ofFn f).count 2 = 1)) :
    sols.card = hackmath_2_solution := by
  let T : Finset (Fin 8 × Fin 8 × Fin 8) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)
  let mk : Fin 8 × Fin 8 × Fin 8 → (Fin 8 → Fin 4) :=
    fun p i => if i = p.1 then 0 else if i = p.2.1 then 1 else if i = p.2.2 then 2 else 3
  have hT : T.card = 336 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have h1 : ∀ a : Fin 8,
        (∑ bc : Fin 8 × Fin 8, if a ≠ bc.1 ∧ a ≠ bc.2 ∧ bc.1 ≠ bc.2 then 1 else 0) = 42 := by
      intro a
      rw [Fintype.sum_prod_type]
      have h2 : ∀ b : Fin 8,
          (∑ c : Fin 8, if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) = if b = a then 0 else 6 := by
        intro b
        by_cases hab : b = a
        · subst hab; simp
        · simp only [hab, ↓reduceIte]
          have hba : a ≠ b := Ne.symm hab
          have hcard : (∑ c : Fin 8, if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) =
              (((Finset.univ : Finset (Fin 8)).erase a).erase b).card := by
            rw [← Finset.card_filter]
            congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            exact ⟨fun ⟨_, h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h2, h1⟩ => ⟨hba, h1.symm, h2.symm⟩⟩
          rw [hcard, Finset.card_erase_of_mem (by simp [hab]),
            Finset.card_erase_of_mem (Finset.mem_univ a)]
          simp
      simp_rw [h2]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
      have hfilt : (Finset.univ.filter (fun b : Fin 8 => b ≠ a)) = Finset.univ.erase a := by
        ext b; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    simp_rw [h1]
    simp
  rw [show hackmath_2_solution = T.card from hT.symm]
  symm
  refine Finset.card_bij (fun p _ => mk p) ?_ ?_ ?_
  · intro p hp
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨h12, h13, h23⟩
    rw [h_sols, count_ofFn_eq_card_filter, count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
    have h0 : Finset.univ.filter (fun i => mk p i = 0) = {p.1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mk]
      by_cases hi1 : i = p.1
      · simp [hi1]
      · rw [if_neg hi1]; split_ifs <;> simp [hi1]
    have h1 : Finset.univ.filter (fun i => mk p i = 1) = {p.2.1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mk]
      by_cases hi1 : i = p.1
      · rw [if_pos hi1]; subst hi1; simp [h12]
      · rw [if_neg hi1]
        by_cases hi2 : i = p.2.1
        · rw [if_pos hi2]; simp [hi2]
        · rw [if_neg hi2]; split_ifs <;> simp [hi2]
    have h2 : Finset.univ.filter (fun i => mk p i = 2) = {p.2.2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mk]
      by_cases hi1 : i = p.1
      · rw [if_pos hi1]; subst hi1; simp [h13]
      · rw [if_neg hi1]
        by_cases hi2 : i = p.2.1
        · rw [if_pos hi2]; subst hi2; simp [h23]
        · rw [if_neg hi2]
          by_cases hi3 : i = p.2.2
          · rw [if_pos hi3]; simp [hi3]
          · rw [if_neg hi3]; simp [hi3]
    rw [h0, h1, h2]
    simp
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨h12, h13, h23⟩
    have h1 : mk p₁ p₁.1 = mk p₂ p₁.1 := congrFun heq p₁.1
    have h2 : mk p₁ p₁.2.1 = mk p₂ p₁.2.1 := congrFun heq p₁.2.1
    have h3 : mk p₁ p₁.2.2 = mk p₂ p₁.2.2 := congrFun heq p₁.2.2
    simp only [mk, ↓reduceIte, h12.symm, h13.symm, h23.symm] at h1 h2 h3
    have e1 : p₁.1 = p₂.1 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h1
      split_ifs at h1 <;> exact absurd h1 (by decide)
    have e2 : p₁.2.1 = p₂.2.1 := by
      by_contra hne
      simp only [e1 ▸ h12.symm, hne, ↓reduceIte] at h2
      split_ifs at h2 <;> exact absurd h2 (by decide)
    have e3 : p₁.2.2 = p₂.2.2 := by
      by_contra hne
      simp only [e1 ▸ h13.symm, e2 ▸ h23.symm, hne, ↓reduceIte] at h3
      exact absurd h3 (by decide)
    exact Prod.ext e1 (Prod.ext e2 e3)
  · intro f hf
    rw [h_sols, count_ofFn_eq_card_filter, count_ofFn_eq_card_filter, count_ofFn_eq_card_filter] at hf
    rcases hf with ⟨hc0, hc1, hc2⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc0
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc2
    have hfa : ∀ i, f i = 0 ↔ i = a := by
      intro i
      simpa using (Finset.ext_iff.mp ha i)
    have hfb : ∀ i, f i = 1 ↔ i = b := by
      intro i
      simpa using (Finset.ext_iff.mp hb i)
    have hfc : ∀ i, f i = 2 ↔ i = c := by
      intro i
      simpa using (Finset.ext_iff.mp hc i)
    have hab : a ≠ b := by
      intro h; subst h
      have h0 := (hfa a).mpr rfl
      have h1 := (hfb a).mpr rfl
      rw [h0] at h1; exact absurd h1 (by decide)
    have hac : a ≠ c := by
      intro h; subst h
      have h0 := (hfa a).mpr rfl
      have h2 := (hfc a).mpr rfl
      rw [h0] at h2; exact absurd h2 (by decide)
    have hbc : b ≠ c := by
      intro h; subst h
      have h1 := (hfb b).mpr rfl
      have h2 := (hfc b).mpr rfl
      rw [h1] at h2; exact absurd h2 (by decide)
    refine ⟨(a, b, c), ?_, ?_⟩
    · simp [T, hab, hac, hbc]
    · funext i
      simp only [mk]
      by_cases hi1 : i = a
      · rw [if_pos hi1]; exact ((hfa i).mpr hi1).symm
      · rw [if_neg hi1]
        by_cases hi2 : i = b
        · rw [if_pos hi2]; exact ((hfb i).mpr hi2).symm
        · rw [if_neg hi2]
          by_cases hi3 : i = c
          · rw [if_pos hi3]; exact ((hfc i).mpr hi3).symm
          · rw [if_neg hi3]
            have h0 : f i ≠ 0 := fun h => hi1 ((hfa i).mp h)
            have h1 : f i ≠ 1 := fun h => hi2 ((hfb i).mp h)
            have h2 : f i ≠ 2 := fun h => hi3 ((hfc i).mp h)
            have h0' : (f i).val ≠ 0 := fun h => h0 (Fin.ext h)
            have h1' : (f i).val ≠ 1 := fun h => h1 (Fin.ext h)
            have h2' : (f i).val ≠ 2 := fun h => h2 (Fin.ext h)
            have hlt : (f i).val < 4 := (f i).isLt
            apply Fin.ext
            change (3 : ℕ) = (f i).val
            omega
