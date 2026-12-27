import Mathlib

abbrev hackmath_7_solution : ℕ := 336

/--
The group of 10 girls should be divided into two groups with at least four girls in each group. How many ways can this be done?
-/
theorem hackmath_7 (sols : Finset (Finpartition (@Finset.univ (Fin 10))))
    (h_sols : ∀ f, f ∈ sols ↔ (f.parts.card = 2) ∧ (∀ i, i ∈ f.parts → i.card ≥ 4)) :
    sols.card = hackmath_7_solution := by
  have hstd : ∀ (sols' : Finset (Finpartition (Finset.univ : Finset (Fin 10)))),
      (∀ f, f ∈ sols' ↔ (f.parts.card = 2) ∧ (∀ i, i ∈ f.parts → i.card ≥ 4)) →
      sols'.card = 336 := by
    intro sols' h_sols'
    let T : Finset (Fin 10) := Finset.univ.erase 0
    let S : Finset (Finset (Fin 10)) :=
      T.powersetCard 3 ∪ T.powersetCard 4 ∪ T.powersetCard 5
    have hT_card : T.card = 9 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hd34 : Disjoint (T.powersetCard 3) (T.powersetCard 4) := by
      rw [Finset.disjoint_left]
      intro B h3 h4
      rw [Finset.mem_powersetCard] at h3 h4
      omega
    have hd34_5 : Disjoint (T.powersetCard 3 ∪ T.powersetCard 4) (T.powersetCard 5) := by
      rw [Finset.disjoint_left]
      intro B h34 h5
      simp only [Finset.mem_union, Finset.mem_powersetCard] at h34 h5
      rcases h34 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hS_card : S.card = 336 := by
      simp only [S, Finset.card_union_of_disjoint hd34_5, Finset.card_union_of_disjoint hd34,
        Finset.card_powersetCard, hT_card]
      decide
    have hS_mem : ∀ B : Finset (Fin 10),
        B ∈ S ↔ (0 : Fin 10) ∉ B ∧ 3 ≤ B.card ∧ B.card ≤ 5 := by
      intro B
      simp only [S, T, Finset.mem_union, Finset.mem_powersetCard, Finset.subset_erase,
        Finset.subset_univ, true_and]
      constructor
      · rintro ((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) <;> exact ⟨h0, by omega, by omega⟩
      · rintro ⟨h0, h3, h5⟩
        have hcases : B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
        rcases hcases with h | h | h
        · exact Or.inl (Or.inl ⟨h0, h⟩)
        · exact Or.inl (Or.inr ⟨h0, h⟩)
        · exact Or.inr ⟨h0, h⟩
    have hpair_compl : ∀ (f : Finpartition (Finset.univ : Finset (Fin 10))) (x y : Finset (Fin 10)),
        x ≠ y → f.parts = {x, y} → y = xᶜ := by
      intro f x y hxy hparts
      ext a
      rw [Finset.mem_compl]
      constructor
      · intro hay hax
        have hx : x ∈ f.parts := by rw [hparts]; simp
        have hy : y ∈ f.parts := by rw [hparts]; simp
        exact hxy (f.eq_of_mem_parts hx hy hax hay)
      · intro hax
        have ha : a ∈ f.part a := f.mem_part (Finset.mem_univ a)
        have hpa : f.part a ∈ f.parts := f.part_mem.2 (Finset.mem_univ a)
        rw [hparts, Finset.mem_insert, Finset.mem_singleton] at hpa
        rcases hpa with h1 | h2
        · rw [h1] at ha; exact absurd ha hax
        · rw [h2] at ha; exact ha
    have hparts_eq : ∀ f ∈ sols',
        f.parts = {f.part 0, (f.part 0)ᶜ} ∧ 4 ≤ (f.part 0).card ∧ (f.part 0).card ≤ 6 := by
      intro f hf
      obtain ⟨hf_card, hf_ge⟩ := (h_sols' f).mp hf
      obtain ⟨p, q, hpq, hparts⟩ := Finset.card_eq_two.mp hf_card
      have hp_mem : p ∈ f.parts := by rw [hparts]; simp
      have hq_mem : q ∈ f.parts := by rw [hparts]; simp
      have hp_ge : p.card ≥ 4 := hf_ge p hp_mem
      have hq_ge : q.card ≥ 4 := hf_ge q hq_mem
      have hsum : p.card + q.card = 10 := by
        have h1 := f.sum_card_parts
        rw [hparts, Finset.sum_pair hpq, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hA_mem : f.part 0 ∈ f.parts := f.part_mem.2 (Finset.mem_univ 0)
      rw [hparts, Finset.mem_insert, Finset.mem_singleton] at hA_mem
      rcases hA_mem with hAp | hAq
      · have hq_eq : q = (f.part 0)ᶜ := by
          apply hpair_compl f (f.part 0) q (by rwa [hAp])
          rw [hparts, hAp]
        refine ⟨?_, by rw [hAp]; omega, by rw [hAp]; omega⟩
        rw [hparts, hq_eq, hAp]
      · have hparts' : f.parts = {q, p} := by rw [hparts, Finset.pair_comm]
        have hp_eq : p = (f.part 0)ᶜ := by
          apply hpair_compl f (f.part 0) p (by rw [hAq]; exact hpq.symm)
          rw [hparts', hAq]
        refine ⟨?_, by rw [hAq]; omega, by rw [hAq]; omega⟩
        rw [hparts', hp_eq, hAq]
    let mkPart : ∀ B ∈ S, Finpartition (Finset.univ : Finset (Fin 10)) := fun B hB =>
      let A : Finset (Fin 10) := insert 0 B
      Finpartition.ofExistsUnique {A, Aᶜ}
        (fun _ _ => Finset.subset_univ _)
        (fun x _ => by
          by_cases hx : x ∈ A
          · refine ⟨A, ⟨by simp, hx⟩, ?_⟩
            intro t ⟨ht, hxt⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · rfl
            · exact absurd hx (Finset.mem_compl.mp hxt)
          · refine ⟨Aᶜ, ⟨by simp, Finset.mem_compl.mpr hx⟩, ?_⟩
            intro t ⟨ht, hxt⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact absurd hxt hx
            · rfl)
        (by
          obtain ⟨h0B, h3, h5⟩ := (hS_mem B).mp hB
          have hA_card : A.card = B.card + 1 := Finset.card_insert_of_notMem h0B
          have hAc_card : Aᶜ.card = 10 - A.card := by
            rw [Finset.card_compl, Fintype.card_fin]
          have hA_ne : A ≠ ∅ := Finset.insert_ne_empty 0 B
          have hAc_ne : Aᶜ ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hA_ne.symm, hAc_ne.symm⟩)
    rw [← hS_card]
    refine Finset.card_bij'
      (fun f _ => (f.part 0).erase 0)
      mkPart
      ?_ ?_ ?_ ?_
    · intro f hf
      dsimp only
      rw [hS_mem]
      have h0 : (0 : Fin 10) ∈ f.part 0 := f.mem_part (Finset.mem_univ 0)
      obtain ⟨_, h4, h6⟩ := hparts_eq f hf
      have hcard : ((f.part 0).erase 0).card = (f.part 0).card - 1 := Finset.card_erase_of_mem h0
      exact ⟨Finset.notMem_erase 0 _, by omega, by omega⟩
    · intro B hB
      rw [h_sols']
      obtain ⟨h0B, h3, h5⟩ := (hS_mem B).mp hB
      set A : Finset (Fin 10) := insert 0 B
      have hparts : (mkPart B hB).parts = {A, Aᶜ} := rfl
      have hA_ne_Ac : A ≠ Aᶜ := by
        intro h
        have h0A : (0 : Fin 10) ∈ A := Finset.mem_insert_self 0 B
        rw [h, Finset.mem_compl] at h0A
        exact h0A (Finset.mem_insert_self 0 B)
      have hA_card : A.card = B.card + 1 := Finset.card_insert_of_notMem h0B
      have hAc_card : Aᶜ.card = 10 - A.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      refine ⟨?_, ?_⟩
      · rw [hparts, Finset.card_pair hA_ne_Ac]
      · intro p hp
        rw [hparts, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> omega
    · intro f hf
      apply Finpartition.ext
      have h0 : (0 : Fin 10) ∈ f.part 0 := f.mem_part (Finset.mem_univ 0)
      have hins : insert 0 ((f.part 0).erase 0) = f.part 0 := Finset.insert_erase h0
      obtain ⟨hparts, _, _⟩ := hparts_eq f hf
      change ({insert 0 ((f.part 0).erase 0), (insert 0 ((f.part 0).erase 0))ᶜ} :
        Finset (Finset (Fin 10))) = f.parts
      rw [hins, hparts]
    · intro B hB
      dsimp only
      obtain ⟨h0B, _, _⟩ := (hS_mem B).mp hB
      have hpart0 : (mkPart B hB).part 0 = insert 0 B := by
        apply Finpartition.part_eq_of_mem
        · change insert 0 B ∈ ({insert 0 B, (insert 0 B)ᶜ} : Finset (Finset (Fin 10)))
          simp
        · exact Finset.mem_insert_self 0 B
      rw [hpart0, Finset.erase_insert h0B]
  let I : Fintype (Fin 10) := inferInstance
  let e : (Fintype (Fin 10) → Finset (Fin 10)) ≃o Finset (Fin 10) :=
    { toFun := fun g => g I
      invFun := fun s _ => s
      left_inv := fun g => by
        funext inst
        dsimp only
        exact congrArg g (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro g₁ g₂
        dsimp only [Equiv.coe_fn_mk]
        constructor
        · intro h inst
          rw [Subsingleton.elim inst I]
          exact h
        · intro h
          exact h I }
  let toStd : Finpartition (@Finset.univ (Fin 10)) → Finpartition (Finset.univ : Finset (Fin 10)) :=
    fun f => f.map e
  let ofStd : Finpartition (Finset.univ : Finset (Fin 10)) → Finpartition (@Finset.univ (Fin 10)) :=
    fun P => (P.map e.symm).copy (e.symm_apply_apply (@Finset.univ (Fin 10)))
  have hleft : ∀ f, ofStd (toStd f) = f := by
    intro f
    apply Finpartition.ext
    simp only [ofStd, toStd, Finpartition.copy_parts, Finpartition.parts_map]
    apply Finset.ext
    intro (g : Fintype (Fin 10) → Finset (Fin 10))
    simp only [Finset.mem_map_equiv]
    change e.symm (e g) ∈ f.parts ↔ g ∈ f.parts
    rw [e.symm_apply_apply]
  have hright : ∀ P, toStd (ofStd P) = P := by
    intro P
    apply Finpartition.ext
    simp only [ofStd, toStd, Finpartition.copy_parts, Finpartition.parts_map]
    ext s
    simp only [Finset.mem_map_equiv]
    change e (e.symm s) ∈ P.parts ↔ s ∈ P.parts
    rw [e.apply_symm_apply]
  have htoStd_inj : Function.Injective toStd := Function.LeftInverse.injective hleft
  let sols' : Finset (Finpartition (Finset.univ : Finset (Fin 10))) := sols.image toStd
  have hcard : sols'.card = sols.card := Finset.card_image_of_injective sols htoStd_inj
  change sols.card = 336
  rw [← hcard]
  apply hstd sols'
  intro P
  constructor
  · intro hP
    rw [Finset.mem_image] at hP
    obtain ⟨f, hf, rfl⟩ := hP
    obtain ⟨hfc, hfg⟩ := (h_sols f).mp hf
    refine ⟨?_, ?_⟩
    · simp only [toStd, Finpartition.parts_map, Finset.card_map, hfc]
    · intro j hj
      simp only [toStd, Finpartition.parts_map, Finset.mem_map] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      simpa [e] using hfg (fun [inst : Fintype (Fin 10)] => i inst) hi
  · rintro ⟨hPc, hPg⟩
    rw [Finset.mem_image]
    refine ⟨ofStd P, ?_, hright P⟩
    rw [h_sols]
    refine ⟨?_, ?_⟩
    · simp only [ofStd, Finpartition.copy_parts, Finpartition.parts_map, Finset.card_map, hPc]
    · intro i hi
      simp only [ofStd, Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      simpa [e] using hPg j hj
