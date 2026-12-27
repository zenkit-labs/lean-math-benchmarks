import Mathlib

def valid_n : Set ℕ := { n : ℕ |
  ∀ s : Finset (Fin 1000 × Fin 1000),
    s.card = n →
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        a.1 = b.1 ∧ a.2 = c.2}

abbrev usamo_2000_p4_solution : ℕ+ := (1999 : ℕ+)

private def HasL (S : Finset (Fin 1000 × Fin 1000)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.1 = b.1 ∧ a.2 = c.2

private abbrev rowCount (S : Finset (Fin 1000 × Fin 1000)) (i : Fin 1000) : ℕ :=
  (S.filter (fun p => p.1 = i)).card

private abbrev colCount (S : Finset (Fin 1000 × Fin 1000)) (j : Fin 1000) : ℕ :=
  (S.filter (fun p => p.2 = j)).card

private def highRows (S : Finset (Fin 1000 × Fin 1000)) : Finset (Fin 1000) :=
  Finset.univ.filter (fun i => 2 ≤ rowCount S i)

private def highCols (S : Finset (Fin 1000 × Fin 1000)) : Finset (Fin 1000) :=
  Finset.univ.filter (fun j => 2 ≤ colCount S j)

private lemma card_filter_not_mem_coord_le {α β : Type} [Fintype α] [DecidableEq α]
    [DecidableEq β] (s : Finset β) (f : β → α) (C : Finset α)
    (hfiber : ∀ a, a ∉ C → (s.filter (fun x => f x = a)).card ≤ 1) :
    (s.filter (fun x => f x ∉ C)).card ≤ Fintype.card α - C.card := by
  classical
  let T := s.filter (fun x => f x ∉ C)
  have hmaps : Set.MapsTo f ↑T ↑(Finset.univ \ C) := by
    intro x hx
    simp only [T, Finset.mem_coe, Finset.mem_filter] at hx
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hx.2
  have hinj : Set.InjOn f ↑T := by
    intro x hx y hy hxy
    simp only [T, Finset.mem_coe, Finset.mem_filter] at hx hy
    have hcol : (s.filter (fun z => f z = f x)).card ≤ 1 := hfiber (f x) hx.2
    have hx' : x ∈ s.filter (fun z => f z = f x) := by simp [hx.1]
    have hy' : y ∈ s.filter (fun z => f z = f x) := by simp [hy.1, hxy]
    exact Finset.card_le_one.mp hcol x hx' y hy'
  have h1 := Finset.card_le_card_of_injOn f hmaps hinj
  have h2 : (Finset.univ \ C).card = Fintype.card α - C.card := Finset.card_univ_diff C
  simpa [T, h2] using h1

private lemma high_high_absent (S : Finset (Fin 1000 × Fin 1000))
    (hno : ¬ HasL S) : ∀ p, p ∈ S → p.1 ∈ highRows S → p.2 ∈ highCols S → False := by
  classical
  intro p hp hpR hpC
  have hpRow : 2 ≤ rowCount S p.1 := (Finset.mem_filter.mp hpR).2
  have hpCol : 2 ≤ colCount S p.2 := (Finset.mem_filter.mp hpC).2
  have hrow2 : 1 < (S.filter (fun q => q.1 = p.1)).card := by
    change 1 < rowCount S p.1
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hrow2
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
  have hxrow : x.1 = p.1 := (Finset.mem_filter.mp hx).2
  have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
  have hyrow : y.1 = p.1 := (Finset.mem_filter.mp hy).2
  have hbex : ∃ b ∈ S, b.1 = p.1 ∧ b ≠ p := by
    by_cases hxp : x = p
    · refine ⟨y, hyS, hyrow, ?_⟩
      intro hyp
      exact hxy (hxp.trans hyp.symm)
    · exact ⟨x, hxS, hxrow, hxp⟩
  obtain ⟨b, hbS, hbrow, hbp⟩ := hbex
  have hcol2 : 1 < (S.filter (fun q => q.2 = p.2)).card := by
    change 1 < colCount S p.2
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcol2
  have huS : u ∈ S := (Finset.mem_filter.mp hu).1
  have hucol : u.2 = p.2 := (Finset.mem_filter.mp hu).2
  have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
  have hvcol : v.2 = p.2 := (Finset.mem_filter.mp hv).2
  have hcex : ∃ c ∈ S, c.2 = p.2 ∧ c ≠ p := by
    by_cases hup : u = p
    · refine ⟨v, hvS, hvcol, ?_⟩
      intro hvp
      exact huv (hup.trans hvp.symm)
    · exact ⟨u, huS, hucol, hup⟩
  obtain ⟨c, hcS, hccol, hcp⟩ := hcex
  have hb2 : b.2 ≠ p.2 := by
    intro h
    exact hbp (Prod.ext hbrow h)
  have hbc : b ≠ c := by
    intro h
    apply hb2
    rw [h, hccol]
  have hbad : HasL S := by
    refine ⟨p, hp, b, hbS, c, hcS, hbp.symm, hbc, hcp.symm, hbrow.symm, hccol.symm⟩
  exact hno hbad

private lemma noL_card_le (S : Finset (Fin 1000 × Fin 1000)) (hno : ¬ HasL S) :
    S.card ≤ 1998 := by
  classical
  let R := highRows S
  let C := highCols S
  let T := S.filter (fun p => p.2 ∉ C)
  let U := S.filter (fun p => p.1 ∉ R)
  have hsub : S ⊆ T ∪ U := by
    intro p hp
    by_cases hpR : p.1 ∈ R
    · have hpC : p.2 ∉ C := by
        intro h
        exact high_high_absent S hno p hp hpR h
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, hpC⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, hpR⟩))
  have hSle : S.card ≤ T.card + U.card := by
    calc S.card ≤ (T ∪ U).card := Finset.card_le_card hsub
      _ ≤ T.card + U.card := Finset.card_union_le T U
  have hCbound : ∀ j, j ∉ C → (S.filter (fun p => p.2 = j)).card ≤ 1 := by
    intro j hj
    have hnot : ¬ 2 ≤ colCount S j := by
      intro h2
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hle : colCount S j ≤ 1 := by omega
    simpa [colCount] using hle
  have hRbound : ∀ i, i ∉ R → (S.filter (fun p => p.1 = i)).card ≤ 1 := by
    intro i hi
    have hnot : ¬ 2 ≤ rowCount S i := by
      intro h2
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hle : rowCount S i ≤ 1 := by omega
    simpa [rowCount] using hle
  have hT : T.card ≤ 1000 - C.card := by
    simpa using card_filter_not_mem_coord_le (s := S) (f := fun p : Fin 1000 × Fin 1000 => p.2) (C := C) hCbound
  have hU : U.card ≤ 1000 - R.card := by
    simpa using card_filter_not_mem_coord_le (s := S) (f := fun p : Fin 1000 × Fin 1000 => p.1) (C := R) hRbound
  have hRle : R.card ≤ 1000 := by
    simpa using Finset.card_le_univ R
  have hCle : C.card ≤ 1000 := by
    simpa using Finset.card_le_univ C
  by_cases hsum : 2 ≤ R.card + C.card
  · omega
  · have hzero : R.card = 0 ∨ C.card = 0 := by omega
    rcases hzero with hR0 | hC0
    · have hSU : S ⊆ U := by
        intro p hp
        have hpR : p.1 ∉ R := by
          intro h
          have hpos : 0 < R.card := Finset.card_pos.mpr ⟨p.1, h⟩
          omega
        exact Finset.mem_filter.mpr ⟨hp, hpR⟩
      have := Finset.card_le_card hSU
      omega
    · have hST : S ⊆ T := by
        intro p hp
        have hpC : p.2 ∉ C := by
          intro h
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨p.2, h⟩
          omega
        exact Finset.mem_filter.mpr ⟨hp, hpC⟩
      have := Finset.card_le_card hST
      omega

private def extremal : Finset (Fin 1000 × Fin 1000) :=
  ((Finset.univ.erase (0 : Fin 1000)).image (fun j => ((0 : Fin 1000), j))) ∪
  ((Finset.univ.erase (0 : Fin 1000)).image (fun i => (i, (0 : Fin 1000))))

private lemma extremal_card : extremal.card = 1998 := by
  classical
  let I := Finset.univ.erase (0 : Fin 1000)
  let A := I.image (fun j => ((0 : Fin 1000), j))
  let B := I.image (fun i => (i, (0 : Fin 1000)))
  have hA : A.card = 999 := by
    have hinj : Set.InjOn (fun j : Fin 1000 => ((0 : Fin 1000), j)) ↑I := by
      intro x _ y _ h
      exact congrArg Prod.snd h
    rw [Finset.card_image_of_injOn hinj]
    simp [I]
  have hB : B.card = 999 := by
    have hinj : Set.InjOn (fun i : Fin 1000 => (i, (0 : Fin 1000))) ↑I := by
      intro x _ y _ h
      exact congrArg Prod.fst h
    rw [Finset.card_image_of_injOn hinj]
    simp [I]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨j, hj, hjp⟩ := Finset.mem_image.mp hpA
    obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp hpB
    have hj0 : j ≠ 0 := by simpa [I] using hj
    have hj_eq : j = 0 :=
      (congrArg Prod.snd hjp).trans (congrArg Prod.snd hip).symm
    exact hj0 hj_eq
  have hcard := Finset.card_union_of_disjoint hdisj
  change (A ∪ B).card = 1998
  rw [hcard, hA, hB]

private lemma extremal_noL : ¬ HasL extremal := by
  classical
  rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hrow, hcol⟩
  rcases Finset.mem_union.mp ha with haA | haB
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp haA
    have hj0 : j ≠ 0 := by simpa using hj
    rcases Finset.mem_union.mp hc with hcA | hcB
    · obtain ⟨k, hk, hck⟩ := Finset.mem_image.mp hcA
      have hjk : j = k := by
        have := hcol
        rw [←hck] at this
        simpa using this
      have hca : c = ((0 : Fin 1000), j) := by
        rw [←hck, hjk]
      exact hac hca.symm
    · obtain ⟨i, hi, hci⟩ := Finset.mem_image.mp hcB
      have hcol0 : j = 0 := by
        have := hcol
        rw [←hci] at this
        simpa using this
      exact hj0 hcol0
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp haB
    have hi0 : i ≠ 0 := by simpa using hi
    rcases Finset.mem_union.mp hb with hbA | hbB
    · obtain ⟨j, hj, hbj⟩ := Finset.mem_image.mp hbA
      have hrow0 : i = 0 := by
        have := hrow
        rw [←hbj] at this
        simpa using this
      exact hi0 hrow0
    · obtain ⟨i', hi', hbi⟩ := Finset.mem_image.mp hbB
      have hii : i = i' := by
        have := hrow
        rw [←hbi] at this
        simpa using this
      have hba : b = (i, (0 : Fin 1000)) := by
        rw [←hbi, hii]
      exact hab hba.symm

private lemma valid_1999 : valid_n 1999 := by
  intro S hS
  by_contra hno
  have hno' : ¬ HasL S := hno
  have := noL_card_le S hno'
  omega

private lemma extremal_not_valid_sub (n : ℕ) (hn : n ≤ 1998) : ¬ (n ∈ valid_n) := by
  classical
  have hcard : extremal.card = 1998 := extremal_card
  obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq (s := extremal) (n := n) (by omega)
  intro hnvalid
  have htL : HasL t := hnvalid t htcard
  apply extremal_noL
  rcases htL with ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4, h5⟩
  exact ⟨a, ht ha, b, ht hb, c, ht hc, h1, h2, h3, h4, h5⟩

theorem usamo_2000_p4 : IsLeast valid_n usamo_2000_p4_solution.1 := by
  refine ⟨valid_1999, ?_⟩
  intro n hn
  change (1999 : ℕ) ≤ n
  by_contra hlt
  have hnle : n ≤ 1998 := by omega
  exact extremal_not_valid_sub n hnle hn
