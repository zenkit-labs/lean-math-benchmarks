import Mathlib

structure Domino (n k : ℕ) where
  carrier : Finset (Fin n × Fin (2 * k))
  card : carrier.card = 2
  -- the two positions of the domino
  position : ∀ i ∈ carrier, ∀ j ∈ carrier, i ≠ j →
    -- i and j are on the same row and (i is left to j or j is left to i)
    (i.1.val = j.1.val ∧ (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val)) ∨ -- or
    -- i and j are on the same column and (i is above j or j is above i)
    (i.2.val = j.2.val ∧ (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val))

noncomputable instance {n k} : Fintype (Domino n k) :=
  Fintype.ofInjective Domino.carrier <| by
    rintro ⟨carrier, _⟩ ⟨carrier', _⟩ (rfl : carrier = carrier')
    rfl

structure PerfectCover (n k : ℕ) where
  -- the collections of tiles, each tile is a domino
  d_set : Finset (Domino n k)
  d_card : d_set.card = n * k
  -- every position on the board is covered by some dominos
  covers : ∀ i : Fin n × Fin (2 * k), ∃ d ∈ d_set, i ∈ d.carrier

noncomputable instance {n k} : Fintype (PerfectCover n k) :=
  Fintype.ofInjective PerfectCover.d_set <| by
    rintro ⟨d, _⟩ ⟨d', _⟩ (rfl : d = d')
    rfl

abbrev brualdi_ch1_5_solution : ℕ := 11

private abbrev Cell := Fin 3 × Fin (2 * 2)

private def cellAdj (i j : Cell) : Bool :=
  (i.1.val == j.1.val && (i.2.val + 1 == j.2.val || j.2.val + 1 == i.2.val)) ||
  (i.2.val == j.2.val && (i.1.val + 1 == j.1.val || j.1.val + 1 == i.1.val))

private lemma cellAdj_iff (i j : Cell) :
    cellAdj i j = true ↔
      (i.1.val = j.1.val ∧ (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val)) ∨
      (i.2.val = j.2.val ∧ (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val)) := by
  simp [cellAdj]

private lemma cellAdj_symm (i j : Cell) (h : cellAdj i j = true) : cellAdj j i = true := by
  rw [cellAdj_iff] at h ⊢
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private def allCells : List Cell :=
  (List.finRange 3).flatMap fun r => (List.finRange 4).map fun c => (r, c)

private lemma mem_allCells (x : Cell) : x ∈ allCells := by
  revert x
  decide

private lemma allCells_nodup : allCells.Nodup := by
  decide

private lemma allCells_length : allCells.length = 12 := by
  decide

private lemma allCells_toFinset : allCells.toFinset = Finset.univ := by
  ext x
  simp [mem_allCells]

private def cellNeighbors (u : Cell) : List Cell :=
  allCells.filter fun v => cellAdj u v

private lemma mem_cellNeighbors (u v : Cell) : v ∈ cellNeighbors u ↔ cellAdj u v = true := by
  simp [cellNeighbors, mem_allCells]

private def searchCoversFuel : ℕ → List Cell → List (List (Cell × Cell))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, c :: rest =>
    (cellNeighbors c).flatMap fun v =>
      if v ∈ rest then
        (searchCoversFuel fuel (rest.erase v)).map ((c, v) :: ·)
      else []

private def rawCovers : List (List (Cell × Cell)) :=
  searchCoversFuel 12 allCells

private lemma rawCovers_length : rawCovers.length = 11 := by
  decide

private def pairsDisjBool : List (Cell × Cell) → Bool
  | [] => true
  | p :: ps => ps.all (fun q => decide (p.1 ≠ q.1 ∧ p.1 ≠ q.2)) && pairsDisjBool ps

private lemma pairsDisjBool_imp :
    ∀ L, pairsDisjBool L = true → L.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2)
  | [], _ => List.Pairwise.nil
  | p :: ps, h => by
    simp only [pairsDisjBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (pairsDisjBool_imp ps h.2)

private def coverValidBool (L : List (Cell × Cell)) : Bool :=
  decide (L.length = 6) &&
  L.all (fun p => decide (p.1 ≠ p.2) && cellAdj p.1 p.2) &&
  allCells.all (fun x => L.any (fun p => decide (x = p.1 ∨ x = p.2))) &&
  pairsDisjBool L

private lemma rawCovers_valid_bool : rawCovers.all coverValidBool = true := by
  decide

private lemma rawCovers_valid :
    ∀ L ∈ rawCovers,
      L.length = 6 ∧
      (∀ p ∈ L, p.1 ≠ p.2 ∧ cellAdj p.1 p.2 = true) ∧
      (∀ x ∈ allCells, ∃ p ∈ L, x = p.1 ∨ x = p.2) ∧
      L.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2) := by
  intro L hL
  have h := List.all_eq_true.mp rawCovers_valid_bool L hL
  simp only [coverValidBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, pairsDisjBool_imp L h.2⟩

private def coversDistinct : List (List (Cell × Cell)) → Bool
  | [] => true
  | L :: Ls =>
    Ls.all (fun L₂ => L.any fun p => decide (p ∉ L₂ ∧ (p.2, p.1) ∉ L₂)) &&
    coversDistinct Ls

private lemma rawCovers_distinct_bool : coversDistinct rawCovers = true := by
  decide

private lemma coversDistinct_imp_pairwise :
    ∀ Ls, coversDistinct Ls = true →
      Ls.Pairwise (fun L₁ L₂ => ∃ p ∈ L₁, p ∉ L₂ ∧ (p.2, p.1) ∉ L₂)
  | [], _ => List.Pairwise.nil
  | L :: Ls, h => by
    simp only [coversDistinct, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (coversDistinct_imp_pairwise Ls h.2)

private lemma rawCovers_distinct :
    rawCovers.Pairwise (fun L₁ L₂ => ∃ p ∈ L₁, p ∉ L₂ ∧ (p.2, p.1) ∉ L₂) :=
  coversDistinct_imp_pairwise rawCovers rawCovers_distinct_bool

private def pairSets (L : List (Cell × Cell)) : Finset (Finset Cell) :=
  (L.map fun p => ({p.1, p.2} : Finset Cell)).toFinset

private lemma notMem_erase_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List α}, l.Nodup → x ∉ l.erase x
  | [], _ => by simp
  | a :: t, h => by
    have ⟨hat, ht⟩ := List.nodup_cons.mp h
    cases hax : (a == x)
    · have hne : a ≠ x := by simpa [beq_eq_false_iff_ne] using hax
      simp [hax]
      exact ⟨Ne.symm hne, notMem_erase_of_nodup ht⟩
    · have heq : a = x := by simpa [beq_iff_eq] using hax
      subst heq
      simpa [List.erase_cons, hax] using hat

private lemma searchCoversFuel_complete :
    ∀ (n : ℕ) (l : List Cell), l.length ≤ n → l.Nodup →
      ∀ (S : Finset (Finset Cell)),
        (∀ d ∈ S, d.card = 2) →
        (∀ d ∈ S, ∀ i ∈ d, ∀ j ∈ d, i ≠ j → cellAdj i j = true) →
        (S : Set (Finset Cell)).PairwiseDisjoint id →
        S.biUnion id = l.toFinset →
        ∃ L ∈ searchCoversFuel n l, pairSets L = S := by
  intro n
  induction n with
  | zero =>
    intro l hlen _ S hcard _ _ hcov
    cases l with
    | nil =>
      have hS : S = ∅ := by
        by_contra hne
        obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hd2 := hcard d hd
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < d.card)
        have hmem : x ∈ S.biUnion id := Finset.mem_biUnion.mpr ⟨d, hd, hx⟩
        rw [hcov] at hmem
        simp at hmem
      subst hS
      exact ⟨[], by simp [searchCoversFuel], by simp [pairSets]⟩
    | cons _ _ =>
      simp at hlen
  | succ n ih =>
    intro l hlen hnodup S hcard hadj hdisj hcov
    cases l with
    | nil =>
      have hS : S = ∅ := by
        by_contra hne
        obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hd2 := hcard d hd
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < d.card)
        have hmem : x ∈ S.biUnion id := Finset.mem_biUnion.mpr ⟨d, hd, hx⟩
        rw [hcov] at hmem
        simp at hmem
      subst hS
      exact ⟨[], by simp [searchCoversFuel], by simp [pairSets]⟩
    | cons c rest =>
      have hnodup' := List.nodup_cons.mp hnodup
      have hc_not_rest : c ∉ rest := hnodup'.1
      have hrest_nodup : rest.Nodup := hnodup'.2
      have hc_mem : c ∈ S.biUnion id := by
        rw [hcov]
        simp
      obtain ⟨d, hdS, hcd⟩ := Finset.mem_biUnion.mp hc_mem
      change c ∈ d at hcd
      have hd2 : d.card = 2 := hcard d hdS
      have herase_card : (d.erase c).card = 1 := by
        rw [Finset.card_erase_of_mem hcd, hd2]
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp herase_card
      have hv_mem_erase : v ∈ d.erase c := by rw [hv_eq]; simp
      have hvc : v ≠ c := (Finset.mem_erase.mp hv_mem_erase).1
      have hvd : v ∈ d := (Finset.mem_erase.mp hv_mem_erase).2
      have hd_eq : d = ({c, v} : Finset Cell) := by
        ext x
        by_cases hxc : x = c
        · subst hxc; simp [hcd]
        · have : x ∈ d.erase c ↔ x ∈ ({v} : Finset Cell) := by rw [hv_eq]
          simp only [Finset.mem_erase, Finset.mem_singleton, Finset.mem_insert] at this ⊢
          tauto
      have hadj_cv : cellAdj c v = true := hadj d hdS c hcd v hvd (Ne.symm hvc)
      have hv_nb : v ∈ cellNeighbors c := (mem_cellNeighbors c v).mpr hadj_cv
      have hv_in_cov : v ∈ (c :: rest).toFinset := by
        rw [← hcov]
        exact Finset.mem_biUnion.mpr ⟨d, hdS, hvd⟩
      have hv_rest : v ∈ rest := by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hv_in_cov
        exact hv_in_cov.resolve_left hvc
      let S' := S.erase d
      let l' := rest.erase v
      have hl'_len : l'.length ≤ n := by
        have h1 : l'.length ≤ rest.length := List.length_erase_le
        have h2 : rest.length + 1 ≤ n + 1 := by simpa using hlen
        omega
      have hl'_nodup : l'.Nodup := hrest_nodup.erase v
      have hcard' : ∀ d' ∈ S', d'.card = 2 := fun d' hd' => hcard d' (Finset.mem_of_mem_erase hd')
      have hadj' : ∀ d' ∈ S', ∀ i ∈ d', ∀ j ∈ d', i ≠ j → cellAdj i j = true :=
        fun d' hd' => hadj d' (Finset.mem_of_mem_erase hd')
      have hdisj' : (S' : Set (Finset Cell)).PairwiseDisjoint id :=
        hdisj.subset (by intro x hx; exact Finset.mem_of_mem_erase hx)
      have hcov' : S'.biUnion id = l'.toFinset := by
        ext x
        constructor
        · intro hx
          obtain ⟨d', hd'S', hxd'⟩ := Finset.mem_biUnion.mp hx
          change x ∈ d' at hxd'
          have hd'S : d' ∈ S := Finset.mem_of_mem_erase hd'S'
          have hd'_ne : d' ≠ d := (Finset.mem_erase.mp hd'S').1
          have hdisj_dd' : Disjoint d' d := hdisj hd'S hdS hd'_ne
          have hxn_d : x ∉ d := Finset.disjoint_left.mp hdisj_dd' hxd'
          have hxc : x ≠ c := fun h => hxn_d (h ▸ hcd)
          have hxv : x ≠ v := fun h => hxn_d (h ▸ hvd)
          have hx_in : x ∈ (c :: rest).toFinset := by
            rw [← hcov]
            exact Finset.mem_biUnion.mpr ⟨d', hd'S, hxd'⟩
          have hx_rest : x ∈ rest := by
            simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx_in
            exact hx_in.resolve_left hxc
          rw [List.mem_toFinset]
          exact (List.mem_erase_of_ne hxv).mpr hx_rest
        · intro hx
          rw [List.mem_toFinset] at hx
          have hx_ne_v : x ≠ v := by
            intro hxv
            subst hxv
            exact notMem_erase_of_nodup hrest_nodup hx
          have hx_rest : x ∈ rest := List.mem_of_mem_erase hx
          have hx_ne_c : x ≠ c := fun h => hc_not_rest (h ▸ hx_rest)
          have hx_in : x ∈ S.biUnion id := by
            rw [hcov]
            simp [hx_rest]
          obtain ⟨d', hd'S, hxd'⟩ := Finset.mem_biUnion.mp hx_in
          change x ∈ d' at hxd'
          have hd'_ne : d' ≠ d := by
            intro heq
            subst heq
            rw [hd_eq] at hxd'
            simp [hx_ne_c, hx_ne_v] at hxd'
          exact Finset.mem_biUnion.mpr ⟨d', Finset.mem_erase.mpr ⟨hd'_ne, hd'S⟩, hxd'⟩
      obtain ⟨L', hL'_mem, hL'_eq⟩ := ih l' hl'_len hl'_nodup S' hcard' hadj' hdisj' hcov'
      refine ⟨(c, v) :: L', ?_, ?_⟩
      · simp only [searchCoversFuel, List.mem_flatMap]
        refine ⟨v, hv_nb, ?_⟩
        rw [if_pos hv_rest]
        simp only [List.mem_map]
        exact ⟨L', hL'_mem, rfl⟩
      · simp only [pairSets, List.map_cons, List.toFinset_cons]
        rw [← pairSets, hL'_eq, ← hd_eq]
        exact Finset.insert_erase hdS

private lemma domino_carrier_inj {n k : ℕ} : Function.Injective (Domino.carrier (n := n) (k := k)) := by
  rintro ⟨c₁, _, _⟩ ⟨c₂, _, _⟩ (rfl : c₁ = c₂)
  rfl

private lemma perfectCover_pairwiseDisjoint (p : PerfectCover 3 2) :
    ((p.d_set.image Domino.carrier : Finset (Finset Cell)) : Set (Finset Cell)).PairwiseDisjoint id := by
  let S := p.d_set.image Domino.carrier
  have hScard : S.card = 6 := by
    rw [Finset.card_image_of_injective _ domino_carrier_inj, p.d_card]
  have hcov : S.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, S, Finset.mem_image]
    obtain ⟨d, hd, hxd⟩ := p.covers x
    exact ⟨d.carrier, ⟨d, hd, rfl⟩, hxd⟩
  have hcard2 : ∀ c ∈ S, c.card = 2 := by
    intro c hc
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hc
    exact d.card
  intro c₁ hc₁ c₂ hc₂ hne
  rw [Function.onFun, id_eq, Finset.disjoint_iff_inter_eq_empty]
  by_contra hinter
  have hinter_pos : 0 < (c₁ ∩ c₂).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hinter)
  have hunion_lt : (c₁ ∪ c₂).card < 4 := by
    have h := Finset.card_union_add_card_inter c₁ c₂
    have h1 := hcard2 c₁ hc₁
    have h2 := hcard2 c₂ hc₂
    omega
  let R := (S.erase c₁).erase c₂
  have hRcard : R.card = 4 := by
    have hc₂_mem : c₂ ∈ S.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩
    rw [Finset.card_erase_of_mem hc₂_mem, Finset.card_erase_of_mem hc₁, hScard]
  have hsub : (Finset.univ : Finset Cell) ⊆ (c₁ ∪ c₂) ∪ R.biUnion id := by
    intro x _
    have hx : x ∈ S.biUnion id := by rw [hcov]; exact Finset.mem_univ x
    obtain ⟨c, hcS, hxc⟩ := Finset.mem_biUnion.mp hx
    by_cases h1 : c = c₁
    · subst h1; exact Finset.mem_union_left _ (Finset.mem_union_left _ hxc)
    · by_cases h2 : c = c₂
      · subst h2; exact Finset.mem_union_left _ (Finset.mem_union_right _ hxc)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hcS⟩⟩, hxc⟩)
  have hRbound : (R.biUnion id).card ≤ 8 := by
    calc (R.biUnion id).card
        ≤ ∑ c ∈ R, c.card := Finset.card_biUnion_le
      _ = ∑ _c ∈ R, 2 := Finset.sum_congr rfl (fun c hc =>
            hcard2 c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)))
      _ = R.card * 2 := by simp
      _ = 8 := by rw [hRcard]
  have huniv_card : (Finset.univ : Finset Cell).card = 12 := by decide
  have hle : (Finset.univ : Finset Cell).card ≤ (c₁ ∪ c₂).card + (R.biUnion id).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  omega

private lemma perfectCover_eq_pairSets (p : PerfectCover 3 2) :
    ∃ L ∈ rawCovers, p.d_set.image Domino.carrier = pairSets L := by
  obtain ⟨L, hLmem, hLeq⟩ := searchCoversFuel_complete 12 allCells (by rw [allCells_length]) allCells_nodup
    (p.d_set.image Domino.carrier)
    (by intro c hc; obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hc; exact d.card)
    (by intro c hc i hi j hj hij; obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hc;
        exact (cellAdj_iff i j).mpr (d.position i hi j hj hij))
    (perfectCover_pairwiseDisjoint p)
    (by
      rw [allCells_toFinset]
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, Finset.mem_image]
      obtain ⟨d, hd, hxd⟩ := p.covers x
      exact ⟨d.carrier, ⟨d, hd, rfl⟩, hxd⟩)
  exact ⟨L, hLmem, hLeq.symm⟩

private noncomputable def mkCoverFromRaw (L : List (Cell × Cell)) (hL : L ∈ rawCovers) :
    PerfectCover 3 2 := by
  classical
  let hval := rawCovers_valid L hL
  let hlen : L.length = 6 := hval.1
  let hpair : ∀ p ∈ L, p.1 ≠ p.2 ∧ cellAdj p.1 p.2 = true := hval.2.1
  let hcov : ∀ x ∈ allCells, ∃ p ∈ L, x = p.1 ∨ x = p.2 := hval.2.2.1
  let hpw : L.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2) := hval.2.2.2
  let mkDom : (p : Cell × Cell) → p ∈ L → Domino 3 2 := fun p hp =>
    { carrier := {p.1, p.2}
      card := Finset.card_pair (hpair p hp).1
      position := fun i hi j hj hij => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        have hadj := (hpair p hp).2
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hij
        · exact (cellAdj_iff _ _).mp hadj
        · exact (cellAdj_iff _ _).mp (cellAdj_symm _ _ hadj)
        · exact absurd rfl hij }
  let dlist : List (Domino 3 2) := L.attach.map (fun x => mkDom x.1 x.2)
  have hdlist_nodup : dlist.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    have hval_eq : L.attach.map Subtype.val = L := by
      simpa using (List.attach_map_val (l := L) (f := id))
    have hpw_map : (L.attach.map Subtype.val).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2) := by
      rw [hval_eq]
      exact hpw
    have hpw_att := List.pairwise_map.mp hpw_map
    refine hpw_att.imp ?_
    intro a b hab heq
    have hcar : ({a.1.1, a.1.2} : Finset Cell) = {b.1.1, b.1.2} := congrArg Domino.carrier heq
    have hmem : a.1.1 ∈ ({b.1.1, b.1.2} : Finset Cell) := by rw [← hcar]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hab.1 h1
    · exact hab.2 h2
  exact
    { d_set := dlist.toFinset
      d_card := by
        rw [List.toFinset_card_of_nodup hdlist_nodup]
        simp [dlist, hlen]
      covers := fun x => by
        obtain ⟨p, hpL, hx⟩ := hcov x (mem_allCells x)
        refine ⟨mkDom p hpL, List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨p, hpL⟩, List.mem_attach _ _, rfl⟩), ?_⟩
        simp only [mkDom, Finset.mem_insert, Finset.mem_singleton]
        exact hx }

private lemma mkCoverFromRaw_image (L : List (Cell × Cell)) (hL : L ∈ rawCovers) :
    (mkCoverFromRaw L hL).d_set.image Domino.carrier = pairSets L := by
  classical
  ext c
  simp only [mkCoverFromRaw, pairSets, Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨a, ha⟩, _, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩, rfl⟩

/--
Find the number of different perfect covers of a 3-by-4 chessboard by dominoes.
-/
theorem brualdi_ch1_5 : Fintype.card (PerfectCover 3 2) = brualdi_ch1_5_solution := by
  let g : Fin 11 → PerfectCover 3 2 := fun i =>
    let idx : Fin rawCovers.length := i.cast rawCovers_length.symm
    mkCoverFromRaw (rawCovers.get idx) (List.get_mem rawCovers idx)
  have hg_lt_ne : ∀ i₁ i₂ : Fin 11, i₁.val < i₂.val → g i₁ ≠ g i₂ := by
    intro i₁ i₂ hlt h
    let idx₁ : Fin rawCovers.length := i₁.cast rawCovers_length.symm
    let idx₂ : Fin rawCovers.length := i₂.cast rawCovers_length.symm
    have hidx_lt : idx₁.val < idx₂.val := hlt
    have hrel := List.pairwise_iff_get.mp rawCovers_distinct idx₁ idx₂ hidx_lt
    obtain ⟨p, hp1, hp2, hp2'⟩ := hrel
    have himg : pairSets (rawCovers.get idx₁) = pairSets (rawCovers.get idx₂) := by
      rw [← mkCoverFromRaw_image _ (List.get_mem rawCovers idx₁),
          ← mkCoverFromRaw_image _ (List.get_mem rawCovers idx₂)]
      exact congrArg (fun x : PerfectCover 3 2 => x.d_set.image Domino.carrier) h
    have hmem : ({p.1, p.2} : Finset Cell) ∈ pairSets (rawCovers.get idx₂) := by
      rw [← himg]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp1, rfl⟩)
    obtain ⟨q, hq2, hqeq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    have hq1_mem : q.1 ∈ ({p.1, p.2} : Finset Cell) := by rw [← hqeq]; simp
    have hq2_mem : q.2 ∈ ({p.1, p.2} : Finset Cell) := by rw [← hqeq]; simp
    have hq_ne : q.1 ≠ q.2 := (rawCovers_valid _ (List.get_mem rawCovers idx₂)).2.1 q hq2 |>.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_mem hq2_mem
    rcases hq1_mem with hq1 | hq1 <;> rcases hq2_mem with hq2' | hq2'
    · exact hq_ne (hq1.trans hq2'.symm)
    · have hqp : q = p := Prod.ext hq1 hq2'
      exact hp2 (hqp ▸ hq2)
    · have hqp : q = (p.2, p.1) := Prod.ext hq1 hq2'
      exact hp2' (hqp ▸ hq2)
    · exact hq_ne (hq1.trans hq2'.symm)
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hg_lt_ne i₁ i₂ hlt h
    · exact hg_lt_ne i₂ i₁ hgt h.symm
  have hg_surj : Function.Surjective g := by
    intro p
    obtain ⟨L, hLmem, hLeq⟩ := perfectCover_eq_pairSets p
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hLmem
    refine ⟨idx.cast rawCovers_length, ?_⟩
    have hcast : (idx.cast rawCovers_length).cast rawCovers_length.symm = idx := by
      ext; rfl
    have himg : (g (idx.cast rawCovers_length)).d_set.image Domino.carrier =
        p.d_set.image Domino.carrier := by
      dsimp [g]
      rw [mkCoverFromRaw_image]
      simp only [List.get_eq_getElem] at hidx
      rw [hidx, hLeq]
    have hset : (g (idx.cast rawCovers_length)).d_set = p.d_set := by
      ext d
      have hiff : d.carrier ∈ (g (idx.cast rawCovers_length)).d_set.image Domino.carrier ↔
          d.carrier ∈ p.d_set.image Domino.carrier := by rw [himg]
      simpa [Finset.mem_image, domino_carrier_inj.eq_iff] using hiff
    cases hg_val : g (idx.cast rawCovers_length)
    cases p
    rw [hg_val] at hset
    simp only at hset
    subst hset
    rfl
  have heq : Fintype.card (Fin 11) = Fintype.card (PerfectCover 3 2) :=
    Fintype.card_of_bijective ⟨hg_inj, hg_surj⟩
  rw [← heq, Fintype.card_fin]
