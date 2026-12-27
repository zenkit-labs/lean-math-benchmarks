import Mathlib

open SimpleGraph Finset

abbrev Ladies := Fin 100

private lemma card_neighbor_inter_eq_sum (G : SimpleGraph Ladies) [DecidableRel G.Adj]
    (x : Ladies) (S : Finset Ladies) :
    (G.neighborFinset x ∩ S).card = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset, and_comm]

theorem balticway_2015_p7 (had_tea: SimpleGraph (Ladies)) [DecidableRel had_tea.Adj]
    (h_had_tea_with_56: ∀ l : Ladies, had_tea.degree l = 56)
    (h_board: ∃ board : Finset Ladies, board.card = 50 ∧ had_tea.IsClique board) :
    ∃ group1 group2: Finset Ladies,
      group1 ∪ group2 = Finset.univ
      ∧ Disjoint group1 group2
      ∧ had_tea.IsClique group1
      ∧ had_tea.IsClique group2  := by
  classical
  rcases h_board with ⟨B, hBcard, hBclique⟩
  let C : Finset Ladies := Bᶜ
  have hCcard : C.card = 50 := by
    have h1 : C = Bᶜ := rfl
    rw [h1, Finset.card_compl, hBcard, Fintype.card_fin]
  have hNcard : ∀ x : Ladies, (had_tea.neighborFinset x).card = 56 := by
    intro x
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact h_had_tea_with_56 x
  have hsplit : ∀ x : Ladies,
      (had_tea.neighborFinset x ∩ B).card + (had_tea.neighborFinset x ∩ C).card = 56 := by
    intro x
    let N := had_tea.neighborFinset x
    have hdisj : Disjoint (N ∩ B) (N ∩ C) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hz2).2) (Finset.mem_inter.mp hz1).2
    have hunion : (N ∩ B) ∪ (N ∩ C) = N := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, C]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact hNcard x
  have hCrossFromB : ∀ b ∈ B, (had_tea.neighborFinset b ∩ C).card = 7 := by
    intro b hb
    have hInter : had_tea.neighborFinset b ∩ B = B.erase b := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hAdj, hxB⟩
        exact ⟨hAdj.ne.symm, hxB⟩
      · rintro ⟨hxb, hxB⟩
        exact ⟨hBclique hb hxB hxb.symm, hxB⟩
    have hInterCard : (had_tea.neighborFinset b ∩ B).card = 49 := by
      rw [hInter, Finset.card_erase_of_mem hb, hBcard]
    have hs := hsplit b
    omega
  have hSumB : ∑ b ∈ B, (had_tea.neighborFinset b ∩ C).card = 350 := by
    calc
      ∑ b ∈ B, (had_tea.neighborFinset b ∩ C).card = ∑ _b ∈ B, 7 := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        exact hCrossFromB b hb
      _ = 350 := by simp [hBcard]
  have hDouble :
      ∑ b ∈ B, (had_tea.neighborFinset b ∩ C).card =
      ∑ c ∈ C, (had_tea.neighborFinset c ∩ B).card := by
    calc
      ∑ b ∈ B, (had_tea.neighborFinset b ∩ C).card
          = ∑ b ∈ B, ∑ c ∈ C, if had_tea.Adj b c then 1 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro b _
            exact card_neighbor_inter_eq_sum had_tea b C
      _ = ∑ c ∈ C, ∑ b ∈ B, if had_tea.Adj b c then 1 else 0 := Finset.sum_comm
      _ = ∑ c ∈ C, ∑ b ∈ B, if had_tea.Adj c b then 1 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro c _
            refine Finset.sum_congr rfl ?_
            intro b _
            simp [had_tea.adj_comm]
      _ = ∑ c ∈ C, (had_tea.neighborFinset c ∩ B).card := by
            refine Finset.sum_congr rfl ?_
            intro c _
            exact (card_neighbor_inter_eq_sum had_tea c B).symm
  have hSubC : ∀ c ∈ C, had_tea.neighborFinset c ∩ C ⊆ C.erase c := by
    intro c _ x hx
    rcases Finset.mem_inter.mp hx with ⟨hxN, hxC⟩
    have hAdj : had_tea.Adj c x := (SimpleGraph.mem_neighborFinset had_tea c x).mp hxN
    exact Finset.mem_erase.mpr ⟨hAdj.ne.symm, hxC⟩
  have hClower : ∀ c ∈ C, 7 ≤ (had_tea.neighborFinset c ∩ B).card := by
    intro c hc
    have hNC_le : (had_tea.neighborFinset c ∩ C).card ≤ 49 := by
      have hle := Finset.card_le_card (hSubC c hc)
      rw [Finset.card_erase_of_mem hc, hCcard] at hle
      simpa using hle
    have hs := hsplit c
    omega
  have hSumC : ∑ c ∈ C, (had_tea.neighborFinset c ∩ B).card = 350 := by
    rw [← hDouble, hSumB]
  have hCeq7 : ∀ c ∈ C, (had_tea.neighborFinset c ∩ B).card = 7 := by
    intro c hc
    by_contra hne
    have hge8 : 8 ≤ (had_tea.neighborFinset c ∩ B).card := by
      have := hClower c hc
      omega
    have herase : ∑ x ∈ C.erase c, 7 ≤ ∑ x ∈ C.erase c, (had_tea.neighborFinset x ∩ B).card := by
      refine Finset.sum_le_sum ?_
      intro x hx
      exact hClower x (Finset.mem_of_mem_erase hx)
    have herase7 : ∑ _x ∈ C.erase c, 7 = 343 := by
      simp [Finset.card_erase_of_mem hc, hCcard]
    have hdecomp :
        (had_tea.neighborFinset c ∩ B).card + ∑ x ∈ C.erase c, (had_tea.neighborFinset x ∩ B).card =
          ∑ x ∈ C, (had_tea.neighborFinset x ∩ B).card :=
      Finset.add_sum_erase C (fun x => (had_tea.neighborFinset x ∩ B).card) hc
    omega
  have hCliqueC : had_tea.IsClique (C : Set Ladies) := by
    rw [SimpleGraph.isClique_iff, Set.Pairwise]
    intro x hx y hy hxy
    have hxC : x ∈ C := hx
    have hyC : y ∈ C := hy
    have hB7 := hCeq7 x hxC
    have hs := hsplit x
    have hNC49 : (had_tea.neighborFinset x ∩ C).card = 49 := by omega
    have herase49 : (C.erase x).card = 49 := by
      rw [Finset.card_erase_of_mem hxC, hCcard]
    have heq : had_tea.neighborFinset x ∩ C = C.erase x := by
      apply Finset.eq_of_subset_of_card_le (hSubC x hxC)
      rw [hNC49, herase49]
    have hyErase : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyC⟩
    have hyInter : y ∈ had_tea.neighborFinset x ∩ C := heq ▸ hyErase
    exact (SimpleGraph.mem_neighborFinset had_tea x y).mp (Finset.mem_inter.mp hyInter).1
  refine ⟨B, C, ?_, ?_, hBclique, hCliqueC⟩
  · ext x
    simp [C]
  · rw [Finset.disjoint_left]
    intro x hxB hxC
    exact (Finset.mem_compl.mp hxC) hxB
