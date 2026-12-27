import Mathlib

private lemma neighborFinset_subset_erase {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    G.neighborFinset v ⊆ Finset.univ.erase v := by
  intro w hw
  rw [Finset.mem_erase]
  refine ⟨?_, Finset.mem_univ w⟩
  intro hwv
  exact G.notMem_neighborFinset_self v (by simpa [hwv] using hw)

private lemma degree_lt_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (h_n : n ≥ 2) :
    G.degree v < n := by
  have hcard : (G.neighborFinset v).card ≤ (Finset.univ.erase v).card :=
    Finset.card_le_card (neighborFinset_subset_erase G v)
  have herase : (Finset.univ.erase v).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  have hle : G.degree v ≤ n - 1 := by
    calc G.degree v = (G.neighborFinset v).card := rfl
      _ ≤ (Finset.univ.erase v).card := hcard
      _ = n - 1 := herase
  omega

private lemma adj_of_degree_eq_card_sub_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u w : Fin n) (hdeg : G.degree u = n - 1) (hne : w ≠ u) :
    G.Adj u w := by
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u :=
    neighborFinset_subset_erase G u
  have herase : (Finset.univ.erase u).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u)]
    simp
  have heq : G.neighborFinset u = Finset.univ.erase u := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [herase, ← hdeg]
    exact le_rfl
  have hw : w ∈ G.neighborFinset u := by
    rw [heq, Finset.mem_erase]
    exact ⟨hne, Finset.mem_univ w⟩
  exact (SimpleGraph.mem_neighborFinset G u w).mp hw

/--
Use the pigeonhole principle to prove that a graph of order n ≥ 2 always has two vertices of the same degree.
-/
theorem brualdi_ch11_5 (n : ℕ) (h_n: n ≥ 2) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ v1 v2, v1 ≠ v2 ∧ G.degree v1 = G.degree v2 := by
  by_cases h0 : ∃ z, G.degree z = 0
  · let t : Finset ℕ := (Finset.range n).erase (n - 1)
    have htcard : t.card = n - 1 := by
      change ((Finset.range n).erase (n - 1)).card = n - 1
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega))]
      simp
    have hmaps : ∀ v : Fin n, G.degree v ∈ t := by
      intro v
      change G.degree v ∈ (Finset.range n).erase (n - 1)
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_range.mpr (degree_lt_card G v h_n)⟩
      intro hv
      obtain ⟨z, hz⟩ := h0
      have hne : z ≠ v := by
        intro hzv
        rw [hzv] at hz
        omega
      have hadj : G.Adj v z :=
        adj_of_degree_eq_card_sub_one G v z hv hne
      have hpos : 0 < G.degree z := by
        change 0 < (G.neighborFinset z).card
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G z v).mpr hadj.symm⟩
      omega
    have hlt : t.card < (Finset.univ : Finset (Fin n)).card := by
      rw [htcard, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨v1, _, v2, _, hne, hdeg⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := (Finset.univ : Finset (Fin n))) (t := t)
        (f := fun v : Fin n => G.degree v) hlt
        (by intro v _; exact hmaps v)
    exact ⟨v1, v2, hne, hdeg⟩
  · let t : Finset ℕ := (Finset.range n).erase 0
    have htcard : t.card = n - 1 := by
      change ((Finset.range n).erase 0).card = n - 1
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega))]
      simp
    have hmaps : ∀ v : Fin n, G.degree v ∈ t := by
      intro v
      change G.degree v ∈ (Finset.range n).erase 0
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_range.mpr (degree_lt_card G v h_n)⟩
      intro hv
      exact h0 ⟨v, hv⟩
    have hlt : t.card < (Finset.univ : Finset (Fin n)).card := by
      rw [htcard, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨v1, _, v2, _, hne, hdeg⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := (Finset.univ : Finset (Fin n))) (t := t)
        (f := fun v : Fin n => G.degree v) hlt
        (by intro v _; exact hmaps v)
    exact ⟨v1, v2, hne, hdeg⟩
