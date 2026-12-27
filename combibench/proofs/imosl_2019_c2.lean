import Mathlib

private lemma greedy_small {α : Type*} [DecidableEq α] (L : Finset α) (w : α → ℝ)
    (hle : ∀ i ∈ L, w i ≤ 2) (r : ℝ) (hr0 : 0 ≤ r) (hrL : r ≤ ∑ i ∈ L, w i) :
    ∃ S ⊆ L, r ≤ ∑ i ∈ S, w i ∧ ∑ i ∈ S, w i ≤ r + 2 := by
  let P : Finset α → Prop := fun S => S ⊆ L ∧ r ≤ ∑ i ∈ S, w i
  have hne : (L.powerset.filter (fun S => r ≤ ∑ i ∈ S, w i)).Nonempty :=
    ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self L, hrL⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ :=
    Finset.exists_min_image (L.powerset.filter (fun S => r ≤ ∑ i ∈ S, w i)) Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_powerset] at hSmem
  refine ⟨S, hSmem.1, hSmem.2, ?_⟩
  by_cases hSe : S = ∅
  · subst hSe
    simp only [Finset.sum_empty]
    linarith
  · obtain ⟨x, hxS⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
    have hxL : x ∈ L := hSmem.1 hxS
    have hlt : ∑ i ∈ S.erase x, w i < r := by
      by_contra hge
      push_neg at hge
      have hmem : S.erase x ∈ L.powerset.filter (fun T => r ≤ ∑ i ∈ T, w i) := by
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨(Finset.erase_subset x S).trans hSmem.1, hge⟩
      have hcard := hSmin (S.erase x) hmem
      have hltc : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hxS
      omega
    have hsum : ∑ i ∈ S, w i = (∑ i ∈ S.erase x, w i) + w x := by
      rw [← Finset.add_sum_erase S w hxS, add_comm]
    linarith [hle x hxL]

/--
You are given a set of $n$ blocks, each weighing at least 1; their total weight is $2 n$. Prove that for every real number $r$ with $0 \leqslant r \leqslant 2 n-2$ you can choose a subset of the blocks whose total weight is at least $r$ but at most $r+2$.
-/
theorem imosl_2019_c2 (n : ℕ) (blocks : Fin n → ℝ) (h1 : ∀ i, blocks i ≥ 1)
    (h2 : ∑ i, blocks i = 2 * n) :
    ∀ r : ℝ, 0 ≤ r ∧ r ≤ 2 * n - 2 →
      ∃ (s : Finset (Fin n)), (∑ i ∈ s, blocks i) ≥ r ∧ (∑ i ∈ s, blocks i) ≤ r + 2 := by
  classical
  intro r ⟨hr0, hr2n⟩
  let L : Finset (Fin n) := Finset.univ.filter (fun i => blocks i ≤ 2)
  let B : Finset (Fin n) := Finset.univ.filter (fun i => ¬ blocks i ≤ 2)
  have hdisj : Disjoint L B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : L ∪ B = Finset.univ := Finset.filter_union_filter_neg_eq _ _
  have hsum_split : (∑ i ∈ L, blocks i) + (∑ i ∈ B, blocks i) = 2 * n := by
    rw [← Finset.sum_union hdisj, hunion, h2]
  have hcard_split : (L.card : ℝ) + (B.card : ℝ) = n := by
    have hc : L.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hc
  have hdiff_eq : ∑ i ∈ B, (blocks i - 2) = ∑ i ∈ L, (2 - blocks i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hB_le_WL : ∑ i ∈ B, (blocks i - 2) ≤ ∑ i ∈ L, blocks i := by
    rw [hdiff_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [h1 i]
  have hwb_le : ∀ b ∈ B, blocks b ≤ (∑ i ∈ L, blocks i) + 2 := by
    intro b hb
    have hsingle : blocks b - 2 ≤ ∑ i ∈ B, (blocks i - 2) :=
      Finset.single_le_sum (f := fun i => blocks i - 2)
        (fun i hi => sub_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hi).2)) hb
    linarith only [hsingle, hB_le_WL]
  let cand := B.powerset.filter (fun T => ∑ i ∈ T, blocks i ≤ r)
  have hne : cand.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [cand, hr0]
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image cand Finset.card hne
  have hTsub : T ⊆ B := (Finset.mem_powerset.mp (Finset.mem_filter.mp hTmem).1)
  have hTsum : ∑ i ∈ T, blocks i ≤ r := (Finset.mem_filter.mp hTmem).2
  by_cases hcase : r ≤ (∑ i ∈ T, blocks i) + (∑ i ∈ L, blocks i)
  · have hleL : ∀ i ∈ L, blocks i ≤ 2 := fun i hi => (Finset.mem_filter.mp hi).2
    obtain ⟨S, hSL, hS1, hS2⟩ :=
      greedy_small L blocks hleL (r - ∑ i ∈ T, blocks i) (by linarith) (by linarith)
    have hTS : Disjoint T S := Disjoint.mono hTsub hSL hdisj.symm
    refine ⟨T ∪ S, ?_, ?_⟩
    · rw [Finset.sum_union hTS]; linarith
    · rw [Finset.sum_union hTS]; linarith
  · push_neg at hcase
    have hneTB : T ≠ B := by
      intro hEq
      subst hEq
      linarith
    have hssub : T ⊂ B := ssubset_iff_subset_ne.mpr ⟨hTsub, hneTB⟩
    obtain ⟨b, hbB, hbT⟩ := Finset.exists_of_ssubset hssub
    refine ⟨insert b T, ?_, ?_⟩
    · have hgt : r < ∑ i ∈ insert b T, blocks i := by
        by_contra hle
        push_neg at hle
        have hmem : insert b T ∈ cand := by
          simp only [cand, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.insert_subset hbB hTsub, hle⟩
        have hcard := hTmax (insert b T) hmem
        rw [Finset.card_insert_of_notMem hbT] at hcard
        omega
      linarith
    · rw [Finset.sum_insert hbT]
      linarith [hwb_le b hbB]
