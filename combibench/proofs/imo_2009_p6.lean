import Mathlib

open BigOperators Finset

namespace Imo2009P6Aux

private lemma list_sum_take_mono (l : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  have heq : l.take j = l.take i ++ (l.drop i).take (j - i) := by
    rw [← List.take_add]
    congr 1
    omega
  rw [heq, List.sum_append]
  omega

private lemma list_sum_take_succ (l : List ℕ) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.sum_append]
  simp

private lemma insert_at_nodup (l : List ℕ) (k : ℕ) (a : ℕ)
    (hl : l.Nodup) (ha : a ∉ l) :
    (l.take k ++ [a] ++ l.drop k).Nodup := by
  have h1 : (l.take k ++ l.drop k).Nodup := by simpa [List.take_append_drop] using hl
  rw [List.nodup_append] at h1
  rw [List.append_assoc, List.singleton_append, List.nodup_append]
  refine ⟨h1.1, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, h1.2.1⟩
    intro hmem
    exact ha (List.mem_of_mem_drop hmem)
  · intro x hx y hy hxy
    subst hxy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ha (List.mem_of_mem_take hx)
    · exact h1.2.2 x hx x hy rfl

private lemma insert_at_toFinset (l : List ℕ) (k : ℕ) (a : ℕ) :
    (l.take k ++ [a] ++ l.drop k).toFinset = insert a l.toFinset := by
  ext x
  simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ((hx | rfl) | hx)
    · exact Or.inr (List.mem_of_mem_take hx)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop hx)
  · rintro (rfl | hx)
    · exact Or.inl (Or.inr rfl)
    · have hmem : x ∈ l.take k ++ l.drop k := by simpa [List.take_append_drop] using hx
      rw [List.mem_append] at hmem
      rcases hmem with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

private lemma insert_at_take_le (l : List ℕ) (k a i : ℕ) (hk : k ≤ l.length) (hi : i ≤ k) :
    (l.take k ++ [a] ++ l.drop k).take i = l.take i := by
  rw [List.append_assoc, List.take_append_of_le_length (by simp [List.length_take]; omega)]
  rw [List.take_take, Nat.min_eq_left hi]

private lemma insert_at_take_gt_sum (l : List ℕ) (k a i : ℕ)
    (hk : k ≤ l.length) (hi : k < i) :
    ((l.take k ++ [a] ++ l.drop k).take i).sum = (l.take (i - 1)).sum + a := by
  have hlen : (l.take k).length = k := by simp [List.length_take]; omega
  rw [List.append_assoc, List.take_append]
  have h1 : (l.take k).take i = l.take k := List.take_of_length_le (by omega)
  rw [h1, hlen]
  have hsub : i - k = (i - 1 - k) + 1 := by omega
  rw [hsub]
  simp only [List.singleton_append, List.take_succ_cons, List.sum_append, List.sum_cons]
  have htake : l.take (i - 1) = l.take k ++ (l.drop k).take (i - 1 - k) := by
    rw [← List.take_add]
    congr 1
    omega
  rw [htake, List.sum_append]
  omega

private lemma list_sum_eq_finset_sum (l : List ℕ) (hl : l.Nodup) :
    l.sum = ∑ x ∈ l.toFinset, x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), ih hl.2]

private lemma grasshopper_list :
    ∀ n : ℕ, n ≥ 1 →
    ∀ (A M : Finset ℕ), A.card = n → (∀ x ∈ A, 0 < x) →
      M.card ≤ n - 1 → (∀ m ∈ M, 0 < m) → (∑ x ∈ A, x) ∉ M →
      ∃ l : List ℕ, l.Nodup ∧ l.toFinset = A ∧
        ∀ i, 1 ≤ i → i ≤ l.length → (l.take i).sum ∉ M := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ A M hA_card hA_pos hM_card hM_pos hsum_not_M
    by_cases hM_empty : M = ∅
    · subst hM_empty
      refine ⟨A.toList, Finset.nodup_toList A, by ext x; simp, ?_⟩
      intro i _ _
      simp
    have hM_ne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM_empty
    -- Since M is nonempty, M.card ≥ 1, so n ≥ 1!
    have hn_ge1 : n ≥ 1 := by
      have hpos : 0 < M.card := Finset.card_pos.mpr hM_ne
      omega
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a : ℕ := A.max' hA_ne
    have haA : a ∈ A := Finset.max'_mem A hA_ne
    let A' : Finset ℕ := A.erase a
    have hA'_card : A'.card = n := by
      rw [Finset.card_erase_of_mem haA, hA_card]
      omega
    have hA'_pos : ∀ x ∈ A', 0 < x := fun x hx => hA_pos x (Finset.mem_of_mem_erase hx)
    have hA'_lt_a : ∀ x ∈ A', x < a := by
      intro x hx
      rw [Finset.mem_erase] at hx
      exact lt_of_le_of_ne (Finset.le_max' A x hx.2) hx.1
    let S' : ℕ := ∑ x ∈ A', x
    have hsum_eq : ∑ x ∈ A, x = S' + a := by
      rw [← Finset.add_sum_erase A (fun x => x) haA]
      simp [S', A', add_comm]
    -- Split on whether S' ∈ M
    by_cases hS'_in_M : S' ∈ M
    · -- Subcase A: S' ∈ M
      by_cases hn1 : n = 1
      · -- n = 1, so A.card = 2, A' = {b} with b < a, M = {b}
        have hA'_card1 : A'.card = 1 := by omega
        obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hA'_card1
        have hbA' : b ∈ A' := by rw [hb_eq]; simp
        have hba : b < a := hA'_lt_a b hbA'
        have hS'_eq_b : S' = b := by simp [S', hb_eq]
        have hM_card1 : M.card = 1 := by
          have hpos : 0 < M.card := Finset.card_pos.mpr hM_ne
          omega
        have hM_eq : M = {b} := by
          obtain ⟨m0, hm0⟩ := Finset.card_eq_one.mp hM_card1
          have hbM : b ∈ M := hS'_eq_b ▸ hS'_in_M
          rw [hm0, Finset.mem_singleton] at hbM
          rw [hm0, hbM]
        refine ⟨[a, b], ?_, ?_, ?_⟩
        · simp [ne_of_gt hba]
        · ext x
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
            Finset.notMem_empty, or_false]
          constructor
          · rintro (rfl | rfl)
            · exact haA
            · exact Finset.mem_of_mem_erase hbA'
          · intro hxA
            by_cases hxa : x = a
            · exact Or.inl hxa
            · right
              have hxA' : x ∈ A' := Finset.mem_erase.mpr ⟨hxa, hxA⟩
              rw [hb_eq, Finset.mem_singleton] at hxA'
              exact hxA'
        · intro i hi1 hi2
          simp only [List.length_cons, List.length_nil] at hi2
          have hi_cases : i = 1 ∨ i = 2 := by omega
          rcases hi_cases with rfl | rfl
          · simp [hM_eq, ne_of_gt hba]
          · simp only [List.take_succ_cons, List.take_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [add_comm, ← hS'_eq_b, ← hsum_eq]
            exact hsum_not_M
      · -- Subcase A with n ≥ 2 (so A.card ≥ 3)
        have hn_ge2 : n ≥ 2 := by omega
        let m0 : ℕ := S'
        let M_low : Finset ℕ := M.filter (fun m => m < m0)
        let M_gt : Finset ℕ := M.filter (fun m => m0 < m ∧ a < m)
        let M_high : Finset ℕ := M_gt.image (fun m => m - a)
        let M' : Finset ℕ := M_low ∪ M_high
        have hM'_pos : ∀ x ∈ M', 0 < x := by
          intro x hx
          rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact hM_pos x (Finset.mem_filter.mp hx).1
          · rw [Finset.mem_image] at hx
            obtain ⟨m, hm, rfl⟩ := hx
            have hm' := (Finset.mem_filter.mp hm).2
            omega
        have hM'_card : M'.card ≤ n - 1 := by
          have hdisj : Disjoint M_low M_gt := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
          have hsub : M_low ∪ M_gt ⊆ M.erase m0 := by
            intro x hx
            rw [Finset.mem_erase]
            rw [Finset.mem_union] at hx
            rcases hx with h1 | h2
            · have h1' := Finset.mem_filter.mp h1
              exact ⟨ne_of_lt h1'.2, h1'.1⟩
            · have h2' := Finset.mem_filter.mp h2
              exact ⟨ne_of_gt h2'.2.1, h2'.1⟩
          have h1 : M'.card ≤ M_low.card + M_high.card := Finset.card_union_le _ _
          have h2 : M_high.card ≤ M_gt.card := Finset.card_image_le
          have h3 : M_low.card + M_gt.card = (M_low ∪ M_gt).card :=
            (Finset.card_union_of_disjoint hdisj).symm
          have h4 : (M_low ∪ M_gt).card ≤ (M.erase m0).card := Finset.card_le_card hsub
          have h5 : (M.erase m0).card = M.card - 1 := Finset.card_erase_of_mem hS'_in_M
          omega
        have hS'_not_M' : S' ∉ M' := by
          intro hmem
          rw [Finset.mem_union] at hmem
          rcases hmem with h1 | h2
          · have := (Finset.mem_filter.mp h1).2
            omega
          · rw [Finset.mem_image] at h2
            obtain ⟨m, hm, hma⟩ := h2
            have hm' := Finset.mem_filter.mp hm
            have hm_eq : m = ∑ x ∈ A, x := by omega
            rw [hm_eq] at hm'
            exact hsum_not_M hm'.1
        obtain ⟨l, hl_nodup, hl_finset, hl_avoid⟩ :=
          ih hn_ge1 A' M' hA'_card hA'_pos hM'_card hM'_pos hS'_not_M'
        have hl_len : l.length = n := by
          rw [← List.toFinset_card_of_nodup hl_nodup, hl_finset, hA'_card]
        have ha_not_l : a ∉ l := by
          intro hmem
          have : a ∈ A' := hl_finset ▸ List.mem_toFinset.mpr hmem
          exact (Finset.mem_erase.mp this).1 rfl
        have hl_sum : l.sum = S' := by
          rw [list_sum_eq_finset_sum l hl_nodup, hl_finset]
        -- Show (l.take 1).sum < m0 since n ≥ 2
        have hl1_lt : (l.take 1).sum < m0 := by
          have h0_lt : 0 < l.length := by omega
          have h1_lt : 1 < l.length := by omega
          have hsum2 : (l.take 2).sum = l[0] + l[1] := by
            rw [list_sum_take_succ l h1_lt, list_sum_take_succ l h0_lt]
            simp
          have htake1 : (l.take 1).sum = l[0] := by
            rw [list_sum_take_succ l h0_lt]
            simp
          have hle_sum : (l.take 2).sum ≤ l.sum := by
            have := list_sum_take_mono l (i := 2) (j := l.length) (by omega)
            simpa using this
          have hpos1 : 0 < l[1] := by
            apply hA'_pos
            rw [← hl_finset, List.mem_toFinset]
            exact List.getElem_mem h1_lt
          omega
        -- Let k be the maximum j ∈ range (n + 1) with (l.take j).sum < m0
        let J : Finset ℕ := (Finset.range (n + 1)).filter (fun j => (l.take j).sum < m0)
        have h1_in_J : 1 ∈ J := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hl1_lt⟩
        let k : ℕ := J.max' ⟨1, h1_in_J⟩
        have hk_in_J : k ∈ J := Finset.max'_mem J ⟨1, h1_in_J⟩
        have hk_ge1 : 1 ≤ k := Finset.le_max' J 1 h1_in_J
        have hk_le_n : k ≤ n := by
          have := (Finset.mem_filter.mp hk_in_J).1
          rw [Finset.mem_range] at this
          omega
        have hsk_lt : (l.take k).sum < m0 := (Finset.mem_filter.mp hk_in_J).2
        have hk_lt_n : k < n := by
          by_contra hge
          have hkeq : k = n := by omega
          rw [hkeq, ← hl_len, List.take_length, hl_sum] at hsk_lt
          omega
        have hsk1_ge : m0 ≤ (l.take (k + 1)).sum := by
          by_contra hlt
          push_neg at hlt
          have hmem : k + 1 ∈ J := by
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hlt⟩
          have hle := Finset.le_max' J (k + 1) hmem
          omega
        -- Insert `a` at index k
        let l' : List ℕ := l.take k ++ [a] ++ l.drop k
        refine ⟨l', insert_at_nodup l k a hl_nodup ha_not_l, ?_, ?_⟩
        · rw [insert_at_toFinset, hl_finset]
          exact Finset.insert_erase haA
        · intro i hi1 hi2
          have hl'_len : l'.length = n + 1 := by
            simp only [l', List.length_append, List.length_take, List.length_drop,
              List.length_singleton, hl_len]
            omega
          by_cases hik : i ≤ k
          · -- Before `a`: partial sum is (l.take i).sum < m0
            rw [insert_at_take_le l k a i (by omega) hik]
            intro hmem
            have hlt : (l.take i).sum < m0 :=
              lt_of_le_of_lt (list_sum_take_mono l hik) hsk_lt
            have hmem' : (l.take i).sum ∈ M' :=
              Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hlt⟩)
            exact hl_avoid i hi1 (by omega) hmem'
          · -- After `a`: partial sum is (l.take (i - 1)).sum + a
            have hik' : k < i := by omega
            rw [insert_at_take_gt_sum l k a i (by omega) hik']
            intro hmem
            have hbk_lt_a : l[k]'(by omega) < a := by
              apply hA'_lt_a
              rw [← hl_finset, List.mem_toFinset]
              exact List.getElem_mem (by omega)
            have hgt_m0 : m0 < (l.take (i - 1)).sum + a := by
              have hmono : (l.take k).sum ≤ (l.take (i - 1)).sum :=
                list_sum_take_mono l (by omega)
              have hstep : (l.take (k + 1)).sum = (l.take k).sum + l[k]'(by omega) :=
                list_sum_take_succ l (by omega)
              omega
            have hpos_s : 0 < (l.take (i - 1)).sum := by
              have hmono : (l.take 1).sum ≤ (l.take (i - 1)).sum :=
                list_sum_take_mono l (by omega)
              have htake1 : (l.take 1).sum = l[0]'(by omega) := by
                rw [list_sum_take_succ l (by omega)]; simp
              have hpos0 : 0 < l[0]'(by omega) := by
                apply hA'_pos
                rw [← hl_finset, List.mem_toFinset]
                exact List.getElem_mem (by omega)
              omega
            have hgt_a : a < (l.take (i - 1)).sum + a := by omega
            have hmem_high : (l.take (i - 1)).sum ∈ M_high := by
              rw [Finset.mem_image]
              refine ⟨(l.take (i - 1)).sum + a, ?_, by omega⟩
              rw [Finset.mem_filter]
              exact ⟨hmem, hgt_m0, hgt_a⟩
            have hmem' : (l.take (i - 1)).sum ∈ M' := Finset.mem_union_right _ hmem_high
            exact hl_avoid (i - 1) (by omega) (by omega) hmem'
    · -- Subcase B: S' ∉ M
      let m0 : ℕ := M.max' hM_ne
      have hm0_in_M : m0 ∈ M := Finset.max'_mem M hM_ne
      have hm0_pos : 0 < m0 := hM_pos m0 hm0_in_M
      let M' : Finset ℕ := M.erase m0
      have hM'_card : M'.card ≤ n - 1 := by
        rw [Finset.card_erase_of_mem hm0_in_M]
        omega
      have hM'_pos : ∀ x ∈ M', 0 < x := fun x hx => hM_pos x (Finset.mem_of_mem_erase hx)
      have hS'_not_M' : S' ∉ M' := fun hmem => hS'_in_M (Finset.mem_of_mem_erase hmem)
      obtain ⟨l, hl_nodup, hl_finset, hl_avoid⟩ :=
        ih hn_ge1 A' M' hA'_card hA'_pos hM'_card hM'_pos hS'_not_M'
      have hl_len : l.length = n := by
        rw [← List.toFinset_card_of_nodup hl_nodup, hl_finset, hA'_card]
      have ha_not_l : a ∉ l := by
        intro hmem
        have : a ∈ A' := hl_finset ▸ List.mem_toFinset.mpr hmem
        exact (Finset.mem_erase.mp this).1 rfl
      have hl_sum : l.sum = S' := by
        rw [list_sum_eq_finset_sum l hl_nodup, hl_finset]
      -- Let k be the maximum j ∈ range (n + 1) with (l.take j).sum < m0
      let J : Finset ℕ := (Finset.range (n + 1)).filter (fun j => (l.take j).sum < m0)
      have h0_in_J : 0 ∈ J := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by simpa using hm0_pos⟩
      let k : ℕ := J.max' ⟨0, h0_in_J⟩
      have hk_in_J : k ∈ J := Finset.max'_mem J ⟨0, h0_in_J⟩
      have hk_le_n : k ≤ n := by
        have := (Finset.mem_filter.mp hk_in_J).1
        rw [Finset.mem_range] at this
        omega
      have hsk_lt : (l.take k).sum < m0 := (Finset.mem_filter.mp hk_in_J).2
      let l' : List ℕ := l.take k ++ [a] ++ l.drop k
      refine ⟨l', insert_at_nodup l k a hl_nodup ha_not_l, ?_, ?_⟩
      · rw [insert_at_toFinset, hl_finset]
        exact Finset.insert_erase haA
      · intro i hi1 hi2
        have hl'_len : l'.length = n + 1 := by
          simp only [l', List.length_append, List.length_take, List.length_drop,
            List.length_singleton, hl_len]
          omega
        by_cases hik : i ≤ k
        · rw [insert_at_take_le l k a i (by omega) hik]
          intro hmem
          have hlt : (l.take i).sum < m0 :=
            lt_of_le_of_lt (list_sum_take_mono l hik) hsk_lt
          have hmem' : (l.take i).sum ∈ M' := Finset.mem_erase.mpr ⟨ne_of_lt hlt, hmem⟩
          exact hl_avoid i hi1 (by omega) hmem'
        · have hik' : k < i := by omega
          rw [insert_at_take_gt_sum l k a i (by omega) hik']
          by_cases hkn : k = n
          · have hi_eq : i - 1 = n := by omega
            rw [hi_eq, ← hl_len, List.take_length, hl_sum, ← hsum_eq]
            exact hsum_not_M
          · have hk_lt_n : k < n := by omega
            have hsk1_ge : m0 ≤ (l.take (k + 1)).sum := by
              by_contra hlt
              push_neg at hlt
              have hmem : k + 1 ∈ J := by
                rw [Finset.mem_filter, Finset.mem_range]
                exact ⟨by omega, hlt⟩
              have hle := Finset.le_max' J (k + 1) hmem
              omega
            have hbk_lt_a : l[k]'(by omega) < a := by
              apply hA'_lt_a
              rw [← hl_finset, List.mem_toFinset]
              exact List.getElem_mem (by omega)
            have hgt_m0 : m0 < (l.take (i - 1)).sum + a := by
              have hmono : (l.take k).sum ≤ (l.take (i - 1)).sum :=
                list_sum_take_mono l (by omega)
              have hstep : (l.take (k + 1)).sum = (l.take k).sum + l[k]'(by omega) :=
                list_sum_take_succ l (by omega)
              omega
            intro hmem
            have hle_m0 : (l.take (i - 1)).sum + a ≤ m0 := Finset.le_max' M _ hmem
            omega

private lemma sum_Iic_eq_take_sum (n : ℕ) (l : List ℕ) (hlen : l.length = n) (k : Fin n) :
    (∑ i ≤ k, l[i.val]'(by omega)) = (l.take (k.val + 1)).sum := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    induction k using Fin.induction with
    | zero =>
      have hIic : Finset.Iic (0 : Fin (m + 1)) = {0} := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.val_zero, Fin.ext_iff]
        omega
      rw [hIic, Finset.sum_singleton]
      rw [list_sum_take_succ l (by omega)]
      simp
    | succ j ih =>
      have hIic : Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.val_succ, Fin.coe_castSucc,
          Fin.ext_iff]
        omega
      have hnotmem : j.succ ∉ Finset.Iic j.castSucc := by
        simp only [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.coe_castSucc]
        omega
      rw [hIic, Finset.sum_insert hnotmem, ih]
      have hstep : (l.take (j.succ.val + 1)).sum =
          (l.take j.succ.val).sum + l[j.succ.val]'(by omega) :=
        list_sum_take_succ l (by omega)
      rw [hstep, add_comm]
      rfl

end Imo2009P6Aux

/--
Let $a_1,a_2,\ldots,a_n$ be distinct positive integers and let $M$ be a set of $n-1$ positive integers not containing $s=a_1+a_2+\ldots+a_n$. A grasshopper is to jump along the real axis, starting at the point $0$ and making $n$ jumps to the right with lengths $a_1,a_2,\ldots,a_n$ in some order. Prove that the order can be chosen in such a way that the grasshopper never lands on any point in $M$.
-/
theorem imo_2009_p6 (n : ℕ) (hn : n ≥ 1) (a : Fin n → ℕ) (ha : Function.Injective a) (M : Finset ℕ)
    (ha' : ∀ i, a i > 0) (hM : M.card = n - 1) (hM' : ∀ m ∈ M, m > 0) (haM : ∑ n, (a n) ∉ M) :
    ∃ (σ : Equiv.Perm (Fin n)), ∀ k, (∑ i ≤ k, (a ∘ σ) i) ∉ M := by
  let A : Finset ℕ := Finset.univ.image a
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hA_pos : ∀ x ∈ A, 0 < x := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact ha' i
  have hsum_A : ∑ x ∈ A, x = ∑ i : Fin n, a i := by
    rw [Finset.sum_image (fun x _ y _ h => ha h)]
  have hsum_not_M : (∑ x ∈ A, x) ∉ M := hsum_A ▸ haM
  obtain ⟨l, hl_nodup, hl_finset, hl_avoid⟩ :=
    Imo2009P6Aux.grasshopper_list n hn A M hA_card hA_pos (le_of_eq hM) hM' hsum_not_M
  have hl_len : l.length = n := by
    rw [← List.toFinset_card_of_nodup hl_nodup, hl_finset, hA_card]
  have hmem : ∀ j : Fin n, ∃ i : Fin n, a i = l[j.val]'(by omega) := by
    intro j
    have h1 : l[j.val]'(by omega) ∈ A := by
      rw [← hl_finset, List.mem_toFinset]
      exact List.getElem_mem (by omega)
    rw [Finset.mem_image] at h1
    obtain ⟨i, _, hi⟩ := h1
    exact ⟨i, hi⟩
  let g : Fin n → Fin n := fun j => Classical.choose (hmem j)
  have hg_spec : ∀ j : Fin n, a (g j) = l[j.val]'(by omega) :=
    fun j => Classical.choose_spec (hmem j)
  have hg_inj : Function.Injective g := by
    intro j1 j2 h12
    have heq : l[j1.val]'(by omega) = l[j2.val]'(by omega) := by
      rw [← hg_spec j1, ← hg_spec j2, h12]
    have hfin : (⟨j1.val, by omega⟩ : Fin l.length) = ⟨j2.val, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hl_nodup) heq
    exact Fin.ext (congrArg (Fin.val (n := l.length)) hfin)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ, fun k => ?_⟩
  have hsum_eq : (∑ i ≤ k, (a ∘ σ) i) = (l.take (k.val + 1)).sum := by
    calc (∑ i ≤ k, (a ∘ σ) i)
        = ∑ i ≤ k, l[i.val]'(by omega) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact hg_spec i
      _ = (l.take (k.val + 1)).sum := Imo2009P6Aux.sum_Iic_eq_take_sum n l hl_len k
  rw [hsum_eq]
  exact hl_avoid (k.val + 1) (by omega) (by omega)
