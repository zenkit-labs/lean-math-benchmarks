import Mathlib

open Finset

abbrev brualdi_ch2_11_solution : ℕ := 816

private lemma card_triple_no_adj (n : ℕ) :
    ((Icc (1 : ℕ) (n + 2)).powersetCard 3 |>.filter
      (fun S => ∀ a ∈ S, a - 1 ∉ S ∧ a + 1 ∉ S)).card = Nat.choose n 3 := by
  let A := (Icc (1 : ℕ) (n + 2)).powersetCard 3 |>.filter
    (fun S => ∀ a ∈ S, a - 1 ∉ S ∧ a + 1 ∉ S)
  let B := (Icc (1 : ℕ) n).powersetCard 3
  -- Bijection via sorted 3-element lists (stars and bars: [x, y, z] <-> [x, y - 1, z - 2])
  let f : Finset ℕ → Finset ℕ := fun S =>
    match S.sort (· ≤ ·) with
    | [x, y, z] => {x, y - 1, z - 2}
    | _ => ∅
  let g : Finset ℕ → Finset ℕ := fun T =>
    match T.sort (· ≤ ·) with
    | [x, y, z] => {x, y + 1, z + 2}
    | _ => ∅
  have hsort3 : ∀ (S : Finset ℕ), S.card = 3 →
      ∃ x y z : ℕ, S.sort (· ≤ ·) = [x, y, z] ∧ x < y ∧ y < z ∧ S = {x, y, z} := by
    intro S hS
    have hlen : (S.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hS]
    have hpw := Finset.sort_sorted (· ≤ ·) S
    have hnd := Finset.sort_nodup (· ≤ ·) S
    match h : S.sort (· ≤ ·) with
    | [x, y, z] =>
      rw [h] at hpw hnd
      simp only [List.Sorted, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at hpw hnd
      have hxy : x < y := lt_of_le_of_ne hpw.1.1 hnd.1.1
      have hyz : y < z := lt_of_le_of_ne hpw.2.1 hnd.2.1
      have hS_eq : S = {x, y, z} := by
        ext a
        rw [← Finset.mem_sort (· ≤ ·), h]
        simp
      exact ⟨x, y, z, rfl, hxy, hyz, hS_eq⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [h] at hlen
  have hsort_of_lt : ∀ x y z : ℕ, x < y → y < z →
      ({x, y, z} : Finset ℕ).sort (· ≤ ·) = [x, y, z] := by
    intro x y z hxy hyz
    have hperm : List.Perm (({x, y, z} : Finset ℕ).sort (· ≤ ·)) [x, y, z] := by
      have h1 : (({x, y, z} : Finset ℕ).sort (· ≤ ·)).Nodup := Finset.sort_nodup (· ≤ ·) _
      have h2 : ([x, y, z] : List ℕ).Nodup := by
        simp [ne_of_lt hxy, ne_of_lt hyz, ne_of_lt (lt_trans hxy hyz)]
      rw [List.perm_ext_iff_of_nodup h1 h2]
      intro a
      rw [Finset.mem_sort]
      simp
    have hsorted1 : (({x, y, z} : Finset ℕ).sort (· ≤ ·)).Sorted (· ≤ ·) :=
      Finset.sort_sorted (· ≤ ·) _
    have hsorted2 : ([x, y, z] : List ℕ).Sorted (· ≤ ·) := by
      simp [le_of_lt hxy, le_of_lt hyz, le_of_lt (lt_trans hxy hyz)]
    exact List.eq_of_perm_of_sorted hperm hsorted1 hsorted2
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun S _ => f S) ?_ ?_ ?_
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_powersetCard] at hS
      obtain ⟨⟨hsub, hcard⟩, hnadj⟩ := hS
      obtain ⟨x, y, z, hsort, hxy, hyz, hSeq⟩ := hsort3 S hcard
      have hx : x ∈ S := by rw [hSeq]; simp
      have hy : y ∈ S := by rw [hSeq]; simp
      have hz : z ∈ S := by rw [hSeq]; simp
      have hxb := Finset.mem_Icc.mp (hsub hx)
      have hzb := Finset.mem_Icc.mp (hsub hz)
      have hxy2 : x + 1 < y := by
        have hne : x + 1 ≠ y := fun heq => (hnadj x hx).2 (heq ▸ hy)
        omega
      have hyz2 : y + 1 < z := by
        have hne : y + 1 ≠ z := fun heq => (hnadj y hy).2 (heq ▸ hz)
        omega
      have hfS : f S = {x, y - 1, z - 2} := by simp [f, hsort]
      dsimp only
      rw [hfS]
      simp only [B, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [Finset.mem_Icc]
        rcases ha with rfl | rfl | rfl <;> omega
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp; omega
    · intro S₁ hS₁ S₂ hS₂ hfeq
      have h1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1)
      have h2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1)
      have hn1 := (Finset.mem_filter.mp hS₁).2
      have hn2 := (Finset.mem_filter.mp hS₂).2
      obtain ⟨x₁, y₁, z₁, hs₁, hxy₁, hyz₁, hSeq₁⟩ := hsort3 S₁ h1.2
      obtain ⟨x₂, y₂, z₂, hs₂, hxy₂, hyz₂, hSeq₂⟩ := hsort3 S₂ h2.2
      have hxy₁' : x₁ + 1 < y₁ := by
        have hne : x₁ + 1 ≠ y₁ := fun heq => (hn1 x₁ (by rw [hSeq₁]; simp)).2 (heq ▸ (by rw [hSeq₁]; simp))
        omega
      have hyz₁' : y₁ + 1 < z₁ := by
        have hne : y₁ + 1 ≠ z₁ := fun heq => (hn1 y₁ (by rw [hSeq₁]; simp)).2 (heq ▸ (by rw [hSeq₁]; simp))
        omega
      have hxy₂' : x₂ + 1 < y₂ := by
        have hne : x₂ + 1 ≠ y₂ := fun heq => (hn2 x₂ (by rw [hSeq₂]; simp)).2 (heq ▸ (by rw [hSeq₂]; simp))
        omega
      have hyz₂' : y₂ + 1 < z₂ := by
        have hne : y₂ + 1 ≠ z₂ := fun heq => (hn2 y₂ (by rw [hSeq₂]; simp)).2 (heq ▸ (by rw [hSeq₂]; simp))
        omega
      have hfeq' : ({x₁, y₁ - 1, z₁ - 2} : Finset ℕ) = {x₂, y₂ - 1, z₂ - 2} := by
        simpa [f, hs₁, hs₂] using hfeq
      have hlist := congrArg (Finset.sort (· ≤ ·)) hfeq'
      rw [hsort_of_lt x₁ (y₁ - 1) (z₁ - 2) (by omega) (by omega),
          hsort_of_lt x₂ (y₂ - 1) (z₂ - 2) (by omega) (by omega)] at hlist
      simp only [List.cons.injEq, and_true] at hlist
      rw [hSeq₁, hSeq₂]
      have hx : x₁ = x₂ := hlist.1
      have hy : y₁ = y₂ := by omega
      have hz : z₁ = z₂ := by omega
      rw [hx, hy, hz]
    · intro T hT
      simp only [B, Finset.mem_powersetCard] at hT
      obtain ⟨hsub, hcard⟩ := hT
      obtain ⟨x, y, z, hsort, hxy, hyz, hTeq⟩ := hsort3 T hcard
      have hxb := Finset.mem_Icc.mp (hsub (show x ∈ T by rw [hTeq]; simp))
      have hzb := Finset.mem_Icc.mp (hsub (show z ∈ T by rw [hTeq]; simp))
      refine ⟨g T, ?_, ?_⟩
      · have hgT : g T = {x, y + 1, z + 2} := by simp [g, hsort]
        rw [hgT]
        simp only [A, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rw [Finset.mem_Icc]
          rcases ha with rfl | rfl | rfl <;> omega
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp; omega
          · simp; omega
        · intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          rcases ha with rfl | rfl | rfl <;> constructor <;> push_neg <;> refine ⟨?_, ?_, ?_⟩ <;> omega
      · have hgT : g T = {x, y + 1, z + 2} := by simp [g, hsort]
        dsimp only
        rw [hgT]
        have hgsort : ({x, y + 1, z + 2} : Finset ℕ).sort (· ≤ ·) = [x, y + 1, z + 2] :=
          hsort_of_lt x (y + 1) (z + 2) (by omega) (by omega)
        simp only [f, hgsort, Nat.add_sub_cancel, hTeq]
  rw [hcard_eq, Finset.card_powersetCard, Nat.card_Icc]
  simp

/--
How many sets of three integers between 1 and 20 are possible if no two consecutive integers are to be in a set?
-/
theorem brualdi_ch2_11 :
    ((Icc (1 : ℕ) 20).powersetCard 3 |>.filter (fun S => ∀ a ∈ S, a - 1 ∉ S ∧ a + 1 ∉ S)).card =
    brualdi_ch2_11_solution := by
  simpa [brualdi_ch2_11_solution] using card_triple_no_adj 18
