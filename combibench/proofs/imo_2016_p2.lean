import Mathlib

open Finset

inductive Letters
  | I | M | O
deriving BEq, DecidableEq

def diagonal_I_set (n k : ℕ) : Finset (Fin n × Fin n) :=
  (@Finset.univ (Fin n × Fin n) _ |>.filter (fun (i, j) => i.1 + j.1 = k))

def diagonal_I (n k : ℕ) (A : Matrix (Fin n) (Fin n) Letters) : Prop :=
  3 ∣ #(diagonal_I_set n k) →
  #(diagonal_I_set n k) = 3 * #{x ∈ diagonal_I_set n k | A x.1 x.2 = Letters.I} ∧
  #(diagonal_I_set n k) = 3 * #{x ∈ diagonal_I_set n k | A x.1 x.2 = Letters.M} ∧
  #(diagonal_I_set n k) = 3 * #{x ∈ diagonal_I_set n k | A x.1 x.2 = Letters.O}

def diagonal_II_set (n : ℕ) (k : ℤ) : Finset (Fin n × Fin n) :=
  (@Finset.univ (Fin n × Fin n) _ |>.filter (fun (i, j) => (i.1 : ℤ) - (j.1 : ℤ) = k))

def diagonal_II (n : ℕ) (k : ℤ) (A : Matrix (Fin n) (Fin n) Letters) : Prop :=
  3 ∣ #(diagonal_II_set n k) →
  #(diagonal_II_set n k) = 3 * #{x ∈ diagonal_II_set n k | A x.1 x.2 = Letters.I} ∧
  #(diagonal_II_set n k) = 3 * #{x ∈ diagonal_II_set n k | A x.1 x.2 = Letters.M} ∧
  #(diagonal_II_set n k) = 3 * #{x ∈ diagonal_II_set n k | A x.1 x.2 = Letters.O}

def exists_valid_table (n : ℕ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) Letters),
  (∀ i : Fin n,
    n = 3 * #{j | A i j = Letters.I} ∧ n = 3 * #{j | A i j = Letters.M} ∧
    n = 3 * #{j | A i j = Letters.O}) ∧
  (∀ j : Fin n,
    n = 3 * #{i | A i j = Letters.I} ∧ n = 3 * #{i | A i j = Letters.M} ∧
    n = 3 * #{i | A i j = Letters.O}) ∧
  (∀ k ∈ Finset.range (2 * n - 1), diagonal_I n k A) ∧
  ∀ k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1), diagonal_II n k A

abbrev imo_2016_p2_solution : Set ℕ := {n | 9 ∣ n}

private lemma card_diag_I (n k : ℕ) (_hk : k < 2 * n - 1) :
    #(diagonal_I_set n k) = if k < n then k + 1 else 2 * n - 1 - k := by
  have hbij : #(diagonal_I_set n k) =
      #(Finset.Icc (if k < n then 0 else k + 1 - n) (if k < n then k else n - 1)) := by
    apply Finset.card_bij (fun p _ => p.1.1)
    · intro p hp
      simp only [diagonal_I_set, mem_filter, mem_univ, true_and] at hp
      simp only [mem_Icc]
      split_ifs <;> omega
    · intro p1 hp1 p2 hp2 h
      simp only [diagonal_I_set, mem_filter, mem_univ, true_and] at hp1 hp2
      ext
      · exact h
      · omega
    · intro t ht
      simp only [mem_Icc] at ht
      have ht1 : t < n := by split_ifs at ht <;> omega
      have ht2 : k - t < n := by split_ifs at ht <;> omega
      refine ⟨(⟨t, ht1⟩, ⟨k - t, ht2⟩), ?_, rfl⟩
      simp only [diagonal_I_set, mem_filter, mem_univ, true_and]
      split_ifs at ht <;> omega
  rw [hbij, Nat.card_Icc]
  split_ifs <;> omega

private lemma card_diag_II (n : ℕ) (k : ℤ) (hk1 : -(n : ℤ) + 1 ≤ k) (hk2 : k ≤ n - 1) :
    #(diagonal_II_set n k) = n - k.natAbs := by
  have hbij : #(diagonal_II_set n k) =
      #(Finset.Ico (if 0 ≤ k then k.toNat else 0) (if 0 ≤ k then n else n - (-k).toNat)) := by
    apply Finset.card_bij (fun p _ => p.1.1)
    · intro p hp
      simp only [diagonal_II_set, mem_filter, mem_univ, true_and] at hp
      simp only [mem_Ico]
      split_ifs <;> omega
    · intro p1 hp1 p2 hp2 h
      simp only [diagonal_II_set, mem_filter, mem_univ, true_and] at hp1 hp2
      ext
      · exact h
      · omega
    · intro t ht
      simp only [mem_Ico] at ht
      have ht1 : t < n := by split_ifs at ht <;> omega
      have ht2 : ((t : ℤ) - k).toNat < n := by split_ifs at ht <;> omega
      refine ⟨(⟨t, ht1⟩, ⟨((t : ℤ) - k).toNat, ht2⟩), ?_, rfl⟩
      simp only [diagonal_II_set, mem_filter, mem_univ, true_and]
      split_ifs at ht <;> omega
  rw [hbij, Nat.card_Ico]
  split_ifs <;> omega

private lemma valid_needs_nine (n : ℕ) : exists_valid_table n → 9 ∣ n := by
  rintro ⟨A, hrow, hcol, hd1, hd2⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero 9
  have h3n : 3 ∣ n := by
    have h0 := (hrow ⟨0, hn⟩).1
    exact ⟨#{j | A ⟨0, hn⟩ j = Letters.I}, h0⟩
  obtain ⟨m, rfl⟩ := h3n
  let U : Finset (Fin (3 * m) × Fin (3 * m)) := Finset.univ
  let wR : Fin (3 * m) × Fin (3 * m) → ℕ := fun x => if x.1.1 % 3 = 1 then 1 else 0
  let wC : Fin (3 * m) × Fin (3 * m) → ℕ := fun x => if x.2.1 % 3 = 1 then 1 else 0
  let wD1 : Fin (3 * m) × Fin (3 * m) → ℕ := fun x => if (x.1.1 + x.2.1) % 3 = 2 then 1 else 0
  let wD2 : Fin (3 * m) × Fin (3 * m) → ℕ := fun x => if ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0 then 1 else 0
  let wB : Fin (3 * m) × Fin (3 * m) → ℕ := fun x => if x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1 then 1 else 0
  have hpt : ∀ x : Fin (3 * m) × Fin (3 * m),
      wR x + wC x + wD1 x + wD2 x = 1 + 3 * wB x := by
    intro ⟨i, j⟩
    simp only [wR, wC, wD1, wD2, wB]
    have h1 : (i.1 + j.1) % 3 = (i.1 % 3 + j.1 % 3) % 3 := Nat.add_mod _ _ _
    have h2 : ((i.1 : ℤ) - (j.1 : ℤ)) % 3 = ((i.1 % 3 : ℕ) - (j.1 % 3 : ℕ) : ℤ) % 3 := by
      have hi : (i.1 : ℤ) % 3 = (i.1 % 3 : ℕ) := by omega
      have hj : (j.1 : ℤ) % 3 = (j.1 % 3 : ℕ) := by omega
      rw [Int.sub_emod, hi, hj]
    rw [h1, h2]
    have ha : i.1 % 3 < 3 := Nat.mod_lt _ (by omega)
    have hb : j.1 % 3 < 3 := Nat.mod_lt _ (by omega)
    generalize i.1 % 3 = a at ha ⊢
    generalize j.1 % 3 = b at hb ⊢
    interval_cases a <;> interval_cases b <;> decide
  let UI : Finset (Fin (3 * m) × Fin (3 * m)) := U.filter (fun x => A x.1 x.2 = Letters.I)
  have hsum_all :
      (∑ x ∈ U, wR x) + (∑ x ∈ U, wC x) + (∑ x ∈ U, wD1 x) + (∑ x ∈ U, wD2 x) =
      (∑ _x ∈ U, 1) + 3 * (∑ x ∈ U, wB x) := by
    calc (∑ x ∈ U, wR x) + (∑ x ∈ U, wC x) + (∑ x ∈ U, wD1 x) + (∑ x ∈ U, wD2 x)
        = ∑ x ∈ U, (wR x + wC x + wD1 x + wD2 x) := by
          simp only [← Finset.sum_add_distrib]
      _ = ∑ x ∈ U, (1 + 3 * wB x) := Finset.sum_congr rfl (fun x _ => hpt x)
      _ = (∑ _x ∈ U, 1) + 3 * (∑ x ∈ U, wB x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_I :
      (∑ x ∈ UI, wR x) + (∑ x ∈ UI, wC x) + (∑ x ∈ UI, wD1 x) + (∑ x ∈ UI, wD2 x) =
      (∑ _x ∈ UI, 1) + 3 * (∑ x ∈ UI, wB x) := by
    calc (∑ x ∈ UI, wR x) + (∑ x ∈ UI, wC x) + (∑ x ∈ UI, wD1 x) + (∑ x ∈ UI, wD2 x)
        = ∑ x ∈ UI, (wR x + wC x + wD1 x + wD2 x) := by
          simp only [← Finset.sum_add_distrib]
      _ = ∑ x ∈ UI, (1 + 3 * wB x) := Finset.sum_congr rfl (fun x _ => hpt x)
      _ = (∑ _x ∈ UI, 1) + 3 * (∑ x ∈ UI, wB x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hR_eq : ∑ x ∈ U, wR x = 3 * ∑ x ∈ UI, wR x := by
    have h1 : ∑ x ∈ U, wR x = ∑ i : Fin (3 * m), if i.1 % 3 = 1 then 3 * m else 0 := by
      simp only [U, wR]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> simp
    have h2 : ∑ x ∈ UI, wR x = ∑ i : Fin (3 * m), if i.1 % 3 = 1 then #{j | A i j = Letters.I} else 0 := by
      simp only [UI, U, wR, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs with hi
      · simp only [hi, ↓reduceIte, Finset.card_filter]
      · simp
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs
    · exact (hrow i).1
    · omega
  have hC_eq : ∑ x ∈ U, wC x = 3 * ∑ x ∈ UI, wC x := by
    have h1 : ∑ x ∈ U, wC x = ∑ j : Fin (3 * m), if j.1 % 3 = 1 then 3 * m else 0 := by
      simp only [U, wC]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
    have h2 : ∑ x ∈ UI, wC x = ∑ j : Fin (3 * m), if j.1 % 3 = 1 then #{i | A i j = Letters.I} else 0 := by
      simp only [UI, U, wC, Finset.sum_filter]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs with hj
      · simp only [hj, ↓reduceIte, Finset.card_filter]
      · simp
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs
    · exact (hcol j).1
    · omega
  have hall_eq : (∑ _x ∈ U, (1 : ℕ)) = 3 * (∑ _x ∈ UI, (1 : ℕ)) := by
    have h1 : (∑ _x ∈ U, (1 : ℕ)) = ∑ _i : Fin (3 * m), (3 * m) := by
      simp [U]
    have h2 : (∑ _x ∈ UI, (1 : ℕ)) = ∑ i : Fin (3 * m), #{j | A i j = Letters.I} := by
      simp only [UI, U, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Finset.card_filter]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => (hrow i).1)
  have hD1_eq : ∑ x ∈ U, wD1 x = 3 * ∑ x ∈ UI, wD1 x := by
    let K1 := (Finset.range (2 * (3 * m) - 1)).filter (fun k => k % 3 = 2)
    have h1 : ∑ x ∈ U, wD1 x = ∑ k ∈ K1, #(diagonal_I_set (3 * m) k) := by
      have hpart : U.filter (fun x => (x.1.1 + x.2.1) % 3 = 2) =
          K1.biUnion (fun k => diagonal_I_set (3 * m) k) := by
        ext ⟨i, j⟩
        simp only [U, K1, diagonal_I_set, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
        constructor
        · intro h
          exact ⟨i.1 + j.1, ⟨by omega, h⟩, rfl⟩
        · rintro ⟨k, ⟨_, hk⟩, rfl⟩
          exact hk
      have hdisj : Set.PairwiseDisjoint (K1 : Set ℕ) (fun k => diagonal_I_set (3 * m) k) := by
        intro k1 _ k2 _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [diagonal_I_set, mem_filter, mem_univ, true_and] at hx1 hx2
          exact hne (hx1.symm.trans hx2)
      rw [show (∑ x ∈ U, wD1 x) = #(U.filter (fun x => (x.1.1 + x.2.1) % 3 = 2)) by
            simp only [wD1, Finset.card_filter]]
      rw [hpart, Finset.card_biUnion hdisj]
    have h2 : ∑ x ∈ UI, wD1 x = ∑ k ∈ K1, #{x ∈ diagonal_I_set (3 * m) k | A x.1 x.2 = Letters.I} := by
      have hpart : UI.filter (fun x => (x.1.1 + x.2.1) % 3 = 2) =
          K1.biUnion (fun k => (diagonal_I_set (3 * m) k).filter (fun x => A x.1 x.2 = Letters.I)) := by
        ext ⟨i, j⟩
        simp only [UI, U, K1, diagonal_I_set, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
        constructor
        · rintro ⟨hA, hmod⟩
          exact ⟨i.1 + j.1, ⟨by omega, hmod⟩, rfl, hA⟩
        · rintro ⟨k, ⟨_, hk⟩, rfl, hA⟩
          exact ⟨hA, hk⟩
      have hdisj : Set.PairwiseDisjoint (K1 : Set ℕ)
          (fun k => (diagonal_I_set (3 * m) k).filter (fun x => A x.1 x.2 = Letters.I)) := by
        intro k1 _ k2 _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [diagonal_I_set, mem_filter, mem_univ, true_and] at hx1 hx2
          exact hne (hx1.1.symm.trans hx2.1)
      rw [show (∑ x ∈ UI, wD1 x) = #(UI.filter (fun x => (x.1.1 + x.2.1) % 3 = 2)) by
            simp only [wD1, Finset.card_filter]]
      rw [hpart, Finset.card_biUnion hdisj]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [K1, mem_filter, mem_range] at hk
    have hdvd : 3 ∣ #(diagonal_I_set (3 * m) k) := by
      rw [card_diag_I (3 * m) k hk.1]
      split_ifs <;> omega
    exact (hd1 k (Finset.mem_range.mpr hk.1) hdvd).1
  have hD2_eq : ∑ x ∈ U, wD2 x = 3 * ∑ x ∈ UI, wD2 x := by
    let K2 := (Finset.Icc (-(3 * m : ℤ) + 1) ((3 * m : ℤ) - 1)).filter (fun k => k % 3 = 0)
    have h1 : ∑ x ∈ U, wD2 x = ∑ k ∈ K2, #(diagonal_II_set (3 * m) k) := by
      have hpart : U.filter (fun x => ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0) =
          K2.biUnion (fun k => diagonal_II_set (3 * m) k) := by
        ext ⟨i, j⟩
        simp only [U, K2, diagonal_II_set, mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
        constructor
        · intro h
          exact ⟨(i.1 : ℤ) - (j.1 : ℤ), ⟨⟨by omega, by omega⟩, h⟩, rfl⟩
        · rintro ⟨k, ⟨_, hk⟩, rfl⟩
          exact hk
      have hdisj : Set.PairwiseDisjoint (K2 : Set ℤ) (fun k => diagonal_II_set (3 * m) k) := by
        intro k1 _ k2 _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [diagonal_II_set, mem_filter, mem_univ, true_and] at hx1 hx2
          exact hne (hx1.symm.trans hx2)
      rw [show (∑ x ∈ U, wD2 x) = #(U.filter (fun x => ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0)) by
            simp only [wD2, Finset.card_filter]]
      rw [hpart, Finset.card_biUnion hdisj]
    have h2 : ∑ x ∈ UI, wD2 x = ∑ k ∈ K2, #{x ∈ diagonal_II_set (3 * m) k | A x.1 x.2 = Letters.I} := by
      have hpart : UI.filter (fun x => ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0) =
          K2.biUnion (fun k => (diagonal_II_set (3 * m) k).filter (fun x => A x.1 x.2 = Letters.I)) := by
        ext ⟨i, j⟩
        simp only [UI, U, K2, diagonal_II_set, mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
        constructor
        · rintro ⟨hA, hmod⟩
          exact ⟨(i.1 : ℤ) - (j.1 : ℤ), ⟨⟨by omega, by omega⟩, hmod⟩, rfl, hA⟩
        · rintro ⟨k, ⟨_, hk⟩, rfl, hA⟩
          exact ⟨hA, hk⟩
      have hdisj : Set.PairwiseDisjoint (K2 : Set ℤ)
          (fun k => (diagonal_II_set (3 * m) k).filter (fun x => A x.1 x.2 = Letters.I)) := by
        intro k1 _ k2 _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [diagonal_II_set, mem_filter, mem_univ, true_and] at hx1 hx2
          exact hne (hx1.1.symm.trans hx2.1)
      rw [show (∑ x ∈ UI, wD2 x) = #(UI.filter (fun x => ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0)) by
            simp only [wD2, Finset.card_filter]]
      rw [hpart, Finset.card_biUnion hdisj]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [K2, mem_filter, mem_Icc] at hk
    have hdvd : 3 ∣ #(diagonal_II_set (3 * m) k) := by
      rw [card_diag_II (3 * m) k (by omega) (by omega)]
      omega
    exact (hd2 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hdvd).1
  have hB_card : ∑ x ∈ U, wB x = m * m := by
    have hcard : ∑ x ∈ U, wB x = #(U.filter (fun x => x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1)) := by
      simp only [wB, Finset.card_filter]
    rw [hcard]
    have hbij : #(U.filter (fun x => x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1)) =
        #(Finset.univ : Finset (Fin m × Fin m)) := by
      apply Finset.card_bij (fun p _ => (⟨p.1.1 / 3, by omega⟩, ⟨p.2.1 / 3, by omega⟩))
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 h
        simp only [U, mem_filter, mem_univ, true_and] at hp1 hp2
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        ext <;> omega
      · intro q _
        refine ⟨(⟨3 * q.1.1 + 1, by omega⟩, ⟨3 * q.2.1 + 1, by omega⟩), ?_, ?_⟩
        · simp only [U, mem_filter, mem_univ, true_and]; omega
        · ext <;> simp <;> omega
    rw [hbij]
    simp
  have h3_dvd_mm : 3 ∣ m * m := by
    refine ⟨∑ x ∈ UI, wB x, ?_⟩
    rw [hR_eq, hC_eq, hD1_eq, hD2_eq, hall_eq, hB_card] at hsum_all
    linarith
  have h3_dvd_m : 3 ∣ m := by
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3_dvd_mm with h | h <;> exact h
  obtain ⟨t, rfl⟩ := h3_dvd_m
  exact ⟨t, by ring⟩

private def toLetter : ℕ → Letters
  | 0 => Letters.I
  | 1 => Letters.M
  | _ => Letters.O

private def nextLetter : Letters → Letters
  | Letters.I => Letters.M
  | Letters.M => Letters.O
  | Letters.O => Letters.I

private lemma toLetter_next (a : ℕ) :
    toLetter ((a + 1) % 3) = nextLetter (toLetter (a % 3)) := by
  have h : a % 3 < 3 := Nat.mod_lt a (by omega)
  have h1 : (a + 1) % 3 = (a % 3 + 1) % 3 := by omega
  rw [h1]
  interval_cases (a % 3) <;> rfl

private lemma balanced_of_cycle3 {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → Letters) (σ : α → α)
    (hmem : ∀ x ∈ S, σ x ∈ S)
    (hcube : ∀ x ∈ S, σ (σ (σ x)) = x)
    (hnext : ∀ x ∈ S, f (σ x) = nextLetter (f x)) :
    #S = 3 * #{x ∈ S | f x = Letters.I} ∧
    #S = 3 * #{x ∈ S | f x = Letters.M} ∧
    #S = 3 * #{x ∈ S | f x = Letters.O} := by
  have hinj : Set.InjOn σ S := by
    intro x hx y hy hxy
    have hx' := hmem x hx
    have hy' := hmem y hy
    have h2 : σ (σ (σ x)) = σ (σ (σ y)) := by rw [hxy]
    rwa [hcube x hx, hcube y hy] at h2
  have hIM : #{x ∈ S | f x = Letters.I} ≤ #{x ∈ S | f x = Letters.M} := by
    apply Finset.card_le_card_of_injOn σ
    · intro x hx
      simp only [mem_coe, mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, by rw [hnext x hx.1, hx.2]; rfl⟩
    · intro x hx y hy hxy
      exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have hMO : #{x ∈ S | f x = Letters.M} ≤ #{x ∈ S | f x = Letters.O} := by
    apply Finset.card_le_card_of_injOn σ
    · intro x hx
      simp only [mem_coe, mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, by rw [hnext x hx.1, hx.2]; rfl⟩
    · intro x hx y hy hxy
      exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have hOI : #{x ∈ S | f x = Letters.O} ≤ #{x ∈ S | f x = Letters.I} := by
    apply Finset.card_le_card_of_injOn σ
    · intro x hx
      simp only [mem_coe, mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, by rw [hnext x hx.1, hx.2]; rfl⟩
    · intro x hx y hy hxy
      exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have htot : #S = #{x ∈ S | f x = Letters.I} + #{x ∈ S | f x = Letters.M} +
      #{x ∈ S | f x = Letters.O} := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    cases f x <;> decide
  omega

private lemma step1_div3 (x : ℕ) : (3 * (x / 3) + (x + 1) % 3) / 3 = x / 3 := by
  have : (x + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

private lemma step1_mod3 (x : ℕ) : (3 * (x / 3) + (x + 1) % 3) % 3 = (x + 1) % 3 := by
  have : (x + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

private lemma step1_cube (x : ℕ) :
    let f := fun t => 3 * (t / 3) + (t + 1) % 3
    f (f (f x)) = x := by
  intro f
  set y := f x with hy
  set z := f y with hz
  have hy3 : y / 3 = x / 3 := step1_div3 x
  have hym : y % 3 = (x + 1) % 3 := step1_mod3 x
  have hz3 : z / 3 = x / 3 := by rw [hz, step1_div3, hy3]
  have hzm : z % 3 = (x + 2) % 3 := by
    rw [hz, step1_mod3]
    have : (y + 1) % 3 = (y % 3 + 1) % 3 := by omega
    rw [this, hym]; omega
  change 3 * (z / 3) + (z + 1) % 3 = x
  rw [hz3]
  have : (z + 1) % 3 = (z % 3 + 1) % 3 := by omega
  rw [this, hzm]
  omega

private lemma step2_div3 (x : ℕ) : (3 * (x / 3) + (x + 2) % 3) / 3 = x / 3 := by
  have : (x + 2) % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

private lemma step2_mod3 (x : ℕ) : (3 * (x / 3) + (x + 2) % 3) % 3 = (x + 2) % 3 := by
  have : (x + 2) % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

private lemma step2_cube (x : ℕ) :
    let f := fun t => 3 * (t / 3) + (t + 2) % 3
    f (f (f x)) = x := by
  intro f
  set y := f x with hy
  set z := f y with hz
  have hy3 : y / 3 = x / 3 := step2_div3 x
  have hym : y % 3 = (x + 2) % 3 := step2_mod3 x
  have hz3 : z / 3 = x / 3 := by rw [hz, step2_div3, hy3]
  have hzm : z % 3 = (x + 1) % 3 := by
    rw [hz, step2_mod3]
    have : (y + 2) % 3 = (y % 3 + 2) % 3 := by omega
    rw [this, hym]; omega
  change 3 * (z / 3) + (z + 2) % 3 = x
  rw [hz3]
  have : (z + 2) % 3 = (z % 3 + 2) % 3 := by omega
  rw [this, hzm]
  omega

private lemma step9_div9 (x : ℕ) :
    (9 * (x / 9) + 3 * ((x / 3 + 1) % 3) + x % 3) / 9 = x / 9 := by
  have : (x / 3 + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
  have : x % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

private lemma step9_div3 (x : ℕ) :
    (9 * (x / 9) + 3 * ((x / 3 + 1) % 3) + x % 3) / 3 = 3 * (x / 9) + (x / 3 + 1) % 3 := by
  have : x % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

private lemma step9_mod3 (x : ℕ) :
    (9 * (x / 9) + 3 * ((x / 3 + 1) % 3) + x % 3) % 3 = x % 3 := by
  have : x % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

private lemma step9_cube (x : ℕ) :
    let f := fun t => 9 * (t / 9) + 3 * ((t / 3 + 1) % 3) + t % 3
    f (f (f x)) = x := by
  intro f
  set y := f x with hy
  set z := f y with hz
  have hy9 : y / 9 = x / 9 := step9_div9 x
  have hy3 : y / 3 = 3 * (x / 9) + (x / 3 + 1) % 3 := step9_div3 x
  have hym : y % 3 = x % 3 := step9_mod3 x
  have hz9 : z / 9 = x / 9 := by rw [hz, step9_div9, hy9]
  have hz3 : z / 3 = 3 * (x / 9) + (x / 3 + 2) % 3 := by
    rw [hz, step9_div3, hy9, hy3]
    have : (3 * (x / 9) + (x / 3 + 1) % 3 + 1) % 3 = (x / 3 + 2) % 3 := by omega
    rw [this]
  have hzm : z % 3 = x % 3 := by rw [hz, step9_mod3, hym]
  change 9 * (z / 9) + 3 * ((z / 3 + 1) % 3) + z % 3 = x
  rw [hz9, hz3, hzm]
  have : (3 * (x / 9) + (x / 3 + 2) % 3 + 1) % 3 = (x / 3) % 3 := by omega
  rw [this]
  omega

private lemma nine_dvd_has_valid (n : ℕ) : 9 ∣ n → exists_valid_table n := by
  rintro ⟨m, rfl⟩
  let A : Matrix (Fin (9 * m)) (Fin (9 * m)) Letters :=
    fun i j => toLetter ((i.1 % 3 + j.1 / 3) % 3)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    let σ : Fin (9 * m) → Fin (9 * m) :=
      fun j => ⟨9 * (j.1 / 9) + 3 * ((j.1 / 3 + 1) % 3) + j.1 % 3, by
        have := Nat.mod_lt (j.1 / 3 + 1) (by omega : 0 < 3)
        have := Nat.mod_lt j.1 (by omega : 0 < 3)
        omega⟩
    have h := balanced_of_cycle3 (Finset.univ : Finset (Fin (9 * m))) (fun j => A i j) σ
      (fun _ _ => Finset.mem_univ _)
      (fun j _ => Fin.ext (step9_cube j.1))
      (fun j _ => by
        simp only [A, σ]
        rw [step9_div3]
        have hmod : (i.1 % 3 + (3 * (j.1 / 9) + (j.1 / 3 + 1) % 3)) % 3 =
            ((i.1 % 3 + j.1 / 3) + 1) % 3 := by omega
        rw [hmod, toLetter_next])
    simpa using h
  · intro j
    let σ : Fin (9 * m) → Fin (9 * m) :=
      fun i => ⟨3 * (i.1 / 3) + (i.1 + 1) % 3, by
        have := Nat.mod_lt (i.1 + 1) (by omega : 0 < 3)
        omega⟩
    have h := balanced_of_cycle3 (Finset.univ : Finset (Fin (9 * m))) (fun i => A i j) σ
      (fun _ _ => Finset.mem_univ _)
      (fun i _ => Fin.ext (step1_cube i.1))
      (fun i _ => by
        simp only [A, σ]
        rw [step1_mod3]
        have hmod : ((i.1 + 1) % 3 + j.1 / 3) % 3 =
            ((i.1 % 3 + j.1 / 3) + 1) % 3 := by omega
        rw [hmod, toLetter_next])
    simpa using h
  · intro k hk hdvd
    have hklt : k < 2 * (9 * m) - 1 := Finset.mem_range.mp hk
    have hkmod : k % 3 = 2 := by
      rw [card_diag_I (9 * m) k hklt] at hdvd
      split_ifs at hdvd <;> omega
    let σ : Fin (9 * m) × Fin (9 * m) → Fin (9 * m) × Fin (9 * m) :=
      fun p => (⟨3 * (p.1.1 / 3) + (p.1.1 + 1) % 3, by
                  have := Nat.mod_lt (p.1.1 + 1) (by omega : 0 < 3); omega⟩,
                ⟨3 * (p.2.1 / 3) + (p.2.1 + 2) % 3, by
                  have := Nat.mod_lt (p.2.1 + 2) (by omega : 0 < 3); omega⟩)
    exact balanced_of_cycle3 (diagonal_I_set (9 * m) k) (fun p => A p.1 p.2) σ
      (fun p hp => by
        simp only [diagonal_I_set, mem_filter, mem_univ, true_and] at hp ⊢
        simp only [σ]
        omega)
      (fun p _ => Prod.ext (Fin.ext (step1_cube p.1.1)) (Fin.ext (step2_cube p.2.1)))
      (fun p _ => by
        simp only [A, σ]
        rw [step1_mod3, step2_div3]
        have hmod : ((p.1.1 + 1) % 3 + p.2.1 / 3) % 3 =
            ((p.1.1 % 3 + p.2.1 / 3) + 1) % 3 := by omega
        rw [hmod, toLetter_next])
  · intro k hk hdvd
    have hkIcc := Finset.mem_Icc.mp hk
    have hkmod : k % 3 = 0 := by
      rw [card_diag_II (9 * m) k (by omega) (by omega)] at hdvd
      omega
    let σ : Fin (9 * m) × Fin (9 * m) → Fin (9 * m) × Fin (9 * m) :=
      fun p => (⟨3 * (p.1.1 / 3) + (p.1.1 + 1) % 3, by
                  have := Nat.mod_lt (p.1.1 + 1) (by omega : 0 < 3); omega⟩,
                ⟨3 * (p.2.1 / 3) + (p.2.1 + 1) % 3, by
                  have := Nat.mod_lt (p.2.1 + 1) (by omega : 0 < 3); omega⟩)
    exact balanced_of_cycle3 (diagonal_II_set (9 * m) k) (fun p => A p.1 p.2) σ
      (fun p hp => by
        simp only [diagonal_II_set, mem_filter, mem_univ, true_and] at hp ⊢
        simp only [σ]
        omega)
      (fun p _ => Prod.ext (Fin.ext (step1_cube p.1.1)) (Fin.ext (step1_cube p.2.1)))
      (fun p _ => by
        simp only [A, σ]
        rw [step1_mod3, step1_div3]
        have hmod : ((p.1.1 + 1) % 3 + p.2.1 / 3) % 3 =
            ((p.1.1 % 3 + p.2.1 / 3) + 1) % 3 := by omega
        rw [hmod, toLetter_next])

/--
Find all integers $n$ for which each cell of $n \times n$ table can be filled with one of the letters $I,M$ and $O$ in such a way that: in each row and each column, one third of the entries are $I$, one third are $M$ and one third are $O$; and in any diagonal, if the number of entries on the diagonal is a multiple of three, then one third of the entries are $I$, one third are $M$ and one third are $O$. Note. The rows and columns of an $n \times n$ table are each labelled $1$ to $n$ in a natural order. Thus each cell corresponds to a pair of positive integer $(i,j)$ with $1 \le i,j \le n$. For $n>1$, the table has $4n-2$ diagonals of two types. A diagonal of first type consists all cells $(i,j)$ for which $i+j$ is a constant, and the diagonal of this second type consists all cells $(i,j)$ for which $i-j$ is constant.
-/
theorem imo_2016_p2 : {n | exists_valid_table n} = imo_2016_p2_solution := by
  ext n
  constructor
  · exact valid_needs_nine n
  · exact nine_dvd_has_valid n
