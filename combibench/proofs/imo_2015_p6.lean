import Mathlib

private lemma sum_ge_card_mul (T : Finset ℕ) (hpos : ∀ z ∈ T, 1 ≤ z) :
    T.card * (T.card + 1) ≤ 2 * ∑ z ∈ T, z := by
  induction hn : T.card generalizing T with
  | zero => simp
  | succ k ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.max' hne
    have hm_mem : m ∈ T := Finset.max'_mem T hne
    have hsub : T ⊆ Finset.Icc 1 m := by
      intro z hz
      exact Finset.mem_Icc.mpr ⟨hpos z hz, Finset.le_max' T z hz⟩
    have hcard_le : T.card ≤ m := by
      calc T.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
        _ = m := by simp
    have hcard_erase : (T.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hn]; omega
    have hih := ih (T.erase m) (fun z hz => hpos z (Finset.mem_of_mem_erase hz)) hcard_erase
    have hsum : ∑ z ∈ T, z = ∑ z ∈ T.erase m, z + m :=
      (Finset.sum_erase_add T id hm_mem).symm
    have hmul : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
    omega

private lemma sum_bounds_Icc (T : Finset ℕ) (M : ℕ) (hsub : T ⊆ Finset.Icc 1 M) :
    (T.card : ℤ) * (T.card + 1) ≤ 2 * ∑ z ∈ T, (z : ℤ) ∧
    2 * ∑ z ∈ T, (z : ℤ) ≤ (T.card : ℤ) * (2 * M + 1 - T.card) := by
  have h1nat : T.card * (T.card + 1) ≤ 2 * ∑ z ∈ T, z :=
    sum_ge_card_mul T (fun z hz => (Finset.mem_Icc.mp (hsub hz)).1)
  have h1 : (T.card : ℤ) * (T.card + 1) ≤ 2 * ∑ z ∈ T, (z : ℤ) := by
    have hcast : ((T.card * (T.card + 1) : ℕ) : ℤ) ≤ ((2 * ∑ z ∈ T, z : ℕ) : ℤ) :=
      Nat.cast_le.mpr h1nat
    push_cast at hcast
    exact hcast
  refine ⟨h1, ?_⟩
  let f : ℕ → ℕ := fun z => M + 1 - z
  let T' := T.image f
  have hinj : Set.InjOn f T := by
    intro x hx y hy hxy
    have hxM := (Finset.mem_Icc.mp (hsub hx)).2
    have hyM := (Finset.mem_Icc.mp (hsub hy)).2
    dsimp [f] at hxy
    omega
  have hcard' : T'.card = T.card := Finset.card_image_of_injOn hinj
  have hpos' : ∀ w ∈ T', 1 ≤ w := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    have hzM := (Finset.mem_Icc.mp (hsub hz)).2
    dsimp [f]
    omega
  have h2nat : T'.card * (T'.card + 1) ≤ 2 * ∑ w ∈ T', w := sum_ge_card_mul T' hpos'
  have hsum' : (∑ w ∈ T', (w : ℤ)) = (T.card : ℤ) * (M + 1) - ∑ z ∈ T, (z : ℤ) := by
    rw [Finset.sum_image (by intro x hx y hy hxy; exact hinj hx hy hxy)]
    have hpt : ∀ z ∈ T, ((f z : ℕ) : ℤ) = (M + 1 : ℤ) - (z : ℤ) := by
      intro z hz
      have hzM := (Finset.mem_Icc.mp (hsub hz)).2
      dsimp [f]
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h2int : (T.card : ℤ) * (T.card + 1) ≤ 2 * ∑ w ∈ T', (w : ℤ) := by
    rw [← hcard']
    have hcast : ((T'.card * (T'.card + 1) : ℕ) : ℤ) ≤ ((2 * ∑ w ∈ T', w : ℕ) : ℤ) :=
      Nat.cast_le.mpr h2nat
    push_cast at hcast
    exact hcast
  linarith

/--
The sequence $a_1,a_2,\dots$ of integers satisfies the conditions: (i) $1\le a_j\le2015$ for all $j\ge1$, (ii) $k+a_k\neq \ell+a_\ell$ for all $1\le k<\ell$. Prove that there exist two positive integers $b$ and $N$ for which\[\left\vert\sum_{j=m+1}^n(a_j-b)\right\vert\le1007^2\]for all integers $m$ and $n$ such that $n>m\ge N$.
-/
theorem imo_2015_p6 (a : ℕ+ → ℤ) (ha1 : ∀ j : ℕ+, 1 ≤ a j ∧ a j ≤ 2015)
    (ha2 : ∀ k l, k < l → k + a k ≠ l + a l) :
    ∃ b N : ℕ+, ∀ m n, n > m ∧ m ≥ N → |(∑ j ∈ Finset.Icc (m + 1) n, (a j - b))| ≤ 1007^2 := by
  let v : ℕ → ℕ := fun j => if h : 0 < j then (a ⟨j, h⟩).toNat else 1
  have hv_eq : ∀ (j : ℕ) (h : 0 < j), (v j : ℤ) = a ⟨j, h⟩ := by
    intro j h
    dsimp [v]
    rw [dif_pos h]
    have := (ha1 ⟨j, h⟩).1
    omega
  have hv_bounds : ∀ j : ℕ, 1 ≤ v j ∧ v j ≤ 2015 := by
    intro j
    by_cases h : 0 < j
    · have := ha1 ⟨j, h⟩
      have heq := hv_eq j h
      omega
    · dsimp [v]; rw [dif_neg h]; omega
  let x : ℕ → ℕ := fun j => j + v j
  have hx_inj : ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → x k = x l → k = l := by
    intro k l hk hl heq
    by_contra hne
    have hk' : 0 < k := by omega
    have hl' : 0 < l := by omega
    have hint : ((⟨k, hk'⟩ : ℕ+) : ℤ) + a ⟨k, hk'⟩ = ((⟨l, hl'⟩ : ℕ+) : ℤ) + a ⟨l, hl'⟩ := by
      have h1 := hv_eq k hk'
      have h2 := hv_eq l hl'
      dsimp [x] at heq
      change (k : ℤ) + a ⟨k, hk'⟩ = (l : ℤ) + a ⟨l, hl'⟩
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ha2 ⟨k, hk'⟩ ⟨l, hl'⟩ hlt hint
    · exact ha2 ⟨l, hl'⟩ ⟨k, hk'⟩ hgt hint.symm
  let S : ℕ → Finset ℕ := fun t => ((Finset.Icc 1 t).image x).filter (fun y => t < y)
  have hS_sub : ∀ t : ℕ, S t ⊆ Finset.Icc (t + 1) (t + 2015) := by
    intro t y hy
    rcases Finset.mem_filter.mp hy with ⟨hyimg, hty⟩
    rcases Finset.mem_image.mp hyimg with ⟨j, hj, rfl⟩
    have hj_le := (Finset.mem_Icc.mp hj).2
    have hv_le := (hv_bounds j).2
    dsimp [x] at hty ⊢
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_card_le : ∀ t : ℕ, (S t).card ≤ 2015 := by
    intro t
    calc (S t).card ≤ (Finset.Icc (t + 1) (t + 2015)).card := Finset.card_le_card (hS_sub t)
      _ = 2015 := by simp
  have hS_step : ∀ t : ℕ, S (t + 1) = insert (x (t + 1)) ((S t).erase (t + 1)) := by
    intro t
    ext y
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨⟨j, ⟨hj1, hjt⟩, rfl⟩, hty⟩
      by_cases hjeq : j = t + 1
      · left; rw [hjeq]
      · right
        refine ⟨by omega, ⟨j, ⟨hj1, by omega⟩, rfl⟩, by omega⟩
    · rintro (rfl | ⟨hne, ⟨j, ⟨hj1, hjt⟩, rfl⟩, hty⟩)
      · have hv1 := (hv_bounds (t + 1)).1
        refine ⟨⟨t + 1, ⟨by omega, le_rfl⟩, rfl⟩, ?_⟩
        dsimp [x]; omega
      · refine ⟨⟨j, ⟨hj1, by omega⟩, rfl⟩, by omega⟩
  have hx_not_mem : ∀ t : ℕ, x (t + 1) ∉ (S t).erase (t + 1) := by
    intro t hmem
    have hmemS := Finset.mem_of_mem_erase hmem
    rcases Finset.mem_filter.mp hmemS with ⟨himg, _⟩
    rcases Finset.mem_image.mp himg with ⟨j, hj, heq⟩
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjt := (Finset.mem_Icc.mp hj).2
    have := hx_inj j (t + 1) hj1 (by omega) heq
    omega
  have hS_card_succ : ∀ t : ℕ, (S (t + 1)).card = ((S t).erase (t + 1)).card + 1 := by
    intro t
    rw [hS_step t, Finset.card_insert_of_notMem (hx_not_mem t)]
  have hS_mono_step : ∀ t : ℕ, (S t).card ≤ (S (t + 1)).card := by
    intro t
    rw [hS_card_succ t]
    by_cases hmem : t + 1 ∈ S t
    · rw [Finset.card_erase_of_mem hmem]
      have hpos : 0 < (S t).card := Finset.card_pos.mpr ⟨t + 1, hmem⟩
      omega
    · rw [Finset.erase_eq_of_notMem hmem]
      omega
  have hS_mono : Monotone (fun t => (S t).card) := monotone_nat_of_le_succ hS_mono_step
  have hS1_card : (S 1).card = 1 := by
    have h1 : S 1 = {x 1} := by
      ext y
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, ⟨h1, h2⟩, rfl⟩, _⟩
        have : j = 1 := by omega
        rw [this]
      · rintro rfl
        have hv1 := (hv_bounds 1).1
        exact ⟨⟨1, ⟨le_rfl, le_rfl⟩, rfl⟩, by dsimp [x]; omega⟩
    rw [h1, Finset.card_singleton]
  -- Find maximum cardinality achieved at some N_nat ≥ 1
  let vals : Set ℕ := {c | ∃ t : ℕ, 1 ≤ t ∧ (S t).card = c}
  have hvals_ne : vals.Nonempty := ⟨1, 1, le_rfl, hS1_card⟩
  have hvals_bdd : BddAbove vals := ⟨2015, by rintro c ⟨t, _, rfl⟩; exact hS_card_le t⟩
  let b_nat := sSup vals
  have hb_mem : b_nat ∈ vals := Nat.sSup_mem hvals_ne hvals_bdd
  rcases hb_mem with ⟨N_nat, hN1, hSN⟩
  have hb_ge1 : 1 ≤ b_nat := by
    have hle : (S 1).card ≤ (S N_nat).card := hS_mono hN1
    omega
  have hb_eq : ∀ t : ℕ, N_nat ≤ t → (S t).card = b_nat := by
    intro t ht
    have hle : b_nat ≤ (S t).card := by
      rw [← hSN]; exact hS_mono ht
    have hge : (S t).card ≤ b_nat := le_csSup hvals_bdd ⟨t, by omega, rfl⟩
    omega
  have hmem_succ : ∀ t : ℕ, N_nat ≤ t → t + 1 ∈ S t := by
    intro t ht
    by_contra hnot
    have h1 := hS_card_succ t
    rw [Finset.erase_eq_of_notMem hnot, hb_eq t ht, hb_eq (t + 1) (by omega)] at h1
    omega
  -- Potential function
  let P : ℕ → ℤ := fun t => ∑ y ∈ S t, ((y : ℤ) - (t : ℤ))
  have hP_step : ∀ t : ℕ, N_nat ≤ t → P (t + 1) - P t = (v (t + 1) : ℤ) - (b_nat : ℤ) := by
    intro t ht
    have hmem : t + 1 ∈ S t := hmem_succ t ht
    have hcard : (S t).card = b_nat := hb_eq t ht
    have hP1 : P (t + 1) = ((x (t + 1) : ℤ) - ((t + 1 : ℕ) : ℤ)) +
        ∑ y ∈ (S t).erase (t + 1), ((y : ℤ) - ((t + 1 : ℕ) : ℤ)) := by
      dsimp [P]
      rw [hS_step t, Finset.sum_insert (hx_not_mem t)]
    have herase : ∑ y ∈ (S t).erase (t + 1), ((y : ℤ) - ((t + 1 : ℕ) : ℤ)) =
        ∑ y ∈ S t, ((y : ℤ) - ((t + 1 : ℕ) : ℤ)) := by
      have hadd := Finset.sum_erase_add (S t) (fun y => ((y : ℤ) - ((t + 1 : ℕ) : ℤ))) hmem
      linarith
    have hshift : ∑ y ∈ S t, ((y : ℤ) - ((t + 1 : ℕ) : ℤ)) = P t - (b_nat : ℤ) := by
      have hpt : ∀ y ∈ S t, ((y : ℤ) - ((t + 1 : ℕ) : ℤ)) = ((y : ℤ) - (t : ℤ)) - 1 := by
        intro y _; push_cast; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      dsimp [P]; ring
    have hxval : (x (t + 1) : ℤ) - ((t + 1 : ℕ) : ℤ) = (v (t + 1) : ℤ) := by
      dsimp [x]; push_cast; ring
    linarith
  have hP_tele : ∀ m n : ℕ, N_nat ≤ m → m ≤ n →
      (∑ j ∈ Finset.Icc (m + 1) n, ((v j : ℤ) - (b_nat : ℤ))) = P n - P m := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      have : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, sub_self]
    | succ k hmk ih =>
      have hIcc : Finset.Icc (m + 1) (k + 1) = insert (k + 1) (Finset.Icc (m + 1) k) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc (m + 1) k := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hst := hP_step k (by omega)
      linarith
  -- Bound P t for t ≥ N_nat
  have hP_bounds : ∀ t : ℕ, N_nat ≤ t →
      let c : ℤ := (b_nat - 1 : ℕ)
      c * (c + 1) ≤ 2 * (P t - (b_nat : ℤ)) ∧
      2 * (P t - (b_nat : ℤ)) ≤ c * (2 * 2014 + 1 - c) := by
    intro t ht
    have hmem : t + 1 ∈ S t := hmem_succ t ht
    have hcard : (S t).card = b_nat := hb_eq t ht
    let E := (S t).erase (t + 1)
    let T := E.image (fun y => y - (t + 1))
    have hE_gt : ∀ y ∈ E, t + 1 < y := by
      intro y hy
      have hne : y ≠ t + 1 := (Finset.mem_erase.mp hy).1
      have hge := (Finset.mem_Icc.mp (hS_sub t (Finset.mem_of_mem_erase hy))).1
      omega
    have hE_le : ∀ y ∈ E, y ≤ t + 2015 := by
      intro y hy
      exact (Finset.mem_Icc.mp (hS_sub t (Finset.mem_of_mem_erase hy))).2
    have hT_sub : T ⊆ Finset.Icc 1 2014 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have h1 := hE_gt y hy
      have h2 := hE_le y hy
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun y => y - (t + 1)) E := by
      intro y₁ hy₁ y₂ hy₂ hyeq
      dsimp only at hyeq
      have h1 := hE_gt y₁ hy₁
      have h2 := hE_gt y₂ hy₂
      omega
    have hT_card : T.card = b_nat - 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hmem, hcard]
    have hP_eq : P t - (b_nat : ℤ) = ∑ z ∈ T, (z : ℤ) := by
      have h1 : P t = ((t + 1 : ℤ) - (t : ℤ)) + ∑ y ∈ E, ((y : ℤ) - (t : ℤ)) := by
        dsimp [P, E]
        have hadd := Finset.sum_erase_add (S t) (fun y => ((y : ℤ) - (t : ℤ))) hmem
        push_cast at hadd ⊢
        linarith
      have h2 : ∑ z ∈ T, (z : ℤ) = ∑ y ∈ E, ((y : ℤ) - (t : ℤ) - 1) := by
        rw [Finset.sum_image (by intro y₁ hy₁ y₂ hy₂ hyeq; exact hinj hy₁ hy₂ hyeq)]
        refine Finset.sum_congr rfl ?_
        intro y hy
        have hgt := hE_gt y hy
        omega
      have h3 : ∑ y ∈ E, ((y : ℤ) - (t : ℤ) - 1) = (∑ y ∈ E, ((y : ℤ) - (t : ℤ))) - (E.card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hEcard : (E.card : ℤ) = (b_nat : ℤ) - 1 := by
        have : E.card = b_nat - 1 := by rw [Finset.card_erase_of_mem hmem, hcard]
        omega
      linarith
    have hbnd := sum_bounds_Icc T 2014 hT_sub
    rw [hT_card, ← hP_eq] at hbnd
    exact hbnd
  let b : ℕ+ := ⟨b_nat, by omega⟩
  let N : ℕ+ := ⟨N_nat, by omega⟩
  refine ⟨b, N, ?_⟩
  intro m n ⟨hnm, hmN⟩
  have hsum_eq : (∑ j ∈ Finset.Icc (m + 1) n, (a j - (b : ℤ))) =
      ∑ j ∈ Finset.Icc ((m : ℕ) + 1) (n : ℕ), ((v j : ℤ) - (b_nat : ℤ)) := by
    refine Finset.sum_nbij (fun j : ℕ+ => (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    · intro j₁ _ j₂ _ h
      exact Subtype.ext h
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      have hpos : 0 < j := by omega
      refine ⟨⟨j, hpos⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · exact h1
      · exact h2
    · intro j _
      have heq := hv_eq (j : ℕ) j.2
      rw [heq]
      rfl
  rw [hsum_eq, hP_tele (m : ℕ) (n : ℕ) hmN (le_of_lt hnm)]
  have hbm := hP_bounds (m : ℕ) hmN
  have hbn := hP_bounds (n : ℕ) (le_trans hmN (le_of_lt hnm))
  dsimp only at hbm hbn
  set c : ℤ := ((b_nat - 1 : ℕ) : ℤ)
  have hsq : 0 ≤ (c - 1007) ^ 2 := sq_nonneg (c - 1007)
  have hdiff_bound : c * (2 * 2014 + 1 - c) - c * (c + 1) ≤ 2 * 1007 ^ 2 := by
    have hid : 2 * 1007 ^ 2 - (c * (2 * 2014 + 1 - c) - c * (c + 1)) = 2 * (c - 1007) ^ 2 := by ring
    linarith [hsq, hid]
  rw [abs_le]
  constructor
  · linarith [hbm.2, hbn.1, hdiff_bound]
  · linarith [hbn.2, hbm.1, hdiff_bound]
