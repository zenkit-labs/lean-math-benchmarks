import Mathlib

open scoped Finset

-- The condition of the problem. Following usual Lean conventions, this is expressed with indices starting from 0, rather than from 1 as in the informal statement (but `N` remains as the index of the last term for which `a n` is not defined in terms of previous terms).
def Condition (a : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ n, N < n → a n = #{i ∈ Finset.range n | a i = a (n - 1)}

-- The property of a sequence being eventually periodic.
def EventuallyPeriodic (b : ℕ → ℕ) : Prop := ∃ p M, 0 < p ∧ ∀ m, M ≤ m → b (m + p) = b m

namespace IMO2024P3

private def cnt (a : ℕ → ℕ) (n x : ℕ) : ℕ := #{i ∈ Finset.range n | a i = x}

private lemma cnt_zero (a : ℕ → ℕ) (x : ℕ) : cnt a 0 x = 0 := by
  simp [cnt]

private lemma cnt_succ (a : ℕ → ℕ) (n x : ℕ) :
    cnt a (n + 1) x = cnt a n x + if a n = x then 1 else 0 := by
  simp only [cnt, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

private lemma cnt_mono (a : ℕ → ℕ) (x : ℕ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    cnt a n₁ x ≤ cnt a n₂ x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))

private lemma cnt_le (a : ℕ → ℕ) (n x : ℕ) : cnt a n x ≤ n := by
  calc
    cnt a n x ≤ (Finset.range n).card := Finset.card_filter_le _ _
    _ = n := Finset.card_range n

private lemma cnt_lt_of_eq (a : ℕ → ℕ) {j₁ j₂ : ℕ} (hlt : j₁ < j₂) (heq : a j₁ = a j₂) :
    cnt a (j₁ + 1) (a j₁) < cnt a (j₂ + 1) (a j₂) := by
  have hle : cnt a (j₁ + 1) (a j₁) ≤ cnt a j₂ (a j₂) := by
    rw [← heq]
    exact cnt_mono a (a j₁) (by omega)
  have h2 : cnt a (j₂ + 1) (a j₂) = cnt a j₂ (a j₂) + 1 := by
    rw [cnt_succ, if_pos rfl]
  omega

private lemma exists_first_cnt (a : ℕ → ℕ) (x k n : ℕ) (hk : 0 < k) (hge : k ≤ cnt a n x) :
    ∃ j, j < n ∧ a j = x ∧ cnt a (j + 1) x = k := by
  induction n with
  | zero =>
      rw [cnt_zero] at hge
      omega
  | succ n ih =>
      by_cases hle : k ≤ cnt a n x
      · obtain ⟨j, hj, hax, hcnt⟩ := ih hle
        exact ⟨j, by omega, hax, hcnt⟩
      · rw [cnt_succ] at hge
        by_cases hax : a n = x
        · simp only [hax, ↓reduceIte] at hge
          refine ⟨n, Nat.lt_succ_self n, hax, ?_⟩
          rw [cnt_succ, if_pos hax]
          omega
        · simp only [hax, ↓reduceIte, add_zero] at hge
          omega

private lemma cnt_eq_card_ge {a : ℕ → ℕ} {N : ℕ} (h : Condition a N) (M : ℕ)
    (hNM : N ≤ M) (hinit : ∀ i ≤ N, a i ≤ M) {n k : ℕ} (_hn : N ≤ n) (hk : M < k) :
    cnt a (n + 1) k = #{x ∈ (Finset.range n).image a | k ≤ cnt a n x} := by
  unfold cnt
  refine Finset.card_bij (fun j _ => a (j - 1)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hjN : N < j := by
      by_contra hle
      have := hinit j (by omega)
      omega
    have hjm1 : j - 1 < n := by omega
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    refine ⟨⟨j - 1, hjm1, rfl⟩, ?_⟩
    have haj : a j = cnt a j (a (j - 1)) := h.2 j hjN
    rw [← hj.2, haj]
    exact cnt_mono a (a (j - 1)) (by omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    have hj₁N : N < j₁ := by
      by_contra hle; have := hinit j₁ (by omega); omega
    have hj₂N : N < j₂ := by
      by_contra hle; have := hinit j₂ (by omega); omega
    have h1 : cnt a j₁ (a (j₁ - 1)) = k := by
      change #{i ∈ Finset.range j₁ | a i = a (j₁ - 1)} = k
      rw [← h.2 j₁ hj₁N, hj₁.2]
    have h2 : cnt a j₂ (a (j₂ - 1)) = k := by
      change #{i ∈ Finset.range j₂ | a i = a (j₂ - 1)} = k
      rw [← h.2 j₂ hj₂N, hj₂.2]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : j₁ - 1 < j₂ - 1 := by omega
      have hcnt := cnt_lt_of_eq a hlt' heq
      have hj1eq : j₁ - 1 + 1 = j₁ := by omega
      have hj2eq : j₂ - 1 + 1 = j₂ := by omega
      rw [hj1eq, hj2eq] at hcnt
      omega
    · have hlt' : j₂ - 1 < j₁ - 1 := by omega
      have hcnt := cnt_lt_of_eq a hlt' heq.symm
      have hj1eq : j₁ - 1 + 1 = j₁ := by omega
      have hj2eq : j₂ - 1 + 1 = j₂ := by omega
      rw [hj1eq, hj2eq] at hcnt
      omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx
    have hk_pos : 0 < k := by omega
    obtain ⟨j₀, hj₀, hax, hcnt⟩ := exists_first_cnt a x k n hk_pos hx.2
    have hjN : N < j₀ + 1 := by
      have hle := cnt_le a (j₀ + 1) x
      omega
    refine ⟨j₀ + 1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [h.2 (j₀ + 1) hjN]
      simpa [hax] using hcnt
    · simpa using hax

private lemma cnt_le_M_of_gt {a : ℕ → ℕ} {N : ℕ} (h : Condition a N) (M : ℕ)
    (hNM : N ≤ M) (hinit : ∀ i ≤ N, a i ≤ M) :
    ∀ n k, M < k → cnt a n k ≤ M := by
  have hstep : ∀ d k, M < k → cnt a (N + 1 + d) k ≤ M := by
    intro d
    induction d with
    | zero =>
        intro k hk
        have hemp : Finset.filter (fun i => a i = k) (Finset.range (N + 1)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi
          have := hinit i (by simp only [Finset.mem_range] at hi; omega)
          omega
        simp [cnt, hemp]
    | succ d ih =>
        intro k hk
        have hEq := cnt_eq_card_ge h M hNM hinit (n := N + 1 + d) (by omega) hk
        rw [show N + 1 + (d + 1) = (N + 1 + d) + 1 by omega, hEq]
        have hsub : {x ∈ (Finset.range (N + 1 + d)).image a | k ≤ cnt a (N + 1 + d) x} ⊆
            Finset.Icc 1 M := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx
          rcases hx with ⟨⟨i, _, rfl⟩, hge⟩
          simp only [Finset.mem_Icc]
          refine ⟨h.1 i, ?_⟩
          by_contra hgt
          have := ih (a i) (by omega)
          omega
        calc
          #{x ∈ (Finset.range (N + 1 + d)).image a | k ≤ cnt a (N + 1 + d) x}
              ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
          _ = M := by simp
  intro n k hk
  exact le_trans (cnt_mono a k (by omega : n ≤ N + 1 + n)) (hstep n k hk)

private lemma exists_forall_ne_of_cnt_le {a : ℕ → ℕ} {x B : ℕ} (hB : ∀ n, cnt a n x ≤ B) :
    ∃ m, ∀ n ≥ m, a n ≠ x := by
  by_contra h
  push_neg at h
  have hgrow : ∀ d, ∃ n, d ≤ cnt a n x := by
    intro d
    induction d with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ d ih =>
        obtain ⟨n₀, hn₀⟩ := ih
        obtain ⟨n₁, hn₁_ge, hn₁_eq⟩ := h n₀
        refine ⟨n₁ + 1, ?_⟩
        rw [cnt_succ, if_pos hn₁_eq]
        have hle := cnt_mono a x hn₁_ge
        omega
  obtain ⟨n, hn⟩ := hgrow (B + 1)
  have := hB n
  omega

private lemma exists_mem_ge_of_unbounded {a : ℕ → ℕ} {x : ℕ}
    (hunb : ∀ B, ∃ n, B ≤ cnt a n x) (T : ℕ) :
    ∃ n ≥ T, a n = x := by
  by_contra h
  push_neg at h
  have hle : ∀ n, cnt a n x ≤ cnt a T x := by
    intro n
    by_cases hn : n ≤ T
    · exact cnt_mono a x hn
    · have hsub : {i ∈ Finset.range n | a i = x} ⊆ {i ∈ Finset.range T | a i = x} := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        refine ⟨?_, hi.2⟩
        by_contra hge
        exact h i (by omega) hi.2
      exact Finset.card_le_card hsub
  obtain ⟨n, hn⟩ := hunb (cnt a T x + 1)
  have := hle n
  omega

-- k-th largest element of f : Fin L → ℕ (0-indexed: k = 0 is max, k = L - 1 is min)
private lemma kthLargest_set_nonempty {L : ℕ} (f : Fin L → ℕ) (k : Fin L) :
    ((Finset.univ.image f).filter (fun m => k.val + 1 ≤ #{z : Fin L | m ≤ f z})).Nonempty := by
  have huniv : (Finset.univ : Finset (Fin L)).Nonempty := ⟨k, Finset.mem_univ k⟩
  let m := Finset.univ.inf' huniv f
  refine ⟨m, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_inf' huniv f
    exact Finset.mem_image.mpr ⟨z₀, Finset.mem_univ z₀, hz₀.symm⟩
  · have hAll : Finset.univ.filter (fun z : Fin L => m ≤ f z) = Finset.univ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.inf'_le f (Finset.mem_univ z)
    rw [hAll, Finset.card_univ, Fintype.card_fin]
    omega

private def kthLargest {L : ℕ} (f : Fin L → ℕ) (k : Fin L) : ℕ :=
  ((Finset.univ.image f).filter (fun m => k.val + 1 ≤ #{z : Fin L | m ≤ f z})).max'
    (kthLargest_set_nonempty f k)

private lemma le_kthLargest_iff {L : ℕ} (f : Fin L → ℕ) (k : Fin L) (m : ℕ) :
    m ≤ kthLargest f k ↔ k.val + 1 ≤ #{z : Fin L | m ≤ f z} := by
  constructor
  · intro hm
    have hmem := Finset.max'_mem _ (kthLargest_set_nonempty f k)
    have hge : k.val + 1 ≤ #{z : Fin L | kthLargest f k ≤ f z} :=
      (Finset.mem_filter.mp hmem).2
    have hsub : Finset.univ.filter (fun z : Fin L => kthLargest f k ≤ f z) ⊆
        Finset.univ.filter (fun z : Fin L => m ≤ f z) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact le_trans hm hz
    exact le_trans hge (Finset.card_le_card hsub)
  · intro hcard
    let T := Finset.univ.filter (fun z : Fin L => m ≤ f z)
    have hTne : T.Nonempty := Finset.card_pos.mp (by dsimp only [T]; omega)
    let m' := T.inf' hTne f
    obtain ⟨z₀, hz₀T, hz₀eq⟩ := Finset.exists_mem_eq_inf' hTne f
    have hm_le : m ≤ m' := by
      dsimp only [m']
      rw [hz₀eq]
      exact (Finset.mem_filter.mp hz₀T).2
    have hm'_mem : m' ∈ (Finset.univ.image f).filter
        (fun x => k.val + 1 ≤ #{z : Fin L | x ≤ f z}) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z₀, Finset.mem_univ z₀, hz₀eq.symm⟩, ?_⟩
      have hsub : T ⊆ Finset.univ.filter (fun z : Fin L => m' ≤ f z) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.inf'_le f hz
      exact le_trans hcard (Finset.card_le_card hsub)
    exact le_trans hm_le (Finset.le_max' _ m' hm'_mem)

private lemma kthLargest_antitone {L : ℕ} (f : Fin L → ℕ) {k₁ k₂ : Fin L} (hle : k₁.val ≤ k₂.val) :
    kthLargest f k₂ ≤ kthLargest f k₁ := by
  rw [le_kthLargest_iff]
  have h := (le_kthLargest_iff f k₂ (kthLargest f k₂)).mp le_rfl
  omega

private lemma le_kthLargest_zero {L : ℕ} (hL : 0 < L) (f : Fin L → ℕ) (z : Fin L) :
    f z ≤ kthLargest f ⟨0, hL⟩ := by
  rw [le_kthLargest_iff]
  have hmem : z ∈ Finset.univ.filter (fun w : Fin L => f z ≤ f w) := by simp
  have hpos := Finset.card_pos.mpr ⟨z, hmem⟩
  dsimp only
  omega

private lemma kthLargest_last_le {L : ℕ} (hL : 0 < L) (f : Fin L → ℕ) (z : Fin L) :
    kthLargest f ⟨L - 1, by omega⟩ ≤ f z := by
  have hcard : L ≤ #{w : Fin L | kthLargest f ⟨L - 1, by omega⟩ ≤ f w} := by
    have h := (le_kthLargest_iff f ⟨L - 1, by omega⟩ (kthLargest f ⟨L - 1, by omega⟩)).mp le_rfl
    simpa [Nat.sub_add_cancel hL] using h
  have hEq : Finset.univ.filter (fun w : Fin L => kthLargest f ⟨L - 1, by omega⟩ ≤ f w) =
      Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    simp only [Finset.card_univ, Fintype.card_fin]
    exact hcard
  have hz : z ∈ Finset.univ.filter (fun w : Fin L => kthLargest f ⟨L - 1, by omega⟩ ≤ f w) := by
    rw [hEq]; exact Finset.mem_univ z
  exact (Finset.mem_filter.mp hz).2

private lemma kthLargest_add_const {L : ℕ} (f : Fin L → ℕ) (c : ℕ) (k : Fin L) :
    kthLargest (fun z => c + f z) k = c + kthLargest f k := by
  apply le_antisymm
  · by_contra hgt
    have hge : c + kthLargest f k + 1 ≤ kthLargest (fun z => c + f z) k := by omega
    rw [le_kthLargest_iff] at hge
    have hEq : Finset.univ.filter (fun z : Fin L => c + kthLargest f k + 1 ≤ c + f z) =
        Finset.univ.filter (fun z : Fin L => kthLargest f k + 1 ≤ f z) := by
      ext z; simp; omega
    rw [hEq] at hge
    have := (le_kthLargest_iff f k (kthLargest f k + 1)).mpr hge
    omega
  · rw [le_kthLargest_iff]
    have h := (le_kthLargest_iff f k (kthLargest f k)).mp le_rfl
    have hEq : Finset.univ.filter (fun z : Fin L => c + kthLargest f k ≤ c + f z) =
        Finset.univ.filter (fun z : Fin L => kthLargest f k ≤ f z) := by
      ext z; simp
    rw [hEq]
    exact h

private lemma kthLargest_update {L : ℕ} (f f' : Fin L → ℕ) (x : Fin L)
    (hf' : ∀ z, f' z = f z + if z = x then 1 else 0) (k : Fin L) :
    kthLargest f' k = kthLargest f k +
      if k.val + 1 = #{z : Fin L | f' x ≤ f' z} then 1 else 0 := by
  let c := f x
  have hfx' : f' x = c + 1 := by simp [c, hf' x]
  let r := #{z : Fin L | c + 1 ≤ f' z}
  have hr_eq : #{z : Fin L | f' x ≤ f' z} = r := by rw [hfx']
  rw [hr_eq]
  have hcount_ne : ∀ m, m ≠ c + 1 →
      #{z : Fin L | m ≤ f' z} = #{z : Fin L | m ≤ f z} := by
    intro m hm
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf' z]
    by_cases hzx : z = x
    · subst hzx; simp only [↓reduceIte]; change m ≤ c + 1 ↔ m ≤ c; omega
    · simp [hzx]
  have hcount_eq : #{z : Fin L | c + 1 ≤ f' z} = #{z : Fin L | c + 1 ≤ f z} + 1 := by
    have hEq : Finset.univ.filter (fun z : Fin L => c + 1 ≤ f' z) =
        insert x (Finset.univ.filter (fun z : Fin L => c + 1 ≤ f z)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hf' z]
      by_cases hzx : z = x
      · subst hzx; simp [c]
      · simp [hzx]
    rw [hEq, Finset.card_insert_of_notMem]
    simp [c]
  have hr_pos : 1 ≤ r := by
    have hmem : x ∈ Finset.univ.filter (fun z : Fin L => c + 1 ≤ f' z) := by
      simp [hfx']
    exact Finset.card_pos.mpr ⟨x, hmem⟩
  split_ifs with hkr
  · have h1 : kthLargest f' k = c + 1 := by
      apply le_antisymm
      · by_contra hgt
        have hge : c + 2 ≤ kthLargest f' k := by omega
        rw [le_kthLargest_iff, hcount_ne (c + 2) (by omega)] at hge
        have hsub : Finset.univ.filter (fun z : Fin L => c + 2 ≤ f z) ⊆
            Finset.univ.filter (fun z : Fin L => c + 1 ≤ f z) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          omega
        have hle := Finset.card_le_card hsub
        omega
      · rw [le_kthLargest_iff]
        omega
    have h2 : kthLargest f k = c := by
      apply le_antisymm
      · by_contra hgt
        have hge : c + 1 ≤ kthLargest f k := by omega
        rw [le_kthLargest_iff] at hge
        omega
      · rw [le_kthLargest_iff, ← hcount_ne c (by omega)]
        have hsub : Finset.univ.filter (fun z : Fin L => c + 1 ≤ f' z) ⊆
            Finset.univ.filter (fun z : Fin L => c ≤ f' z) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          omega
        have hle := Finset.card_le_card hsub
        omega
    omega
  · simp only [add_zero]
    have hiff : ∀ m, m ≤ kthLargest f' k ↔ m ≤ kthLargest f k := by
      intro m
      rw [le_kthLargest_iff, le_kthLargest_iff]
      by_cases hm : m = c + 1
      · subst hm; omega
      · rw [hcount_ne m hm]
    exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private theorem dynamical_periodic {L : ℕ} (hL : 0 < L)
    (b' : ℕ → Fin L) (v : ℕ → Fin L → ℕ)
    (hb_step : ∀ t, (b' (t + 1)).val + 1 = #{z : Fin L | v t (b' t) ≤ v t z})
    (hv_step : ∀ t z, v (t + 1) z = v t z + if z = b' (t + 1) then 1 else 0)
    (hb_inf : ∀ z : Fin L, ∀ T : ℕ, ∃ t ≥ T, b' t = z) :
    EventuallyPeriodic (fun t => (b' t).val) := by
  classical
  have hw_step : ∀ t (k : Fin L),
      kthLargest (v (t + 1)) k = kthLargest (v t) k + if k = b' (t + 2) then 1 else 0 := by
    intro t k
    have hu := kthLargest_update (v t) (v (t + 1)) (b' (t + 1)) (hv_step t) k
    have hr : #{z : Fin L | v (t + 1) (b' (t + 1)) ≤ v (t + 1) z} = (b' (t + 2)).val + 1 :=
      (hb_step (t + 1)).symm
    rw [hr] at hu
    have hcond : (k.val + 1 = (b' (t + 2)).val + 1) ↔ k = b' (t + 2) := by
      constructor
      · intro h; exact Fin.ext (by omega)
      · intro h; rw [h]
    simp only [hcond] at hu
    exact hu
  let C : Fin L → ℤ := fun k => (kthLargest (v 0) k : ℤ) - (v 1 k : ℤ)
  have hinv : ∀ t (k : Fin L), (kthLargest (v t) k : ℤ) - (v (t + 1) k : ℤ) = C k := by
    intro t
    induction t with
    | zero => intro k; rfl
    | succ t ih =>
        intro k
        rw [hw_step t k, hv_step (t + 1) k]
        have hih := ih k
        split_ifs <;> push_cast <;> omega
  let D : ℕ := Finset.univ.sup (fun k : Fin L => (C k).natAbs)
  have hD_bound : ∀ k : Fin L, (C k).natAbs ≤ D :=
    fun k => Finset.le_sup (f := fun k : Fin L => (C k).natAbs) (Finset.mem_univ k)
  have htrap : ∀ (t₀ : ℕ) (k : Fin L), k.val + 1 < L →
      (∀ i j : Fin L, i.val ≤ k.val → k.val < j.val → v t₀ j < v t₀ i) →
      (b' t₀).val ≤ k.val → False := by
    intro t₀ k hk hsep hb0
    have hall : ∀ s : ℕ,
        (∀ i j : Fin L, i.val ≤ k.val → k.val < j.val → v (t₀ + s) j < v (t₀ + s) i) ∧
        (b' (t₀ + s)).val ≤ k.val := by
      intro s
      induction s with
      | zero => exact ⟨hsep, hb0⟩
      | succ s ih =>
          rcases ih with ⟨hsep_s, hb_s⟩
          have hb_next : (b' (t₀ + s + 1)).val ≤ k.val := by
            have hsub : Finset.univ.filter (fun z : Fin L => v (t₀ + s) (b' (t₀ + s)) ≤ v (t₀ + s) z) ⊆
                Finset.univ.filter (fun z : Fin L => z.val ≤ k.val) := by
              intro z hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              by_contra hgt
              have := hsep_s (b' (t₀ + s)) z hb_s (by omega)
              omega
            have hcard_le : (b' (t₀ + s + 1)).val + 1 ≤
                (Finset.univ.filter (fun z : Fin L => z.val ≤ k.val)).card := by
              rw [hb_step (t₀ + s)]
              exact Finset.card_le_card hsub
            have hcard_k : (Finset.univ.filter (fun z : Fin L => z.val ≤ k.val)).card = k.val + 1 := by
              have hbij : (Finset.univ.filter (fun z : Fin L => z.val ≤ k.val)).card =
                  (Finset.range (k.val + 1)).card := by
                refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
                · intro z hz
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
                  simp only [Finset.mem_range]; omega
                · intro z₁ _ z₂ _ h; exact Fin.ext h
                · intro m hm
                  simp only [Finset.mem_range] at hm
                  exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change m ≤ k.val; omega⟩, rfl⟩
              rw [hbij, Finset.card_range]
            omega
          refine ⟨?_, hb_next⟩
          intro i j hi hj
          rw [show t₀ + (s + 1) = t₀ + s + 1 by omega, hv_step (t₀ + s) j, hv_step (t₀ + s) i]
          have hjne : j ≠ b' (t₀ + s + 1) := by
            intro heq; rw [heq] at hj; omega
          simp only [hjne, ↓reduceIte, add_zero]
          have := hsep_s i j hi hj
          omega
    obtain ⟨t, ht_ge, ht_eq⟩ := hb_inf ⟨L - 1, by omega⟩ t₀
    have hle := (hall (t - t₀)).2
    have hteq : t₀ + (t - t₀) = t := by omega
    rw [hteq, ht_eq] at hle
    dsimp at hle
    omega
  let B : ℕ := max (2 * D + 2) (kthLargest (v 0) ⟨0, hL⟩)
  have hgap : ∀ t (k : Fin L) (hk : k.val + 1 < L),
      kthLargest (v t) k - kthLargest (v t) ⟨k.val + 1, hk⟩ ≤ B := by
    intro t
    induction t with
    | zero =>
        intro k hk
        have hle := kthLargest_antitone (v 0) (k₁ := ⟨0, hL⟩) (k₂ := k) (Nat.zero_le _)
        have hB : kthLargest (v 0) ⟨0, hL⟩ ≤ B := le_max_right _ _
        omega
    | succ t ih =>
        intro k hk
        have hih := ih k hk
        have hwk := hw_step t k
        have hwk' := hw_step t ⟨k.val + 1, hk⟩
        by_cases hkb : k = b' (t + 2)
        · have hk'ne : (⟨k.val + 1, hk⟩ : Fin L) ≠ b' (t + 2) := by
            intro heq
            have : (⟨k.val + 1, hk⟩ : Fin L).val = k.val := by rw [heq, ← hkb]
            dsimp at this; omega
          rw [if_pos hkb] at hwk
          rw [if_neg hk'ne, add_zero] at hwk'
          by_cases hlt : kthLargest (v t) k - kthLargest (v t) ⟨k.val + 1, hk⟩ < B
          · omega
          · exfalso
            have hB1 : 2 * D + 2 ≤ B := le_max_left _ _
            have hbig : kthLargest (v (t + 1)) ⟨k.val + 1, hk⟩ + 2 * D + 3 ≤
                kthLargest (v (t + 1)) k := by
              omega
            refine htrap (t + 2) k hk ?_ (by rw [← hkb])
            intro i j hi hj
            have hwi : kthLargest (v (t + 1)) k ≤ kthLargest (v (t + 1)) i :=
              kthLargest_antitone (v (t + 1)) hi
            have hwj : kthLargest (v (t + 1)) j ≤ kthLargest (v (t + 1)) ⟨k.val + 1, hk⟩ :=
              kthLargest_antitone (v (t + 1)) (by dsimp; omega)
            have hinvi : (kthLargest (v (t + 1)) i : ℤ) - (v (t + 2) i : ℤ) = C i := by
              simpa [show t + 1 + 1 = t + 2 by omega] using hinv (t + 1) i
            have hinvj : (kthLargest (v (t + 1)) j : ℤ) - (v (t + 2) j : ℤ) = C j := by
              simpa [show t + 1 + 1 = t + 2 by omega] using hinv (t + 1) j
            have hDi := hD_bound i
            have hDj := hD_bound j
            omega
        · rw [if_neg hkb, add_zero] at hwk
          omega
  have hdiam_step : ∀ t (d : ℕ) (hd : d < L),
      kthLargest (v t) ⟨0, hL⟩ ≤ kthLargest (v t) ⟨d, hd⟩ + d * B := by
    intro t d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hg := hgap t ⟨d, by omega⟩ hd
        dsimp only at hg
        have : (d + 1) * B = d * B + B := by ring
        omega
  let M_diam : ℕ := (L - 1) * B
  let lastK : Fin L := ⟨L - 1, by omega⟩
  have hdiff_le : ∀ t (z : Fin L), v t z - kthLargest (v t) lastK ≤ M_diam := by
    intro t z
    have h1 := le_kthLargest_zero hL (v t) z
    have h2 := hdiam_step t (L - 1) (by omega)
    dsimp only [M_diam, lastK]
    omega
  let State := (Fin L → Fin (M_diam + 1)) × Fin L
  let state : ℕ → State := fun t =>
    (fun z => ⟨v t z - kthLargest (v t) lastK, by have := hdiff_le t z; omega⟩, b' t)
  have hdet : ∀ s₁ s₂, state s₁ = state s₂ → state (s₁ + 1) = state (s₂ + 1) := by
    intro s₁ s₂ hst
    have hrel : ∀ z : Fin L, v s₁ z - kthLargest (v s₁) lastK = v s₂ z - kthLargest (v s₂) lastK := by
      intro z
      have := congrArg (fun st : State => (st.1 z).val) hst
      simpa [state] using this
    have hb_eq : b' s₁ = b' s₂ := congrArg Prod.snd hst
    have hm1 : ∀ z, kthLargest (v s₁) lastK ≤ v s₁ z := kthLargest_last_le hL (v s₁)
    have hm2 : ∀ z, kthLargest (v s₂) lastK ≤ v s₂ z := kthLargest_last_le hL (v s₂)
    have hb_next : b' (s₁ + 1) = b' (s₂ + 1) := by
      apply Fin.ext
      have h1 := hb_step s₁
      have h2 := hb_step s₂
      have hfilt : Finset.univ.filter (fun z : Fin L => v s₁ (b' s₁) ≤ v s₁ z) =
          Finset.univ.filter (fun z : Fin L => v s₂ (b' s₂) ≤ v s₂ z) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hrz := hrel z
        have hrb : v s₁ (b' s₁) - kthLargest (v s₁) lastK =
            v s₂ (b' s₂) - kthLargest (v s₂) lastK := by
          rw [← hb_eq]
          exact hrel (b' s₁)
        have := hm1 z; have := hm1 (b' s₁); have := hm2 z; have := hm2 (b' s₂)
        omega
      rw [hfilt] at h1
      omega
    let u : ℕ → Fin L → ℕ := fun s z =>
      (v s z - kthLargest (v s) lastK) + if z = b' (s + 1) then 1 else 0
    have hu_eq : u s₁ = u s₂ := by
      funext z
      simp only [u, hrel z, hb_next]
    have hv_decomp : ∀ s, v (s + 1) = fun z => kthLargest (v s) lastK + u s z := by
      intro s
      funext z
      have hmz : kthLargest (v s) lastK ≤ v s z := kthLargest_last_le hL (v s) z
      rw [hv_step s z]
      dsimp only [u]
      omega
    have hmin_next : ∀ s, kthLargest (v (s + 1)) lastK =
        kthLargest (v s) lastK + kthLargest (u s) lastK := by
      intro s
      rw [hv_decomp s, kthLargest_add_const]
    have hrel_next : ∀ z : Fin L,
        v (s₁ + 1) z - kthLargest (v (s₁ + 1)) lastK =
        v (s₂ + 1) z - kthLargest (v (s₂ + 1)) lastK := by
      intro z
      rw [hmin_next s₁, hmin_next s₂, hv_decomp s₁, hv_decomp s₂, hu_eq]
      dsimp only
      simp only [add_tsub_add_eq_tsub_left]
    apply Prod.ext
    · funext z
      exact Fin.ext (hrel_next z)
    · exact hb_next
  obtain ⟨t₁, t₂, hne, hst_eq⟩ := Finite.exists_ne_map_eq_of_infinite state
  have hex_lt : ∃ M₀ p, 0 < p ∧ state (M₀ + p) = state M₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨t₁, t₂ - t₁, by omega, by rw [show t₁ + (t₂ - t₁) = t₂ by omega]; exact hst_eq.symm⟩
    · exact ⟨t₂, t₁ - t₂, by omega, by rw [show t₂ + (t₁ - t₂) = t₁ by omega]; exact hst_eq⟩
  obtain ⟨M₀, p, hp, hbase⟩ := hex_lt
  have hper_state : ∀ d, state (M₀ + d + p) = state (M₀ + d) := by
    intro d
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
        rw [show M₀ + (d + 1) + p = (M₀ + d + p) + 1 by omega,
            show M₀ + (d + 1) = (M₀ + d) + 1 by omega]
        exact hdet _ _ ih
  refine ⟨p, M₀, hp, ?_⟩
  intro m hm
  have hst := hper_state (m - M₀)
  have h1 : M₀ + (m - M₀) + p = m + p := by omega
  have h2 : M₀ + (m - M₀) = m := by omega
  rw [h1, h2] at hst
  exact congrArg (fun st : State => st.2.val) hst

end IMO2024P3

/--
Let $a_1, a_2, a_3, \dots$ be an infinite sequence of positive integers, and let $N$ be a positive integer. Suppose that, for each $n > N$, $a_n$ is equal to the number of times $a_{n-1}$ appears in the list $a_1, a_2, \dots, a_{n-1}$. Prove that at least one of the sequence $a_1, a_3, a_5, \dots$ and $a_2, a_4, a_6, \dots$ is eventually periodic. (An infinite sequence $b_1, b_2, b_3, \dots$ is eventually periodic if there exist positive integers $p$ and $M$ such that $b_{m+p} = b_m$ for all $m \ge M$.)
-/
theorem imo_2024_p3 {a : ℕ → ℕ} {N : ℕ} (h : Condition a N) :
    EventuallyPeriodic (fun i ↦ a (2 * i)) ∨ EventuallyPeriodic (fun i ↦ a (2 * i + 1)) := by
  classical
  open IMO2024P3 in
  let M : ℕ := max N ((Finset.range (N + 1)).sup a)
  have hNM : N ≤ M := le_max_left _ _
  have hinit : ∀ i ≤ N, a i ≤ M := by
    intro i hi
    exact le_trans (Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le (h.1 0) (hinit 0 (Nat.zero_le N))
  have hcnt_gt : ∀ n k, M < k → cnt a n k ≤ M := cnt_le_M_of_gt h M hNM hinit
  let S : Finset ℕ := (Finset.Icc 1 M).filter (fun x => ∀ B, ∃ n, B ≤ cnt a n x)
  have hS_ne : S.Nonempty := by
    by_contra hS_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hS_emp
    have hfin : ∀ x ∈ Finset.Icc 1 M, ∃ B, ∀ n, cnt a n x ≤ B := by
      intro x hx
      have hx_not : x ∉ S := by rw [hS_emp]; simp
      simp only [S, Finset.mem_filter, hx, true_and, not_forall, not_exists, not_le] at hx_not
      obtain ⟨B, hB⟩ := hx_not
      exact ⟨B, fun n => le_of_lt (hB n)⟩
    choose bf hbf using hfin
    let B : ℕ := max M ((Finset.Icc 1 M).attach.sup (fun x => bf x.1 x.2))
    have hB_pos : 0 < B := lt_of_lt_of_le hM_pos (le_max_left _ _)
    have hall_le : ∀ x n, cnt a n x ≤ B := by
      intro x n
      by_cases hx0 : x = 0
      · subst hx0
        have hemp : Finset.filter (fun i => a i = 0) (Finset.range n) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          have := h.1 i
          omega
        simp [cnt, hemp]
      · by_cases hxM : x ≤ M
        · have hxIcc : x ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, hxM⟩
          have h1 := hbf x hxIcc n
          have h2 : bf x hxIcc ≤ (Finset.Icc 1 M).attach.sup (fun y => bf y.1 y.2) :=
            Finset.le_sup (f := fun y : {y // y ∈ Finset.Icc 1 M} => bf y.1 y.2)
              (Finset.mem_attach _ ⟨x, hxIcc⟩)
          exact le_trans h1 (le_trans h2 (le_max_right _ _))
        · exact le_trans (hcnt_gt n x (by omega)) (le_max_left _ _)
    let n_big : ℕ := N + 1 + B * (B + 1)
    let T : Finset ℕ := Finset.Ico (N + 1) n_big
    have hTmaps : ∀ i ∈ T, a i ∈ Finset.Icc 1 B := by
      intro i hi
      simp only [T, Finset.mem_Ico] at hi
      simp only [Finset.mem_Icc]
      refine ⟨h.1 i, ?_⟩
      rw [h.2 i (by omega)]
      exact hall_le (a (i - 1)) i
    have hTcard : T.card = B * (B + 1) := by
      simp [T, n_big]
    have hsum : T.card ≤ B * B := by
      rw [Finset.card_eq_sum_card_fiberwise hTmaps]
      calc
        ∑ x ∈ Finset.Icc 1 B, #{i ∈ T | a i = x}
            ≤ ∑ x ∈ Finset.Icc 1 B, cnt a n_big x := by
              apply Finset.sum_le_sum
              intro x _
              apply Finset.card_le_card
              intro i hi
              simp only [T, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
              exact ⟨hi.1.2, hi.2⟩
        _ ≤ ∑ _x ∈ Finset.Icc 1 B, B := Finset.sum_le_sum fun x _ => hall_le x n_big
        _ = B * B := by simp
    nlinarith
  have hfin_notS : ∀ x ∈ Finset.Icc 1 M \ S, ∃ B, ∀ n, cnt a n x ≤ B := by
    intro x hx
    simp only [Finset.mem_sdiff, S, Finset.mem_filter] at hx
    have hnot : ¬ (∀ B, ∃ n, B ≤ cnt a n x) := fun h' => hx.2 ⟨hx.1, h'⟩
    push_neg at hnot
    obtain ⟨B, hB⟩ := hnot
    exact ⟨B, fun n => le_of_lt (hB n)⟩
  choose bf_notS hbf_notS using hfin_notS
  let K : ℕ := max M ((Finset.Icc 1 M \ S).attach.sup (fun x => bf_notS x.1 x.2))
  have hMK : M ≤ K := le_max_left _ _
  have hnotS_le_K : ∀ x, x ∉ S → ∀ n, cnt a n x ≤ K := by
    intro x hx n
    by_cases hx0 : x = 0
    · subst hx0
      have hemp : Finset.filter (fun i => a i = 0) (Finset.range n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; have := h.1 i; omega
      simp [cnt, hemp]
    · by_cases hxM : x ≤ M
      · have hxmem : x ∈ Finset.Icc 1 M \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hxM⟩, hx⟩
        have h1 := hbf_notS x hxmem n
        have h2 : bf_notS x hxmem ≤
            (Finset.Icc 1 M \ S).attach.sup (fun y => bf_notS y.1 y.2) :=
          Finset.le_sup (f := fun y : {y // y ∈ Finset.Icc 1 M \ S} => bf_notS y.1 y.2)
            (Finset.mem_attach _ ⟨x, hxmem⟩)
        exact le_trans h1 (le_trans h2 (le_max_right _ _))
      · exact le_trans (hcnt_gt n x (by omega)) hMK
  have hex_after : ∀ x ∈ Finset.Icc 1 K \ S, ∃ m, ∀ n ≥ m, a n ≠ x := by
    intro x hx
    exact exists_forall_ne_of_cnt_le (hnotS_le_K x (Finset.mem_sdiff.mp hx).2)
  choose m_after hm_after using hex_after
  let N₁ : ℕ := max (N + 1) ((Finset.Icc 1 K \ S).attach.sup (fun x => m_after x.1 x.2))
  have hN₁_gt : N < N₁ := by have : N + 1 ≤ N₁ := le_max_left _ _; omega
  have hleK_iff : ∀ n ≥ N₁, a n ≤ K ↔ a n ∈ S := by
    intro n hn
    constructor
    · intro hle
      by_contra hnot
      have hmem : a n ∈ Finset.Icc 1 K \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨h.1 n, hle⟩, hnot⟩
      have hm_le : m_after (a n) hmem ≤ N₁ :=
        le_trans (Finset.le_sup (f := fun y : {y // y ∈ Finset.Icc 1 K \ S} => m_after y.1 y.2)
          (Finset.mem_attach _ ⟨a n, hmem⟩)) (le_max_right _ _)
      exact hm_after (a n) hmem n (le_trans hm_le hn) rfl
    · intro hin
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hin).1
      omega
  have hex_big : ∀ x ∈ S, ∃ m, K + 1 ≤ cnt a m x := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2 (K + 1)
  choose m_big hm_big using hex_big
  let N₂ : ℕ := max N₁ (S.attach.sup (fun x => m_big x.1 x.2))
  have hN₁N₂ : N₁ ≤ N₂ := le_max_left _ _
  have hS_cnt_gt : ∀ x ∈ S, ∀ n ≥ N₂, K < cnt a n x := by
    intro x hx n hn
    have hm_le : m_big x hx ≤ N₂ :=
      le_trans (Finset.le_sup (f := fun y : {y // y ∈ S} => m_big y.1 y.2)
        (Finset.mem_attach _ ⟨x, hx⟩)) (le_max_right _ _)
    have h1 := hm_big x hx
    have h2 := cnt_mono a x (le_trans hm_le hn)
    omega
  have halt_SB : ∀ n ≥ N₂, a n ∈ S → K < a (n + 1) := by
    intro n hn haS
    rw [h.2 (n + 1) (by omega)]
    simpa using hS_cnt_gt (a n) haS (n + 1) (by omega)
  have halt_BS : ∀ n ≥ N₂, K < a n → a (n + 1) ∈ S := by
    intro n hn haK
    rw [← hleK_iff (n + 1) (by omega), h.2 (n + 1) (by omega)]
    exact le_trans (hcnt_gt (n + 1) (a n) (by omega)) hMK
  have hex_N₀ : ∃ N₀ ≥ N₂, a N₀ ∈ S := by
    by_cases hS0 : a N₂ ∈ S
    · exact ⟨N₂, le_rfl, hS0⟩
    · have hK0 : K < a N₂ := by
        have := (hleK_iff N₂ hN₁N₂).not.mpr hS0
        omega
      exact ⟨N₂ + 1, by omega, halt_BS N₂ le_rfl hK0⟩
  obtain ⟨N₀, hN₀_ge, hN₀_S⟩ := hex_N₀
  have halt : ∀ t, a (N₀ + 2 * t) ∈ S ∧ K < a (N₀ + 2 * t + 1) := by
    intro t
    induction t with
    | zero =>
        refine ⟨by simpa using hN₀_S, ?_⟩
        simpa using halt_SB N₀ hN₀_ge hN₀_S
    | succ t ih =>
        have hS_next : a (N₀ + 2 * (t + 1)) ∈ S := by
          rw [show N₀ + 2 * (t + 1) = (N₀ + 2 * t + 1) + 1 by omega]
          exact halt_BS (N₀ + 2 * t + 1) (by omega) ih.2
        refine ⟨hS_next, ?_⟩
        exact halt_SB (N₀ + 2 * (t + 1)) (by omega) hS_next
  let b : ℕ → ℕ := fun t => a (N₀ + 2 * t)
  have hb_step_S : ∀ t,
      b (t + 1) = #{x ∈ S | cnt a (N₀ + 2 * t + 1) (b t) ≤ cnt a (N₀ + 2 * t + 1) x} := by
    intro t
    let n := N₀ + 2 * t + 1
    have han_eq : a n = cnt a n (b t) := by
      have h2 := h.2 n (by omega)
      simpa [n, b] using h2
    have han_gt : M < a n := by
      dsimp only [n]
      have := (halt t).2
      omega
    have hbn1 : b (t + 1) = cnt a (n + 1) (a n) := by
      have h2 := h.2 (n + 1) (by omega)
      simpa [n, b, show N₀ + 2 * (t + 1) = n + 1 by omega] using h2
    rw [hbn1, cnt_eq_card_ge h M hNM hinit (n := n) (by omega) han_gt, han_eq]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, hge⟩
      have hxS : x ∈ S := by
        by_contra hnot
        have hle := hnotS_le_K x hnot n
        have hgt : K < cnt a n (b t) := hS_cnt_gt (b t) (halt t).1 n (by omega)
        omega
      exact ⟨hxS, hge⟩
    · rintro ⟨hxS, hge⟩
      have hpos : 0 < cnt a n x := by
        have := hS_cnt_gt x hxS n (by omega)
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨⟨i, hi.1, hi.2⟩, hge⟩
  let L : ℕ := S.card
  have hL_pos : 0 < L := Finset.card_pos.mpr hS_ne
  have hb_inf_S : ∀ x ∈ S, ∀ T : ℕ, ∃ t ≥ T, b t = x := by
    intro x hxS T
    have hunb : ∀ B, ∃ n, B ≤ cnt a n x := (Finset.mem_filter.mp hxS).2
    obtain ⟨n, hn_ge, hnx⟩ := exists_mem_ge_of_unbounded hunb (N₀ + 2 * T)
    have hpar : (n - N₀) % 2 = 0 := by
      by_contra hodd
      have h1 : n = N₀ + 2 * ((n - N₀) / 2) + 1 := by omega
      have hgt : K < a n := by rw [h1]; exact (halt ((n - N₀) / 2)).2
      have hle : x ≤ K := by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hxS).1; omega
      omega
    refine ⟨(n - N₀) / 2, by omega, ?_⟩
    dsimp [b]
    rw [show N₀ + 2 * ((n - N₀) / 2) = n by omega]
    exact hnx
  have hS_eq : S = Finset.Icc 1 L := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hxS
      obtain ⟨t, ht_ge, htx⟩ := hb_inf_S x hxS 1
      have hbt : b t = #{y ∈ S | cnt a (N₀ + 2 * (t - 1) + 1) (b (t - 1)) ≤
          cnt a (N₀ + 2 * (t - 1) + 1) y} := by
        have := hb_step_S (t - 1)
        rwa [show t - 1 + 1 = t by omega] at this
      rw [← htx]
      refine Finset.mem_Icc.mpr ⟨h.1 (N₀ + 2 * t), ?_⟩
      rw [hbt]
      exact Finset.card_filter_le _ _
    · simp [L]
  have hb_mem_Icc : ∀ t, 1 ≤ b t ∧ b t ≤ L := by
    intro t
    have hmem : b t ∈ Finset.Icc 1 L := hS_eq ▸ (halt t).1
    exact Finset.mem_Icc.mp hmem
  let b' : ℕ → Fin L := fun t => ⟨b t - 1, by have := hb_mem_Icc t; omega⟩
  let v : ℕ → Fin L → ℕ := fun t z => cnt a (N₀ + 2 * t + 1) (z.val + 1)
  have hb'_val : ∀ t, (b' t).val + 1 = b t := by
    intro t; dsimp [b']; have := hb_mem_Icc t; omega
  have hb'_step : ∀ t, (b' (t + 1)).val + 1 = #{z : Fin L | v t (b' t) ≤ v t z} := by
    intro t
    rw [hb'_val (t + 1), hb_step_S t]
    refine Finset.card_bij (fun x _ => ⟨x - 1, by
        have hx : x ∈ Finset.Icc 1 L := hS_eq ▸ (Finset.mem_filter.mp ‹_›).1
        have := Finset.mem_Icc.mp hx; omega⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxIcc := Finset.mem_Icc.mp (hS_eq ▸ hx.1)
      simpa [v, hb'_val t, show x - 1 + 1 = x by omega] using hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := Finset.mem_Icc.mp (hS_eq ▸ (Finset.mem_filter.mp hx₁).1)
      have h2 := Finset.mem_Icc.mp (hS_eq ▸ (Finset.mem_filter.mp hx₂).1)
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z.val + 1, ?_, by ext; simp⟩
      simp only [Finset.mem_filter]
      refine ⟨hS_eq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simpa [v, hb'_val t] using hz
  have hv_step : ∀ t (z : Fin L), v (t + 1) z = v t z + if z = b' (t + 1) then 1 else 0 := by
    intro t z
    dsimp only [v]
    rw [show N₀ + 2 * (t + 1) + 1 = (N₀ + 2 * t + 1) + 2 by omega]
    rw [cnt_succ, cnt_succ]
    have hne1 : a (N₀ + 2 * t + 1) ≠ z.val + 1 := by
      have hgt : K < a (N₀ + 2 * t + 1) := (halt t).2
      have hzS : z.val + 1 ∈ S := hS_eq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hzM := Finset.mem_Icc.mp (Finset.mem_filter.mp hzS).1
      omega
    have heq2 : (a (N₀ + 2 * t + 1 + 1) = z.val + 1) ↔ z = b' (t + 1) := by
      have hbt1 : a (N₀ + 2 * t + 1 + 1) = (b' (t + 1)).val + 1 := by
        rw [hb'_val (t + 1)]
        dsimp [b]
        rfl
      rw [hbt1]
      constructor
      · intro h; exact Fin.ext (by omega)
      · intro h; rw [h]
    simp [hne1, heq2]
  have hb'_inf : ∀ z : Fin L, ∀ T : ℕ, ∃ t ≥ T, b' t = z := by
    intro z T
    have hzS : z.val + 1 ∈ S := hS_eq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨t, ht_ge, htz⟩ := hb_inf_S (z.val + 1) hzS T
    refine ⟨t, ht_ge, ?_⟩
    apply Fin.ext
    have := hb'_val t
    omega
  obtain ⟨p, M₀, hp, hper⟩ := dynamical_periodic hL_pos b' v hb'_step hv_step hb'_inf
  have hper_b : ∀ t, M₀ ≤ t → b (t + p) = b t := by
    intro t ht
    have h1 : (b' (t + p)).val = (b' t).val := hper t ht
    have h2 := hb'_val (t + p)
    have h3 := hb'_val t
    omega
  rcases Nat.even_or_odd N₀ with ⟨q, hq⟩ | ⟨q, hq⟩
  · left
    refine ⟨p, q + M₀, hp, ?_⟩
    intro m hm
    dsimp only
    have h1 : 2 * (m + p) = N₀ + 2 * ((m - q) + p) := by omega
    have h2 : 2 * m = N₀ + 2 * (m - q) := by omega
    rw [h1, h2]
    exact hper_b (m - q) (by omega)
  · right
    refine ⟨p, q + M₀, hp, ?_⟩
    intro m hm
    dsimp only
    have h1 : 2 * (m + p) + 1 = N₀ + 2 * ((m - q) + p) := by omega
    have h2 : 2 * m + 1 = N₀ + 2 * (m - q) := by omega
    rw [h1, h2]
    exact hper_b (m - q) (by omega)
