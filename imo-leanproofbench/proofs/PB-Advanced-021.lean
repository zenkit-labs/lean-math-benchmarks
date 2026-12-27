import Mathlib

/-- The property that a sequence `c` of positive integers satisfies the recursive rule
starting from index `N + 1`. Indices start at 1. -/
def SatisfiesRule (c : ℕ → ℕ) (N : ℕ) : Prop :=
  (N > 0) ∧
  -- (1) All chosen numbers are positive integers (for i ≥ 1).
  (∀ i : ℕ, i > 0 → c i > 0) ∧
  -- (2) For m > N, the rule applies.
  (∀ m : ℕ, m > N →
    -- The set of indices {k | 1 ≤ k ≤ m - 2} is Finset.Icc 1 (m - 2)
    c m = 1 + Finset.card (
      (Finset.Icc 1 (m - 2)).filter (fun k => c k = c (m - 1)))
    )

variable (c : ℕ → ℕ)

/-- The sequence of numbers chosen by the boys (at odd positions 1, 3, 5, ...). -/
def boys_sequence : ℕ → ℕ :=
  fun i => c (2 * i - 1)

/-- The sequence of numbers chosen by the girls (at even positions 2, 4, 6, ...). -/
def girls_sequence : ℕ → ℕ :=
  fun i => c (2 * i)

/-- A sequence `a : ℕ → ℕ` is eventually periodic. We require the starting index M and period P to be positive. -/
def IsEventuallyPeriodic (a : ℕ → ℕ) : Prop :=
  -- M is the index after which periodicity starts, P is the period.
  ∃ M P : ℕ, M > 0 ∧ P > 0 ∧ ∀ n : ℕ, n ≥ M → a n = a (n + P)

namespace PB021

private def cnt (c : ℕ → ℕ) (m x : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun k => c k = x)).card

private lemma cnt_zero (c : ℕ → ℕ) (x : ℕ) : cnt c 0 x = 0 := by
  simp [cnt]

private lemma cnt_succ (c : ℕ → ℕ) (m x : ℕ) :
    cnt c (m + 1) x = cnt c m x + if c (m + 1) = x then 1 else 0 := by
  unfold cnt
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [hnotmem]
  · simp

private lemma cnt_mono {c : ℕ → ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : ℕ) :
    cnt c m₁ x ≤ cnt c m₂ x := by
  unfold cnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

private lemma cnt_le_self (c : ℕ → ℕ) (m x : ℕ) : cnt c m x ≤ m := by
  unfold cnt
  calc ((Finset.Icc 1 m).filter (fun k => c k = x)).card
      ≤ (Finset.Icc 1 m).card := Finset.card_filter_le _ _
    _ = m := by simp

private lemma cnt_strict_of_eq {c : ℕ → ℕ} {m₁ m₂ x : ℕ}
    (hm : m₁ < m₂) (h2 : c m₂ = x) : cnt c m₁ x < cnt c m₂ x := by
  obtain ⟨k, rfl⟩ : ∃ k, m₂ = k + 1 := ⟨m₂ - 1, by omega⟩
  have hle : cnt c m₁ x ≤ cnt c k x := cnt_mono (by omega) x
  rw [cnt_succ, if_pos h2]
  omega

private lemma succ_eq_cnt {c : ℕ → ℕ} {N : ℕ} (h : SatisfiesRule c N) {m : ℕ} (hm : m ≥ N) :
    c (m + 1) = cnt c m (c m) := by
  obtain ⟨hN, _, hrule⟩ := h
  have hstep := hrule (m + 1) (by omega)
  have hfilt : (Finset.Icc 1 m).filter (fun k => c k = c m) =
      insert m ((Finset.Icc 1 (m - 1)).filter (fun k => c k = c m)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hk1, hkm⟩, hkc⟩
      by_cases hkm1 : k ≤ m - 1
      · right; exact ⟨⟨hk1, hkm1⟩, hkc⟩
      · left; omega
    · rintro (rfl | ⟨⟨hk1, hk2⟩, hkc⟩)
      · exact ⟨⟨by omega, le_rfl⟩, rfl⟩
      · exact ⟨⟨hk1, by omega⟩, hkc⟩
  have hnotmem : m ∉ (Finset.Icc 1 (m - 1)).filter (fun k => c k = c m) := by
    simp; omega
  unfold cnt
  rw [hfilt, Finset.card_insert_of_notMem hnotmem]
  have hsub : m + 1 - 2 = m - 1 := by omega
  have hsub1 : m + 1 - 1 = m := by omega
  rw [hsub, hsub1] at hstep
  omega

private lemma cnt_le_V0 {c : ℕ → ℕ} {N V0 : ℕ} (h : SatisfiesRule c N)
    (_hNV : N ≤ V0) (hcV : ∀ i ∈ Finset.Icc 1 N, c i ≤ V0) :
    ∀ m, ∀ v > V0, cnt c m v ≤ V0 := by
  intro m
  induction m with
  | zero =>
    intro v _; rw [cnt_zero]; omega
  | succ m ih =>
    intro v hv
    by_cases hmN : m + 1 ≤ N
    · have hempty : (Finset.Icc 1 (m + 1)).filter (fun k => c k = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk
        have hkN : k ∈ Finset.Icc 1 N := by
          simp only [Finset.mem_Icc] at hk ⊢; omega
        have := hcV k hkN
        omega
      unfold cnt; rw [hempty]; simp
    · push_neg at hmN
      set A := (Finset.Icc 1 (m + 1)).filter (fun k => c k = v)
      have hmaps : ∀ k ∈ A, c (k - 1) ∈ Finset.Icc 1 V0 := by
        intro k hk
        simp only [A, Finset.mem_filter, Finset.mem_Icc] at hk
        have hkN : k > N := by
          by_contra hle; push_neg at hle
          have := hcV k (Finset.mem_Icc.mpr ⟨hk.1.1, hle⟩)
          omega
        have hkm : k - 1 ≥ N := by omega
        have hck : c k = cnt c (k - 1) (c (k - 1)) := by
          have := succ_eq_cnt h hkm
          rwa [Nat.sub_add_cancel (by omega)] at this
        have hvle : v ≤ cnt c m (c (k - 1)) := by
          calc v = cnt c (k - 1) (c (k - 1)) := by omega
            _ ≤ cnt c m (c (k - 1)) := cnt_mono (by omega) _
        have hcle : c (k - 1) ≤ V0 := by
          by_contra hgt; push_neg at hgt
          have := ih (c (k - 1)) hgt
          omega
        have hcpos : 1 ≤ c (k - 1) := by
          have := h.2.1 (k - 1) (by have := h.1; omega)
          omega
        exact Finset.mem_Icc.mpr ⟨hcpos, hcle⟩
      have hinj : Set.InjOn (fun k => c (k - 1)) A := by
        intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
        dsimp only at heq
        have hk₁N : k₁ > N := by
          by_contra hle; push_neg at hle
          have := hcV k₁ (Finset.mem_Icc.mpr ⟨hk₁.1.1, hle⟩); omega
        have hk₂N : k₂ > N := by
          by_contra hle; push_neg at hle
          have := hcV k₂ (Finset.mem_Icc.mpr ⟨hk₂.1.1, hle⟩); omega
        have h1 : c k₁ = cnt c (k₁ - 1) (c (k₁ - 1)) := by
          have := succ_eq_cnt h (m := k₁ - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at this
        have h2 : c k₂ = cnt c (k₂ - 1) (c (k₂ - 1)) := by
          have := succ_eq_cnt h (m := k₂ - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at this
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hstr := cnt_strict_of_eq (c := c) (m₁ := k₁ - 1) (m₂ := k₂ - 1) (x := c (k₁ - 1))
            (by have := h.1; omega) heq.symm
          rw [← heq] at h2
          omega
        · have hstr := cnt_strict_of_eq (c := c) (m₁ := k₂ - 1) (m₂ := k₁ - 1) (x := c (k₂ - 1))
            (by have := h.1; omega) heq
          rw [heq] at h1
          omega
      have hcard := Finset.card_le_card_of_injOn (fun k => c (k - 1))
        (fun k hk => Finset.mem_coe.mpr (hmaps k (Finset.mem_coe.mp hk))) hinj
      have hIcc : (Finset.Icc 1 V0).card = V0 := by simp
      change A.card ≤ V0
      omega

private lemma cnt_large_eq_card {c : ℕ → ℕ} {N V0 : ℕ} (h : SatisfiesRule c N)
    (hNV : N ≤ V0) (hcV : ∀ i ∈ Finset.Icc 1 N, c i ≤ V0)
    {m v : ℕ} (_hm : m ≥ N) (hv : v > V0) :
    cnt c (m + 1) v = ((Finset.Icc 1 V0).filter (fun x => v ≤ cnt c m x)).card := by
  set A := (Finset.Icc 1 (m + 1)).filter (fun k => c k = v)
  set B := (Finset.Icc 1 V0).filter (fun x => v ≤ cnt c m x)
  unfold cnt
  apply Finset.card_bij (fun k _ => c (k - 1))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hkN : k > N := by
      by_contra hle; push_neg at hle
      have := hcV k (Finset.mem_Icc.mpr ⟨hk.1.1, hle⟩); omega
    have hck : c k = cnt c (k - 1) (c (k - 1)) := by
      have := succ_eq_cnt h (m := k - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hvle : v ≤ cnt c m (c (k - 1)) := by
      calc v = cnt c (k - 1) (c (k - 1)) := by omega
        _ ≤ cnt c m (c (k - 1)) := cnt_mono (by omega) _
    have hcle : c (k - 1) ≤ V0 := by
      by_contra hgt; push_neg at hgt
      have := cnt_le_V0 h hNV hcV m (c (k - 1)) hgt
      omega
    have hcpos : 1 ≤ c (k - 1) := by
      have := h.2.1 (k - 1) (by have := h.1; omega); omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcpos, hcle⟩, hvle⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hk₁N : k₁ > N := by
      by_contra hle; push_neg at hle
      have := hcV k₁ (Finset.mem_Icc.mpr ⟨hk₁.1.1, hle⟩); omega
    have hk₂N : k₂ > N := by
      by_contra hle; push_neg at hle
      have := hcV k₂ (Finset.mem_Icc.mpr ⟨hk₂.1.1, hle⟩); omega
    have h1 : c k₁ = cnt c (k₁ - 1) (c (k₁ - 1)) := by
      have := succ_eq_cnt h (m := k₁ - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    have h2 : c k₂ = cnt c (k₂ - 1) (c (k₂ - 1)) := by
      have := succ_eq_cnt h (m := k₂ - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hstr := cnt_strict_of_eq (c := c) (m₁ := k₁ - 1) (m₂ := k₂ - 1) (x := c (k₁ - 1))
        (by have := h.1; omega) heq.symm
      rw [← heq] at h2; omega
    · have hstr := cnt_strict_of_eq (c := c) (m₁ := k₂ - 1) (m₂ := k₁ - 1) (x := c (k₂ - 1))
        (by have := h.1; omega) heq
      rw [heq] at h1; omega
  · intro x hx
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at hx
    classical
    have hex : ∃ t, v ≤ cnt c t x := ⟨m, hx.2⟩
    let t := Nat.find hex
    have ht_spec : v ≤ cnt c t x := Nat.find_spec hex
    have ht_le : t ≤ m := Nat.find_min' hex hx.2
    have hcntN : cnt c N x < v := by
      have := cnt_le_self c N x; omega
    have ht_gt : N < t := by
      by_contra hle; push_neg at hle
      have := cnt_mono (c := c) hle x
      omega
    have ht_prev : cnt c (t - 1) x < v := by
      have := Nat.find_min hex (m := t - 1) (by have := h.1; omega)
      omega
    have hsucc : cnt c t x = cnt c (t - 1) x + if c t = x then 1 else 0 := by
      have := cnt_succ c (t - 1) x
      rwa [Nat.sub_add_cancel (by have := h.1; omega)] at this
    have hct : c t = x := by
      by_contra hne
      rw [if_neg hne] at hsucc
      omega
    have hcnt_eq : cnt c t x = v := by
      rw [if_pos hct] at hsucc
      omega
    refine ⟨t + 1, ?_, by simp [hct]⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [succ_eq_cnt h (by omega), hct, hcnt_eq]

-- Discrete rank-increment system on {1, ..., K}
private def rankCount (K : ℕ) (u : ℕ → ℕ → ℕ) (t L : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (fun z => L ≤ u t z)).card

private def ord (K : ℕ) (u : ℕ → ℕ → ℕ) (t j : ℕ) : ℕ :=
  ((Finset.Icc 1 ((Finset.Icc 1 K).sup (u t))).filter (fun L => j ≤ rankCount K u t L)).card

private lemma rankCount_anti (K : ℕ) (u : ℕ → ℕ → ℕ) (t : ℕ) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    rankCount K u t L₂ ≤ rankCount K u t L₁ := by
  unfold rankCount
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, le_trans h hz.2⟩

private lemma rankCount_zero (K : ℕ) (u : ℕ → ℕ → ℕ) (t : ℕ) :
    rankCount K u t 0 = K := by
  unfold rankCount
  simp

private lemma rankCount_eq_zero_of_gt_sup (K : ℕ) (u : ℕ → ℕ → ℕ) (t L : ℕ)
    (hL : (Finset.Icc 1 K).sup (u t) < L) : rankCount K u t L = 0 := by
  unfold rankCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z hz
  have hle : u t z ≤ (Finset.Icc 1 K).sup (u t) := Finset.le_sup hz
  omega

private lemma le_rankCount_iff_le_ord {K : ℕ} {u : ℕ → ℕ → ℕ} {t j : ℕ}
    (hj1 : 1 ≤ j) (hjK : j ≤ K) (L : ℕ) :
    j ≤ rankCount K u t L ↔ L ≤ ord K u t j := by
  set M := (Finset.Icc 1 K).sup (u t)
  set X := (Finset.Icc 1 M).filter (fun L => j ≤ rankCount K u t L)
  have hX_down : ∀ a b, 1 ≤ a → a ≤ b → b ∈ X → a ∈ X := by
    intro a b ha hab hb
    simp only [X, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    exact ⟨⟨ha, le_trans hab hb.1.2⟩, le_trans hb.2 (rankCount_anti K u t hab)⟩
  have hX_eq : X = Finset.Icc 1 X.card := by
    by_cases hne : X.Nonempty
    · let m := X.max' hne
      have hm_mem : m ∈ X := Finset.max'_mem X hne
      have hX_Icc : X = Finset.Icc 1 m := by
        ext a
        constructor
        · intro ha
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
          exact Finset.mem_Icc.mpr ⟨ha1, Finset.le_max' X a ha⟩
        · intro ha
          rw [Finset.mem_Icc] at ha
          exact hX_down a m ha.1 ha.2 hm_mem
      have hcard : X.card = m := by rw [hX_Icc]; simp
      rw [hcard, hX_Icc]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
  by_cases hL0 : L = 0
  · subst hL0
    simp [rankCount_zero, hjK]
  · have hL1 : 1 ≤ L := by omega
    have hmem : L ∈ X ↔ j ≤ rankCount K u t L := by
      simp only [X, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨⟨hL1, ?_⟩, h⟩
        by_contra hgt; push_neg at hgt
        have := rankCount_eq_zero_of_gt_sup K u t L hgt
        omega
    rw [← hmem, hX_eq, Finset.mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨hL1, h⟩⟩

private lemma ord_anti_j {K : ℕ} {u : ℕ → ℕ → ℕ} {t i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ K) :
    ord K u t j ≤ ord K u t i := by
  rw [← le_rankCount_iff_le_ord hi (le_trans hij hj)]
  have h := (le_rankCount_iff_le_ord (le_trans hi hij) hj (ord K u t j)).mpr le_rfl
  omega

private lemma u_le_ord_one {K : ℕ} {u : ℕ → ℕ → ℕ} (hK : 1 ≤ K) (t : ℕ)
    {z : ℕ} (hz : z ∈ Finset.Icc 1 K) : u t z ≤ ord K u t 1 := by
  by_contra hgt; push_neg at hgt
  have h1 : 1 ≤ rankCount K u t (ord K u t 1 + 1) := by
    unfold rankCount
    have hmem : z ∈ (Finset.Icc 1 K).filter (fun z => ord K u t 1 + 1 ≤ u t z) :=
      Finset.mem_filter.mpr ⟨hz, by omega⟩
    exact Finset.card_pos.mpr ⟨z, hmem⟩
  have h2 := (le_rankCount_iff_le_ord le_rfl hK (ord K u t 1 + 1)).mp h1
  omega

private lemma ord_K_le_u {K : ℕ} {u : ℕ → ℕ → ℕ} (hK : 1 ≤ K) (t : ℕ)
    {z : ℕ} (hz : z ∈ Finset.Icc 1 K) : ord K u t K ≤ u t z := by
  have hcard : K ≤ rankCount K u t (ord K u t K) :=
    (le_rankCount_iff_le_ord hK le_rfl (ord K u t K)).mpr le_rfl
  have hsub : (Finset.Icc 1 K).filter (fun w => ord K u t K ≤ u t w) ⊆ Finset.Icc 1 K :=
    Finset.filter_subset _ _
  have heq : (Finset.Icc 1 K).filter (fun w => ord K u t K ≤ u t w) = Finset.Icc 1 K :=
    Finset.eq_of_subset_of_card_le hsub (by unfold rankCount at hcard; simp; omega)
  have hmem : z ∈ (Finset.Icc 1 K).filter (fun w => ord K u t K ≤ u t w) := by
    rw [heq]; exact hz
  exact (Finset.mem_filter.mp hmem).2

private lemma discrete_system_periodic {K : ℕ} (hK : 1 ≤ K)
    (a : ℕ → ℕ) (u : ℕ → ℕ → ℕ)
    (ha_mem : ∀ t, a t ∈ Finset.Icc 1 K)
    (hu_step : ∀ t, ∀ z ∈ Finset.Icc 1 K, u (t + 1) z = u t z + if a t = z then 1 else 0)
    (ha_step : ∀ t, a (t + 1) = rankCount K u (t + 1) (u (t + 1) (a t)))
    (ha_inf : ∀ z ∈ Finset.Icc 1 K, ∀ T, ∃ t ≥ T, a t = z) :
    ∃ T P : ℕ, P > 0 ∧ ∀ t ≥ T, a t = a (t + P) := by
  -- 1. Step behavior of rankCount
  have hrc_step : ∀ t L, rankCount K u (t + 1) L =
      rankCount K u t L + if L = u (t + 1) (a t) then 1 else 0 := by
    intro t L
    unfold rankCount
    have hsplit : ∀ (S : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
        (∀ x ∈ S, x ≠ a t → (P x ↔ Q x)) →
        a t ∈ S →
        (S.filter P).card + (if Q (a t) then 1 else 0) =
        (S.filter Q).card + (if P (a t) then 1 else 0) := by
      intro S P Q _ _ hiff hmem
      have h1 : (S.filter P).card = ((S.erase (a t)).filter P).card + if P (a t) then 1 else 0 := by
        rw [Finset.filter_erase]
        by_cases hp : P (a t)
        · rw [if_pos hp, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hmem, hp⟩)]
        · rw [if_neg hp, Finset.erase_eq_of_notMem (by simp [hp]), add_zero]
      have h2 : (S.filter Q).card = ((S.erase (a t)).filter Q).card + if Q (a t) then 1 else 0 := by
        rw [Finset.filter_erase]
        by_cases hq : Q (a t)
        · rw [if_pos hq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hmem, hq⟩)]
        · rw [if_neg hq, Finset.erase_eq_of_notMem (by simp [hq]), add_zero]
      have heq : (S.erase (a t)).filter P = (S.erase (a t)).filter Q := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hne, hx⟩, hp⟩; exact ⟨⟨hne, hx⟩, (hiff x hx hne).mp hp⟩
        · rintro ⟨⟨hne, hx⟩, hq⟩; exact ⟨⟨hne, hx⟩, (hiff x hx hne).mpr hq⟩
      rw [h1, h2, heq]; omega
    have hsp := hsplit (Finset.Icc 1 K) (fun z => L ≤ u (t + 1) z) (fun z => L ≤ u t z)
      (by intro z hz hne; dsimp only; rw [hu_step t z hz, if_neg (Ne.symm hne), add_zero]) (ha_mem t)
    have hua : u (t + 1) (a t) = u t (a t) + 1 := by
      rw [hu_step t (a t) (ha_mem t), if_pos rfl]
    split_ifs at hsp ⊢ <;> omega

  have hrc_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → ∀ L, rankCount K u t₁ L ≤ rankCount K u t₂ L := by
    intro t₁ t₂ h L
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => rw [hrc_step m L]; omega

  have hord_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → ∀ {j}, 1 ≤ j → j ≤ K → ord K u t₁ j ≤ ord K u t₂ j := by
    intro t₁ t₂ h j hj1 hjK
    rw [← le_rankCount_iff_le_ord hj1 hjK]
    exact le_trans ((le_rankCount_iff_le_ord hj1 hjK _).mpr le_rfl) (hrc_mono h _)

  have hord_step_le : ∀ t {j}, 1 ≤ j → j ≤ K → ord K u (t + 1) j ≤ ord K u t j + 1 := by
    intro t j hj1 hjK
    by_contra hgt; push_neg at hgt
    have h1 : j ≤ rankCount K u (t + 1) (ord K u t j + 2) :=
      (le_rankCount_iff_le_ord hj1 hjK _).mpr (by omega)
    have h2 : rankCount K u (t + 1) (ord K u t j + 2) ≤ rankCount K u t (ord K u t j + 1) := by
      unfold rankCount
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      refine ⟨hz.1, ?_⟩
      have := hu_step t z hz.1
      split_ifs at this <;> omega
    have h3 : ¬ (j ≤ rankCount K u t (ord K u t j + 1)) := by
      rw [le_rankCount_iff_le_ord hj1 hjK]; omega
    omega

  -- 2. Conjugate identity: u (T + 1) j + ord 0 j = u 1 j + ord T j
  have hconj : ∀ T, ∀ j ∈ Finset.Icc 1 K, u (T + 1) j + ord K u 0 j = u 1 j + ord K u T j := by
    intro T j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    -- First show u (T + 1) j = u 1 j + ((range T).filter (fun t => a (t + 1) = j)).card
    have hsum : u (T + 1) j = u 1 j + ((Finset.range T).filter (fun t => a (t + 1) = j)).card := by
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        have hstep := hu_step (T + 1) j hj
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp)]
          rw [if_pos h] at hstep; omega
        · rw [if_neg h] at hstep; omega
    -- Next bijection between (range T).filter (a (t + 1) = j) and Icc (ord 0 j + 1) (ord T j)
    have hbij : ((Finset.range T).filter (fun t => a (t + 1) = j)).card =
        (Finset.Icc (ord K u 0 j + 1) (ord K u T j)).card := by
      apply Finset.card_bij (fun t _ => u (t + 1) (a t))
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        have hrc_eq : rankCount K u (t + 1) (u (t + 1) (a t)) = j := by
          rw [← ha_step t, ht.2]
        have hrc_prev : rankCount K u t (u (t + 1) (a t)) < j := by
          have := hrc_step t (u (t + 1) (a t)); rw [if_pos rfl] at this; omega
        have hlt0 : rankCount K u 0 (u (t + 1) (a t)) < j :=
          lt_of_le_of_lt (hrc_mono (Nat.zero_le t) _) hrc_prev
        have hleT : j ≤ rankCount K u T (u (t + 1) (a t)) :=
          le_trans (by omega) (hrc_mono (by omega : t + 1 ≤ T) _)
        rw [Finset.mem_Icc]
        have h1 : ¬ (u (t + 1) (a t) ≤ ord K u 0 j) := by
          rw [← le_rankCount_iff_le_ord hj1 hjK]; omega
        have h2 : u (t + 1) (a t) ≤ ord K u T j :=
          (le_rankCount_iff_le_ord hj1 hjK _).mp hleT
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : rankCount K u (t₁ + 1) (u (t₁ + 1) (a t₁)) = j := by rw [← ha_step, ht₁.2]
          have h2 : rankCount K u t₂ (u (t₂ + 1) (a t₂)) < j := by
            have := hrc_step t₂ (u (t₂ + 1) (a t₂)); rw [if_pos rfl] at this
            have := ha_step t₂; omega
          have h3 := hrc_mono (by omega : t₁ + 1 ≤ t₂) (u (t₁ + 1) (a t₁))
          rw [heq] at h3 h1; omega
        · have h1 : rankCount K u (t₂ + 1) (u (t₂ + 1) (a t₂)) = j := by rw [← ha_step, ht₂.2]
          have h2 : rankCount K u t₁ (u (t₁ + 1) (a t₁)) < j := by
            have := hrc_step t₁ (u (t₁ + 1) (a t₁)); rw [if_pos rfl] at this
            have := ha_step t₁; omega
          have h3 := hrc_mono (by omega : t₂ + 1 ≤ t₁) (u (t₂ + 1) (a t₂))
          rw [← heq] at h3 h1; omega
      · intro L hL
        rw [Finset.mem_Icc] at hL
        have h0 : rankCount K u 0 L < j := by
          by_contra hge; push_neg at hge
          have := (le_rankCount_iff_le_ord hj1 hjK L).mp hge; omega
        have hT : j ≤ rankCount K u T L :=
          (le_rankCount_iff_le_ord hj1 hjK L).mpr hL.2
        classical
        have hex : ∃ s, j ≤ rankCount K u s L := ⟨T, hT⟩
        let s := Nat.find hex
        have hs_spec : j ≤ rankCount K u s L := Nat.find_spec hex
        have hs_le : s ≤ T := Nat.find_min' hex hT
        have hs_pos : 0 < s := by
          by_contra hz
          have hs0 : s = 0 := by omega
          rw [hs0] at hs_spec; omega
        have hs_prev : rankCount K u (s - 1) L < j := by
          have := Nat.find_min hex (m := s - 1) (by omega); omega
        have hstep := hrc_step (s - 1) L
        rw [Nat.sub_add_cancel (by omega)] at hstep
        have hLeq : L = u s (a (s - 1)) := by
          by_contra hne
          rw [if_neg hne] at hstep; omega
        have hrc_eq : rankCount K u s L = j := by
          rw [if_pos hLeq] at hstep; omega
        refine ⟨s - 1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have := ha_step (s - 1)
          rw [Nat.sub_add_cancel (by omega)] at this ⊢
          rw [this, ← hLeq, hrc_eq]
        · rw [Nat.sub_add_cancel (by omega), ← hLeq]
    have hord_le : ord K u 0 j ≤ ord K u T j := hord_mono (Nat.zero_le T) hj1 hjK
    have hcard_Icc : (Finset.Icc (ord K u 0 j + 1) (ord K u T j)).card = ord K u T j - ord K u 0 j := by
      rw [Nat.card_Icc]; omega
    omega

  -- 3. Uniform bound B between u t j and ord t j
  set B := (Finset.Icc 1 K).sup (fun j => u 1 j + ord K u 0 j) + 1
  have hdist : ∀ t, ∀ j ∈ Finset.Icc 1 K, u t j ≤ ord K u t j + B ∧ ord K u t j ≤ u t j + B := by
    intro t j hj
    have hleB : u 1 j + ord K u 0 j < B := by
      have := Finset.le_sup (f := fun j => u 1 j + ord K u 0 j) hj
      dsimp only at this
      omega
    have h1 := hconj t j hj
    have h2 := hu_step t j hj
    split_ifs at h2 <;> omega

  -- 4. Bounded adjacent gaps in ord
  set G0 := ord K u 0 1 + 2 * B + 2
  have hgap : ∀ i, 1 ≤ i → i < K → ∀ t, ord K u t i ≤ ord K u t (i + 1) + G0 := by
    intro i hi1 hiK t
    induction t with
    | zero =>
      have := ord_anti_j (K := K) (u := u) (t := 0) le_rfl hi1 (by omega)
      omega
    | succ t ih =>
      by_cases hsmall : ord K u t i ≤ ord K u t (i + 1) + 2 * B + 1
      · have h1 := hord_step_le t hi1 (by omega)
        have h2 := hord_mono (show t ≤ t + 1 by omega) (j := i + 1) (by omega) (by omega)
        omega
      · push_neg at hsmall
        -- First show every j ≤ i is strictly larger than every k > i by at least 2
        have hsep : ∀ j ∈ Finset.Icc 1 i, ∀ k ∈ Finset.Icc (i + 1) K, u t k + 1 < u t j := by
          intro j hj k hk
          rw [Finset.mem_Icc] at hj hk
          have hj_dist := (hdist t j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)).2
          have hk_dist := (hdist t k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)).1
          have hj_ord := ord_anti_j (K := K) (u := u) (t := t) hj.1 hj.2 (by omega)
          have hk_ord := ord_anti_j (K := K) (u := u) (t := t) (by omega) hk.1 hk.2
          omega
        -- Subclaim: a t > i
        have hat_gt : i < a t := by
          by_contra hle; push_neg at hle
          have hstay : ∀ d, (∀ j ∈ Finset.Icc 1 i, ∀ k ∈ Finset.Icc (i + 1) K,
              u (t + d) k < u (t + d) j) ∧ a (t + d) ≤ i := by
            intro d
            induction d with
            | zero =>
              refine ⟨fun j hj k hk => by simp only [add_zero]; have := hsep j hj k hk; omega, hle⟩
            | succ d ihd =>
              have hu_lt : ∀ j ∈ Finset.Icc 1 i, ∀ k ∈ Finset.Icc (i + 1) K,
                  u (t + d + 1) k < u (t + d + 1) j := by
                intro j hj k hk
                rw [Finset.mem_Icc] at hj hk
                have hj1 := hu_step (t + d) j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
                have hk1 := hu_step (t + d) k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
                have hne : a (t + d) ≠ k := by omega
                rw [if_neg hne, add_zero] at hk1
                have hprev := ihd.1 j (Finset.mem_Icc.mpr hj) k (Finset.mem_Icc.mpr hk)
                split_ifs at hj1 <;> omega
              refine ⟨hu_lt, ?_⟩
              rw [show t + (d + 1) = (t + d) + 1 by omega, ha_step (t + d)]
              unfold rankCount
              have hsub : (Finset.Icc 1 K).filter (fun z => u (t + d + 1) (a (t + d)) ≤ u (t + d + 1) z) ⊆
                  Finset.Icc 1 i := by
                intro z hz
                simp only [Finset.mem_filter, Finset.mem_Icc] at hz ⊢
                refine ⟨hz.1.1, ?_⟩
                by_contra hgt; push_neg at hgt
                have ha_mem_i : a (t + d) ∈ Finset.Icc 1 i :=
                  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (ha_mem (t + d))).1, ihd.2⟩
                have hlt := hu_lt (a (t + d)) ha_mem_i z (Finset.mem_Icc.mpr ⟨by omega, hz.1.2⟩)
                omega
              calc ((Finset.Icc 1 K).filter _).card ≤ (Finset.Icc 1 i).card := Finset.card_le_card hsub
                _ = i := by simp
          obtain ⟨s, hs, hKeq⟩ := ha_inf K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩) t
          have hle_i := (hstay (s - t)).2
          rw [Nat.add_sub_cancel' hs] at hle_i
          omega
        -- Since a t > i, ord (t + 1) i = ord t i
        have hord_eq : ord K u (t + 1) i ≤ ord K u t i := by
          by_contra hgt; push_neg at hgt
          have hi_ge : i ≤ rankCount K u (t + 1) (ord K u t i + 1) :=
            (le_rankCount_iff_le_ord hi1 (by omega) _).mpr (by omega)
          have hrc_eq : rankCount K u (t + 1) (ord K u t i + 1) =
              rankCount K u t (ord K u t i + 1) := by
            unfold rankCount
            congr 1; ext z
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hz, hle⟩
              refine ⟨hz, ?_⟩
              by_cases hzi : z ≤ i
              · rw [hu_step t z hz, if_neg (by omega), add_zero] at hle; exact hle
              · have hk_dist := (hdist t z hz).1
                have hk_ord := ord_anti_j (K := K) (u := u) (t := t) (i := i + 1) (j := z)
                  (by omega) (by omega) (Finset.mem_Icc.mp hz).2
                have hstepz := hu_step t z hz
                split_ifs at hstepz <;> omega
            · rintro ⟨hz, hle⟩
              refine ⟨hz, ?_⟩
              have hstepz := hu_step t z hz
              split_ifs at hstepz <;> omega
          have hi_lt : ¬ (i ≤ rankCount K u t (ord K u t i + 1)) := by
            rw [le_rankCount_iff_le_ord hi1 (by omega)]; omega
          omega
        have h2 := hord_mono (show t ≤ t + 1 by omega) (j := i + 1) (by omega) (by omega)
        omega

  -- 5. Spread bound: ord t 1 ≤ ord t K + K * G0
  have hspread : ∀ t, ord K u t 1 ≤ ord K u t K + K * G0 := by
    intro t
    have hchain : ∀ m, 1 ≤ m → m ≤ K → ord K u t 1 ≤ ord K u t m + (m - 1) * G0 := by
      intro m hm1 hmK
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have h1 := ih (by omega) (by omega)
          have h2 := hgap m (by omega) (by omega) t
          have hmul : (m + 1 - 1) * G0 = (m - 1) * G0 + G0 := by
            have : m = (m - 1) + 1 := by omega
            calc (m + 1 - 1) * G0 = m * G0 := by simp
              _ = ((m - 1) + 1) * G0 := by rw [← this]
              _ = (m - 1) * G0 + G0 := by ring
          omega
    have := hchain K hK le_rfl
    have hle : (K - 1) * G0 ≤ K * G0 := Nat.mul_le_mul_right G0 (Nat.sub_le K 1)
    omega

  -- 6. Pigeonhole on finite state space
  set D := K * G0
  let state : ℕ → Fin (K + 1) × (Fin (K + 1) → Fin (D + 1)) := fun t =>
    (⟨a t, by have := (Finset.mem_Icc.mp (ha_mem t)).2; omega⟩,
     fun z => ⟨if hz : z.1 ∈ Finset.Icc 1 K then u t z.1 - ord K u t K else 0, by
       split_ifs with hz
       · have h1 := u_le_ord_one (u := u) hK t hz
         have h2 := hspread t
         omega
       · omega⟩)
  obtain ⟨t₁, t₂, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite state
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ t₁ hne.symm hst.symm (by omega)

  -- Extract equality of a and relative u at t₁, t₂
  have hbase : a t₁ = a t₂ ∧ ∀ z ∈ Finset.Icc 1 K, u t₁ z - ord K u t₁ K = u t₂ z - ord K u t₂ K := by
    have h1 : (state t₁).1 = (state t₂).1 := congrArg Prod.fst hst
    have h2 : (state t₁).2 = (state t₂).2 := congrArg Prod.snd hst
    refine ⟨by simpa [state, Fin.ext_iff] using h1, ?_⟩
    intro z hz
    have hzlt : z < K + 1 := by have := (Finset.mem_Icc.mp hz).2; omega
    have h2z := congrFun h2 ⟨z, hzlt⟩
    simpa [state, Fin.ext_iff, hz] using h2z

  -- Deterministic step preservation
  have hstep_pres : ∀ p q,
      (a p = a q ∧ ∀ z ∈ Finset.Icc 1 K, u p z - ord K u p K = u q z - ord K u q K) →
      (a (p + 1) = a (q + 1) ∧
       ∀ z ∈ Finset.Icc 1 K, u (p + 1) z - ord K u (p + 1) K = u (q + 1) z - ord K u (q + 1) K) := by
    intro p q ⟨haeq, hrel⟩
    let r' : ℕ → ℕ := fun z => (u p z - ord K u p K) + if a p = z then 1 else 0
    have hup : ∀ z ∈ Finset.Icc 1 K, u (p + 1) z = ord K u p K + r' z := by
      intro z hz
      have hmin := ord_K_le_u (u := u) hK p hz
      rw [hu_step p z hz]; dsimp [r']; omega
    have huq : ∀ z ∈ Finset.Icc 1 K, u (q + 1) z = ord K u q K + r' z := by
      intro z hz
      have hmin := ord_K_le_u (u := u) hK q hz
      rw [hu_step q z hz, ← haeq]; dsimp [r']; rw [hrel z hz]; omega
    have ha_next : a (p + 1) = a (q + 1) := by
      rw [ha_step p, ha_step q]
      unfold rankCount
      congr 1; ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hz, hle⟩
        refine ⟨hz, ?_⟩
        rw [hup _ (ha_mem p), hup z hz] at hle
        rw [huq _ (ha_mem q), huq z hz, ← haeq]
        omega
      · rintro ⟨hz, hle⟩
        refine ⟨hz, ?_⟩
        rw [huq _ (ha_mem q), huq z hz, ← haeq] at hle
        rw [hup _ (ha_mem p), hup z hz]
        omega
    -- Minimum of r' on Icc 1 K
    have hneIcc : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
    let δ := (Finset.Icc 1 K).inf' hneIcc r'
    have hδ_le : ∀ z ∈ Finset.Icc 1 K, δ ≤ r' z := fun z hz => Finset.inf'_le r' hz
    obtain ⟨z₀, hz₀, hrz₀⟩ := Finset.exists_mem_eq_inf' hneIcc r'
    have hord_p : ord K u (p + 1) K = ord K u p K + δ := by
      have hge : ord K u p K + δ ≤ ord K u (p + 1) K := by
        rw [← le_rankCount_iff_le_ord hK le_rfl]
        unfold rankCount
        have heq : (Finset.Icc 1 K).filter (fun z => ord K u p K + δ ≤ u (p + 1) z) = Finset.Icc 1 K := by
          rw [Finset.filter_eq_self]
          intro z hz; rw [hup z hz]; have := hδ_le z hz; omega
        rw [heq]; simp
      have hle : ord K u (p + 1) K ≤ ord K u p K + δ := by
        have := ord_K_le_u (u := u) hK (p + 1) hz₀
        rw [hup z₀ hz₀, ← hrz₀] at this
        exact this
      omega
    have hord_q : ord K u (q + 1) K = ord K u q K + δ := by
      have hge : ord K u q K + δ ≤ ord K u (q + 1) K := by
        rw [← le_rankCount_iff_le_ord hK le_rfl]
        unfold rankCount
        have heq : (Finset.Icc 1 K).filter (fun z => ord K u q K + δ ≤ u (q + 1) z) = Finset.Icc 1 K := by
          rw [Finset.filter_eq_self]
          intro z hz; rw [huq z hz]; have := hδ_le z hz; omega
        rw [heq]; simp
      have hle : ord K u (q + 1) K ≤ ord K u q K + δ := by
        have := ord_K_le_u (u := u) hK (q + 1) hz₀
        rw [huq z₀ hz₀, ← hrz₀] at this
        exact this
      omega
    refine ⟨ha_next, ?_⟩
    intro z hz
    rw [hup z hz, huq z hz, hord_p, hord_q]
    have := hδ_le z hz
    omega

  have hper : ∀ s, a (t₁ + s) = a (t₂ + s) ∧
      ∀ z ∈ Finset.Icc 1 K, u (t₁ + s) z - ord K u (t₁ + s) K = u (t₂ + s) z - ord K u (t₂ + s) K := by
    intro s
    induction s with
    | zero => simpa using hbase
    | succ s ih =>
      simpa [Nat.add_assoc] using hstep_pres (t₁ + s) (t₂ + s) ih

  refine ⟨t₁, t₂ - t₁, by omega, ?_⟩
  intro t ht
  have := (hper (t - t₁)).1
  have h1 : t₁ + (t - t₁) = t := by omega
  have h2 : t₂ + (t - t₁) = t + (t₂ - t₁) := by omega
  rw [h1, h2] at this
  exact this

private lemma exists_eventual_structure {c : ℕ → ℕ} {N : ℕ} (h : SatisfiesRule c N) :
    IsEventuallyPeriodic (boys_sequence c) ∨ IsEventuallyPeriodic (girls_sequence c) := by
  classical
  set V0 : ℕ := N + ∑ i ∈ Finset.Icc 1 N, c i
  have hNV : N ≤ V0 := by omega
  have hcV : ∀ i ∈ Finset.Icc 1 N, c i ≤ V0 := by
    intro i hi
    have hle : c i ≤ ∑ j ∈ Finset.Icc 1 N, c j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    omega
  set S : Finset ℕ := (Finset.Icc 1 V0).filter (fun x => ∀ B, ∃ m, B < cnt c m x)
  -- For every x ∈ Icc 1 V0 \ S, cnt c m x is bounded and eventually c m ≠ x
  have hnotS_bdd : ∀ x ∈ (Finset.Icc 1 V0) \ S, ∃ Wx Tx, (∀ m, cnt c m x ≤ Wx) ∧ (∀ m ≥ Tx, c m ≠ x) := by
    intro x hx
    simp only [S, Finset.mem_sdiff, Finset.mem_filter] at hx
    have hbdd : ∃ Wx, ∀ m, cnt c m x ≤ Wx := by
      have : ¬ ∀ B, ∃ m, B < cnt c m x := fun hall => hx.2 ⟨hx.1, hall⟩
      push_neg at this
      exact this
    obtain ⟨Wx, hWx⟩ := hbdd
    -- Maximum value achieved by cnt c m x
    have hne : (Set.range (fun m => cnt c m x)).Nonempty := ⟨cnt c 0 x, 0, rfl⟩
    have hfin : (Set.range (fun m => cnt c m x)).Finite :=
      Set.Finite.subset (Set.finite_le_nat Wx) (by rintro _ ⟨m, rfl⟩; exact hWx m)
    let Mval := hfin.toFinset.max' (by rwa [Set.Finite.toFinset_nonempty])
    have hMmem : Mval ∈ hfin.toFinset := Finset.max'_mem _ _
    rw [Set.Finite.mem_toFinset] at hMmem
    obtain ⟨Tx, hTx⟩ := hMmem
    dsimp only at hTx
    refine ⟨Wx, Tx + 1, hWx, ?_⟩
    intro m hm heq
    have hstr : cnt c Tx x < cnt c m x := cnt_strict_of_eq (by omega) heq
    have hle : cnt c m x ≤ Mval := Finset.le_max' _ _ (hfin.mem_toFinset.mpr ⟨m, rfl⟩)
    omega
  choose Wf Tf hWf hTf using hnotS_bdd
  let W : ℕ := V0 + ((Finset.Icc 1 V0) \ S).sup (fun x => if hx : x ∈ (Finset.Icc 1 V0) \ S then Wf x hx else 0)
  have hW_ge : V0 ≤ W := by omega
  have hW_bound : ∀ x ∈ Finset.Icc 1 V0, x ∉ S → ∀ m, cnt c m x ≤ W := by
    intro x hx hxS m
    have hmem : x ∈ (Finset.Icc 1 V0) \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
    have h1 := hWf x hmem m
    have h2 : Wf x hmem ≤ ((Finset.Icc 1 V0) \ S).sup
        (fun y => if hy : y ∈ (Finset.Icc 1 V0) \ S then Wf y hy else 0) := by
      have := Finset.le_sup (f := fun y => if hy : y ∈ (Finset.Icc 1 V0) \ S then Wf y hy else 0) hmem
      simpa [hmem] using this
    omega
  let T_stop : ℕ := N + ((Finset.Icc 1 V0) \ S).sup (fun x => if hx : x ∈ (Finset.Icc 1 V0) \ S then Tf x hx else 0)
  have hT_stop : ∀ x ∈ Finset.Icc 1 V0, x ∉ S → ∀ m ≥ T_stop, c m ≠ x := by
    intro x hx hxS m hm
    have hmem : x ∈ (Finset.Icc 1 V0) \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
    have h2 : Tf x hmem ≤ ((Finset.Icc 1 V0) \ S).sup
        (fun y => if hy : y ∈ (Finset.Icc 1 V0) \ S then Tf y hy else 0) := by
      have := Finset.le_sup (f := fun y => if hy : y ∈ (Finset.Icc 1 V0) \ S then Tf y hy else 0) hmem
      simpa [hmem] using this
    exact hTf x hmem m (by omega)
  -- Show S is nonempty
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hm_gt : c (T_stop + 1) > V0 := by
      by_contra hle; push_neg at hle
      have hpos : 1 ≤ c (T_stop + 1) := by have := h.2.1 (T_stop + 1) (by omega); omega
      have hmem : c (T_stop + 1) ∈ Finset.Icc 1 V0 := Finset.mem_Icc.mpr ⟨hpos, hle⟩
      exact hT_stop (c (T_stop + 1)) hmem (by rw [hempty]; simp) (T_stop + 1) (by omega) rfl
    have hnext_le : c (T_stop + 2) ≤ V0 := by
      rw [show T_stop + 2 = (T_stop + 1) + 1 by omega, succ_eq_cnt h (by omega)]
      exact cnt_le_V0 h hNV hcV (T_stop + 1) (c (T_stop + 1)) hm_gt
    have hnext_pos : 1 ≤ c (T_stop + 2) := by have := h.2.1 (T_stop + 2) (by omega); omega
    exact hT_stop (c (T_stop + 2)) (Finset.mem_Icc.mpr ⟨hnext_pos, hnext_le⟩)
      (by rw [hempty]; simp) (T_stop + 2) (by omega) rfl
  -- Choose T2 ≥ T_stop such that for all x ∈ S, W < cnt c T2 x
  have hS_above : ∀ x ∈ S, ∃ m, W < cnt c m x := fun x hx => (Finset.mem_filter.mp hx).2 W
  choose Mf hMf using hS_above
  let T2 : ℕ := T_stop + S.sup (fun x => if hx : x ∈ S then Mf x hx else 0)
  have hT2_N : N ≤ T2 := by omega
  have hT2_S : ∀ x ∈ S, W < cnt c T2 x := by
    intro x hx
    have hle : Mf x hx ≤ T2 := by
      have := Finset.le_sup (f := fun y => if hy : y ∈ S then Mf y hy else 0) hx
      simp only [hx, dite_true] at this
      omega
    exact lt_of_lt_of_le (hMf x hx) (cnt_mono hle x)
  have hT2_inS : ∀ m ≥ T2, c m ≤ V0 → c m ∈ S := by
    intro m hm hle
    by_contra hxS
    have hpos : 1 ≤ c m := by have := h.2.1 m (by have := h.1; omega); omega
    exact hT_stop (c m) (Finset.mem_Icc.mpr ⟨hpos, hle⟩) hxS m (by omega) rfl
  -- Pick m0 ≥ T2 with c m0 ∈ S
  have hm0_ex : ∃ m0 ≥ T2, c m0 ∈ S := by
    by_cases hle : c T2 ≤ V0
    · exact ⟨T2, le_rfl, hT2_inS T2 le_rfl hle⟩
    · push_neg at hle
      have hle1 : c (T2 + 1) ≤ V0 := by
        rw [succ_eq_cnt h (by omega)]
        exact cnt_le_V0 h hNV hcV T2 (c T2) hle
      exact ⟨T2 + 1, by omega, hT2_inS (T2 + 1) (by omega) hle1⟩
  obtain ⟨m0, hm0_ge, hm0_S⟩ := hm0_ex
  have hm0_pos : 1 ≤ m0 := by have := h.1; omega
  -- Prove alternation from m0 onward
  have halt : ∀ t, c (m0 + 2 * t) ∈ S ∧ W < c (m0 + 2 * t + 1) ∧
      c (m0 + 2 * (t + 1)) = (S.filter (fun z => cnt c (m0 + 2 * t) (c (m0 + 2 * t)) ≤ cnt c (m0 + 2 * t) z)).card := by
    intro t
    induction t with
    | zero =>
      have h1 : W < c (m0 + 1) := by
        rw [succ_eq_cnt h (by omega)]
        exact lt_of_lt_of_le (hT2_S (c m0) hm0_S) (cnt_mono hm0_ge _)
      have h2 : c (m0 + 2) = (S.filter (fun z => cnt c m0 (c m0) ≤ cnt c m0 z)).card := by
        rw [show m0 + 2 = (m0 + 1) + 1 by omega, succ_eq_cnt h (by omega),
            cnt_large_eq_card h hNV hcV (by omega) (by omega)]
        congr 1; ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hz, hle⟩
          have hzS : z ∈ S := by
            by_contra hnotS
            have := hW_bound z hz hnotS m0
            omega
          refine ⟨hzS, ?_⟩
          rw [succ_eq_cnt h (by omega)] at hle; exact hle
        · rintro ⟨hzS, hle⟩
          refine ⟨(Finset.mem_filter.mp hzS).1, ?_⟩
          rw [succ_eq_cnt h (by omega)]; exact hle
      simpa using ⟨hm0_S, h1, h2⟩
    | succ t ih =>
      obtain ⟨htS, htW, htNext⟩ := ih
      have hS_card_le : S.card ≤ V0 := by
        calc S.card ≤ (Finset.Icc 1 V0).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = V0 := by simp
      have hnext_le : c (m0 + 2 * (t + 1)) ≤ V0 := by
        rw [htNext]
        calc (S.filter _).card ≤ S.card := Finset.card_filter_le _ _
          _ ≤ V0 := hS_card_le
      have hnextS : c (m0 + 2 * (t + 1)) ∈ S := hT2_inS _ (by omega) hnext_le
      have h1 : W < c (m0 + 2 * (t + 1) + 1) := by
        rw [succ_eq_cnt h (by omega)]
        exact lt_of_lt_of_le (hT2_S _ hnextS) (cnt_mono (by omega) _)
      have h2 : c (m0 + 2 * (t + 1 + 1)) =
          (S.filter (fun z => cnt c (m0 + 2 * (t + 1)) (c (m0 + 2 * (t + 1))) ≤ cnt c (m0 + 2 * (t + 1)) z)).card := by
        rw [show m0 + 2 * (t + 1 + 1) = (m0 + 2 * (t + 1) + 1) + 1 by omega,
            succ_eq_cnt h (by omega),
            cnt_large_eq_card h hNV hcV (by omega) (by omega)]
        congr 1; ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hz, hle⟩
          have hzS : z ∈ S := by
            by_contra hnotS
            have := hW_bound z hz hnotS (m0 + 2 * (t + 1))
            omega
          refine ⟨hzS, ?_⟩
          rw [succ_eq_cnt h (by omega)] at hle; exact hle
        · rintro ⟨hzS, hle⟩
          refine ⟨(Finset.mem_filter.mp hzS).1, ?_⟩
          rw [succ_eq_cnt h (by omega)]; exact hle
      exact ⟨hnextS, h1, h2⟩

  -- Deduce S = Icc 1 K
  set K := S.card
  have hK : 1 ≤ K := Finset.card_pos.mpr hS_ne
  have hS_eq : S = Finset.Icc 1 K := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      -- x appears at some m > m0 + 1
      have hbig : ∃ m, cnt c (m0 + 1) x < cnt c m x := (Finset.mem_filter.mp hx).2 (cnt c (m0 + 1) x)
      obtain ⟨m, hm⟩ := hbig
      have hne_filt : ((Finset.Icc 1 m).filter (fun k => c k = x) \ (Finset.Icc 1 (m0 + 1)).filter (fun k => c k = x)).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
        have := Finset.card_le_card he
        unfold cnt at hm; omega
      obtain ⟨k, hk⟩ := hne_filt
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk_gt : m0 + 1 < k := by
        by_contra hle; push_neg at hle
        exact hk.2 ⟨⟨hk.1.1.1, hle⟩, hk.1.2⟩
      have hxleV0 : x ≤ V0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
      have hkeven : (k - m0) % 2 = 0 := by
        by_contra hodd
        have hq : k = m0 + 2 * ((k - m0) / 2) + 1 := by omega
        have hgtW := (halt ((k - m0) / 2)).2.1
        rw [← hq, hk.1.2] at hgtW
        omega
      let t := (k - m0) / 2 - 1
      have hkeq : k = m0 + 2 * (t + 1) := by omega
      have hxeq : x = c (m0 + 2 * (t + 1)) := by rw [← hkeq, hk.1.2]
      rw [hxeq, (halt t).2.2]
      refine Finset.mem_Icc.mpr ⟨?_, Finset.card_filter_le _ _⟩
      exact Finset.card_pos.mpr ⟨c (m0 + 2 * t), Finset.mem_filter.mpr ⟨(halt t).1, le_rfl⟩⟩
    · simp [K]

  -- Set up discrete system
  let a : ℕ → ℕ := fun t => c (m0 + 2 * t)
  let u : ℕ → ℕ → ℕ := fun t z => cnt c (m0 + 2 * t - 1) z
  have ha_mem : ∀ t, a t ∈ Finset.Icc 1 K := fun t => by rw [← hS_eq]; exact (halt t).1
  have hu_step : ∀ t, ∀ z ∈ Finset.Icc 1 K, u (t + 1) z = u t z + if a t = z then 1 else 0 := by
    intro t z hz
    have hK_le : K ≤ V0 := by
      have : S.card ≤ (Finset.Icc 1 V0).card := Finset.card_le_card (Finset.filter_subset _ _)
      simp at this; exact this
    have hzW : z ≤ W := by have := (Finset.mem_Icc.mp hz).2; omega
    have hne : c (m0 + 2 * t + 1) ≠ z := by have := (halt t).2.1; omega
    have h1 : m0 + 2 * (t + 1) - 1 = (m0 + 2 * t) + 1 := by omega
    have h2 : m0 + 2 * t = (m0 + 2 * t - 1) + 1 := by omega
    dsimp only [u, a]
    rw [h1, cnt_succ, if_neg hne, add_zero]
    conv_lhs => rw [h2]
    rw [cnt_succ, ← h2]
  have ha_step : ∀ t, a (t + 1) = rankCount K u (t + 1) (u (t + 1) (a t)) := by
    intro t
    have hmid : ∀ z ∈ Finset.Icc 1 K, u (t + 1) z = cnt c (m0 + 2 * t) z := by
      intro z hz
      have hK_le : K ≤ V0 := by
        have : S.card ≤ (Finset.Icc 1 V0).card := Finset.card_le_card (Finset.filter_subset _ _)
        simp at this; exact this
      have hne : c (m0 + 2 * t + 1) ≠ z := by
        have := (halt t).2.1; have := (Finset.mem_Icc.mp hz).2; omega
      dsimp only [u]
      rw [show m0 + 2 * (t + 1) - 1 = (m0 + 2 * t) + 1 by omega, cnt_succ, if_neg hne, add_zero]
    dsimp only [a]
    rw [(halt t).2.2, hS_eq]
    unfold rankCount
    congr 1; ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hle⟩
      refine ⟨hz, ?_⟩
      rw [hmid z hz, hmid (c (m0 + 2 * t)) (ha_mem t)]
      exact hle
    · rintro ⟨hz, hle⟩
      refine ⟨hz, ?_⟩
      rw [hmid z hz, hmid (c (m0 + 2 * t)) (ha_mem t)] at hle
      exact hle
  have ha_inf : ∀ z ∈ Finset.Icc 1 K, ∀ T, ∃ t ≥ T, a t = z := by
    intro z hz T
    have hzS : z ∈ S := by rw [hS_eq]; exact hz
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hzS).2 (cnt c (m0 + 2 * T) z)
    have hne_filt : ((Finset.Icc 1 m).filter (fun k => c k = z) \
        (Finset.Icc 1 (m0 + 2 * T)).filter (fun k => c k = z)).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
      have := Finset.card_le_card he
      unfold cnt at hm; omega
    obtain ⟨k, hk⟩ := hne_filt
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hk
    have hk_gt : m0 + 2 * T < k := by
      by_contra hle; push_neg at hle
      exact hk.2 ⟨⟨hk.1.1.1, hle⟩, hk.1.2⟩
    have hzV0 : z ≤ V0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hzS).1).2
    have hkeven : (k - m0) % 2 = 0 := by
      by_contra hodd
      have hq : k = m0 + 2 * ((k - m0) / 2) + 1 := by omega
      have hgtW := (halt ((k - m0) / 2)).2.1
      rw [← hq, hk.1.2] at hgtW; omega
    refine ⟨(k - m0) / 2, by omega, ?_⟩
    dsimp only [a]
    rw [show m0 + 2 * ((k - m0) / 2) = k by omega, hk.1.2]

  obtain ⟨T, P, hP, hper⟩ := discrete_system_periodic hK a u ha_mem hu_step ha_step ha_inf
  -- Transfer periodicity of `a t = c (m0 + 2 * t)` to boys_sequence or girls_sequence
  by_cases hodd : m0 % 2 = 1
  · left
    let q := m0 / 2
    refine ⟨q + 1 + T, P, by omega, hP, ?_⟩
    intro n hn
    dsimp only [boys_sequence]
    have h1 : 2 * n - 1 = m0 + 2 * (n - (q + 1)) := by omega
    have h2 : 2 * (n + P) - 1 = m0 + 2 * (n - (q + 1) + P) := by omega
    rw [h1, h2]
    exact hper (n - (q + 1)) (by omega)
  · right
    let q := m0 / 2
    refine ⟨q + T, P, by omega, hP, ?_⟩
    intro n hn
    dsimp only [girls_sequence]
    have h1 : 2 * n = m0 + 2 * (n - q) := by omega
    have h2 : 2 * (n + P) = m0 + 2 * (n - q + P) := by omega
    rw [h1, h2]
    exact hper (n - q) (by omega)

end PB021

-- The main claim of the problem: At least one of the gender subsequences is eventually periodic.
theorem PBAdvanced021 {N : ℕ} (h_valid : SatisfiesRule c N) :
  IsEventuallyPeriodic (boys_sequence c) ∨ IsEventuallyPeriodic (girls_sequence c) := by
  exact PB021.exists_eventual_structure h_valid
