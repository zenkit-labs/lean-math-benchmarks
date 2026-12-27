import Mathlib

/-- A non-empty finset of cupcakes is consecutive if it consists of indices `start, start+1, ..., start+len-1`
in the cyclic group structure of `Fin m`. -/
def IsConsecutive {m : ℕ} (A : Finset (Fin m)) : Prop :=
  A.Nonempty ∧ ∃ (start : Fin m) (len : ℕ),
    A.card = len ∧ len > 0 ∧
    -- k = start + i (mod m). Fin m addition is cyclic.
    ∀ k : Fin m, k ∈ A ↔ ∃ i < len, k = start + i

/-- The partitioning hypothesis: For each person `p`, the circle can be partitioned into `n`
consecutive groups, each giving `p` a total score of at least 1. -/
def satisfies_partition_condition {m n : ℕ} (scores : Fin n → Fin m → ℝ) : Prop :=
  ∀ (p : Fin n),
    ∃ (groups : Fin n → Finset (Fin m)),
      -- 1. Groups are consecutive
      (∀ i : Fin n, IsConsecutive (groups i)) ∧
      -- 2. Groups form a partition (unique containment)
      (∀ c : Fin m, ∃! i : Fin n, c ∈ groups i) ∧
      -- 3. Score condition
      (∀ i : Fin n, Finset.sum (groups i) (fun c => scores p c) ≥ 1)

/-- The conclusion: It is possible to distribute the cupcakes such that each person `p` receives a total score of at least 1. -/
def exists_good_distribution {m n : ℕ} (scores : Fin n → Fin m → ℝ) : Prop :=
  ∃ (D : Fin m → Fin n),
    ∀ (p : Fin n),
      let received_cupcakes : Finset (Fin m) := Finset.univ.filter (fun c => D c = p)
      Finset.sum received_cupcakes (fun c => scores p c) ≥ 1

namespace PB030

private def seg {m : ℕ} (a b : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun c : Fin m => a ≤ c.1 ∧ c.1 < b)

private def HasOrderedIntervals (lo m r : ℕ) (sc : Fin m → ℝ) : Prop :=
  ∃ (a b : Fin r → ℕ),
    (∀ i : Fin r, lo ≤ a i ∧ a i < b i ∧ b i ≤ m) ∧
    (∀ i j : Fin r, i < j → b i ≤ a j) ∧
    (∀ i : Fin r, 1 ≤ ∑ c ∈ seg (m := m) (a i) (b i), sc c)

private lemma isConsecutive_eq_seg {m : ℕ} {A : Finset (Fin m)} (hA : IsConsecutive A) :
    ∃ a b : ℕ, a < b ∧ b ≤ m ∧ A = seg a b := by
  obtain ⟨_, start, len, hcard, hpos, hmem⟩ := hA
  have hle : start.1 + len ≤ m := by
    by_contra hgt; push_neg at hgt
    have hsub : A ⊆ Finset.univ.filter (fun c : Fin m => start.1 ≤ c.1) := by
      intro c hc
      obtain ⟨i, _, hci⟩ := (hmem c).mp hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard_le := Finset.card_le_card hsub
    have hfilt_eq : Finset.univ.filter (fun c : Fin m => start.1 ≤ c.1) =
        (Finset.range (m - start.1)).attach.image
          (fun x => (⟨start.1 + x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin m)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hc
        refine ⟨c.1 - start.1, by have := c.2; omega, ?_⟩
        ext; dsimp; omega
      · rintro ⟨x, hx, rfl⟩; dsimp; omega
    have hfilt_card : (Finset.univ.filter (fun c : Fin m => start.1 ≤ c.1)).card = m - start.1 := by
      rw [hfilt_eq, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_attach, Finset.card_range]
    omega
  refine ⟨start.1, start.1 + len, by omega, hle, ?_⟩
  ext c
  simp only [hmem, seg, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hci⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨c.1 - start.1, by omega, by omega⟩

private lemma hasOrderedIntervals_of_partition {m n : ℕ} (sc : Fin m → ℝ)
    (groups : Fin n → Finset (Fin m))
    (hcon : ∀ i : Fin n, IsConsecutive (groups i))
    (hpart : ∀ c : Fin m, ∃! i : Fin n, c ∈ groups i)
    (hsum : ∀ i : Fin n, ∑ c ∈ groups i, sc c ≥ 1) :
    HasOrderedIntervals 0 m n sc := by
  have hseg : ∀ i : Fin n, ∃ a b : ℕ, a < b ∧ b ≤ m ∧ groups i = seg a b :=
    fun i => isConsecutive_eq_seg (hcon i)
  choose a0 b0 ha0_lt hb0_le hgeq using hseg
  have hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (groups i) (groups j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro c hci hcj
    obtain ⟨k, _, huniq⟩ := hpart c
    exact hij ((huniq i hci).trans (huniq j hcj).symm)
  have ha0_inj : Function.Injective a0 := by
    intro i j heq
    by_contra hne
    have hmem_i : (⟨a0 i, by have := ha0_lt i; have := hb0_le i; omega⟩ : Fin m) ∈ groups i := by
      rw [hgeq i]; simp [seg, ha0_lt i]
    have hmem_j : (⟨a0 i, by have := ha0_lt i; have := hb0_le i; omega⟩ : Fin m) ∈ groups j := by
      rw [hgeq j]; simp [seg, heq, ha0_lt j]
    exact Finset.disjoint_left.mp (hdisj i j hne) hmem_i hmem_j
  -- Order the starting points a0 via Finset.orderEmbOfFin
  let S : Finset ℕ := Finset.univ.image a0
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ ha0_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin n ↪o ℕ := S.orderEmbOfFin hScard
  have hex : ∀ k : Fin n, ∃ i : Fin n, a0 i = emb k := by
    intro k
    have hmem : emb k ∈ S := S.orderEmbOfFin_mem hScard k
    exact Finset.mem_image.mp hmem |>.imp fun i hi => hi.2
  choose π hπ using hex
  refine ⟨fun k => a0 (π k), fun k => b0 (π k), ?_, ?_, ?_⟩
  · intro k
    exact ⟨Nat.zero_le _, ha0_lt (π k), hb0_le (π k)⟩
  · intro k₁ k₂ hlt
    have ha_lt : a0 (π k₁) < a0 (π k₂) := by
      rw [hπ k₁, hπ k₂]
      exact emb.strictMono hlt
    have hne : π k₁ ≠ π k₂ := fun h => by rw [h] at ha_lt; omega
    by_contra hgt; push_neg at hgt
    let c : Fin m := ⟨a0 (π k₂), by have := ha0_lt (π k₂); have := hb0_le (π k₂); omega⟩
    have hc1 : c ∈ groups (π k₁) := by rw [hgeq (π k₁)]; simp [seg, c]; omega
    have hc2 : c ∈ groups (π k₂) := by rw [hgeq (π k₂)]; simp [seg, c, ha0_lt (π k₂)]
    exact Finset.disjoint_left.mp (hdisj _ _ hne) hc1 hc2
  · intro k
    rw [← hgeq (π k)]
    exact hsum (π k)

private lemma greedy_linear {m : ℕ} :
    ∀ (n : ℕ) (lo : ℕ) (scores : Fin n → Fin m → ℝ),
      lo ≤ m →
      (∀ p c, 0 ≤ scores p c) →
      (∀ p : Fin n, HasOrderedIntervals lo m n (scores p)) →
      ∃ assign : Fin n → Finset (Fin m),
        (∀ p : Fin n, assign p ⊆ Finset.univ.filter (fun c : Fin m => lo ≤ c.1)) ∧
        (∀ p q : Fin n, p ≠ q → Disjoint (assign p) (assign q)) ∧
        (∀ p : Fin n, 1 ≤ ∑ c ∈ assign p, scores p c) := by
  intro n
  induction n with
  | zero =>
    intro lo scores _ _ _
    exact ⟨Fin.elim0, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
  | succ n ih =>
    intro lo scores hlo hnn hint
    classical
    -- For each p, there exists r ≤ m with 1 ≤ ∑ c ∈ seg lo r, scores p c
    have hex_r : ∀ p : Fin (n + 1), ∃ r : ℕ, lo < r ∧ r ≤ m ∧ 1 ≤ ∑ c ∈ seg (m := m) lo r, scores p c := by
      intro p
      obtain ⟨a, b, hab, _, hsum⟩ := hint p
      have h0 := hab 0
      refine ⟨b 0, by omega, h0.2.2, ?_⟩
      have hsub : seg (m := m) (a 0) (b 0) ⊆ seg (m := m) lo (b 0) := by
        intro c hc
        simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        omega
      calc (1 : ℝ) ≤ ∑ c ∈ seg (a 0) (b 0), scores p c := hsum 0
        _ ≤ ∑ c ∈ seg lo (b 0), scores p c :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hnn p c)
    let bestR : Fin (n + 1) → ℕ := fun p => Nat.find (hex_r p)
    have hbestR_spec : ∀ p, lo < bestR p ∧ bestR p ≤ m ∧ 1 ≤ ∑ c ∈ seg (m := m) lo (bestR p), scores p c :=
      fun p => Nat.find_spec (hex_r p)
    have hbestR_le : ∀ p a b, lo ≤ a → a < b → b ≤ m →
        1 ≤ ∑ c ∈ seg (m := m) a b, scores p c → bestR p ≤ b := by
      intro p a b h1 h2 h3 hsum
      apply Nat.find_min' (hex_r p)
      refine ⟨by omega, h3, ?_⟩
      have hsub : seg (m := m) a b ⊆ seg (m := m) lo b := by
        intro c hc
        simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        omega
      exact le_trans hsum (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hnn p c))
    -- Pick p* minimizing bestR
    have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    obtain ⟨pStar, _, hpStar_min⟩ := Finset.exists_min_image Finset.univ bestR hne
    let rStar := bestR pStar
    have hrStar := hbestR_spec pStar
    -- Every other person pStar.succAbove i has n ordered intervals starting at ≥ rStar!
    let scores' : Fin n → Fin m → ℝ := fun i => scores (pStar.succAbove i)
    have hint' : ∀ i : Fin n, HasOrderedIntervals rStar m n (scores' i) := by
      intro i
      let q := pStar.succAbove i
      obtain ⟨a, b, hab, hord, hsum⟩ := hint q
      have hr_le_b0 : rStar ≤ b 0 := by
        have h1 : rStar ≤ bestR q := hpStar_min q (Finset.mem_univ _)
        have h0 := hab 0
        have h2 : bestR q ≤ b 0 := hbestR_le q (a 0) (b 0) h0.1 h0.2.1 h0.2.2 (hsum 0)
        omega
      refine ⟨fun j => a j.succ, fun j => b j.succ, ?_, ?_, fun j => hsum j.succ⟩
      · intro j
        have hj := hab j.succ
        have hb0_le : b 0 ≤ a j.succ := hord 0 j.succ (Fin.succ_pos j)
        exact ⟨by dsimp only; omega, hj.2.1, hj.2.2⟩
      · intro j₁ j₂ hlt
        exact hord j₁.succ j₂.succ (Fin.succ_lt_succ_iff.mpr hlt)
    obtain ⟨assign', hsub', hdisj', hsum'⟩ :=
      ih rStar scores' hrStar.2.1 (fun i c => hnn (pStar.succAbove i) c) hint'
    -- Assemble assign : Fin (n + 1) → Finset (Fin m)
    let AStar : Finset (Fin m) := seg (m := m) lo rStar
    have hsucc_ex : ∀ q : Fin (n + 1), q ≠ pStar → ∃ i : Fin n, pStar.succAbove i = q :=
      fun q hq => Fin.exists_succAbove_eq hq
    let assign : Fin (n + 1) → Finset (Fin m) := fun q =>
      if hq : q = pStar then AStar
      else assign' (Classical.choose (hsucc_ex q hq))
    refine ⟨assign, ?_, ?_, ?_⟩
    · intro q
      dsimp only [assign]
      split_ifs with hq
      · intro c hc
        simp only [AStar, seg, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc.1
      · intro c hc
        have h1 := hsub' (Classical.choose (hsucc_ex q hq)) hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
        omega
    · intro p q hpq
      dsimp only [assign]
      by_cases hp : p = pStar <;> by_cases hq : q = pStar
      · exact absurd (hp.trans hq.symm) hpq
      · rw [dif_pos hp, dif_neg hq, Finset.disjoint_left]
        intro c hc1 hc2
        have h1 := (Finset.mem_filter.mp hc1).2
        have h2 := (Finset.mem_filter.mp (hsub' (Classical.choose (hsucc_ex q hq)) hc2)).2
        omega
      · rw [dif_neg hp, dif_pos hq, Finset.disjoint_right]
        intro c hc2 hc1
        have h2 := (Finset.mem_filter.mp hc2).2
        have h1 := (Finset.mem_filter.mp (hsub' (Classical.choose (hsucc_ex p hp)) hc1)).2
        omega
      · rw [dif_neg hp, dif_neg hq]
        apply hdisj'
        intro heq
        apply hpq
        have h1 := Classical.choose_spec (hsucc_ex p hp)
        have h2 := Classical.choose_spec (hsucc_ex q hq)
        rw [← h1, ← h2, heq]
    · intro q
      dsimp only [assign]
      split_ifs with hq
      · subst hq; exact hrStar.2.2
      · have hspec := Classical.choose_spec (hsucc_ex q hq)
        have h1 := hsum' (Classical.choose (hsucc_ex q hq))
        dsimp only [scores'] at h1
        rwa [hspec] at h1

end PB030

/-- The main theorem, stating that the existence of a good score-partition for every person
implies the existence of a distribution of total score >= 1 for every person. -/
theorem PBAdvanced030 {m n : ℕ} (scores : Fin n → Fin m → ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : n ≤ m) (h_nonneg : ∀ (p : Fin n) (c : Fin m), 0 ≤ scores p c) :
  satisfies_partition_condition scores →
  exists_good_distribution scores := by
  intro hpart
  classical
  have hint : ∀ p : Fin n, PB030.HasOrderedIntervals 0 m n (scores p) := by
    intro p
    obtain ⟨groups, hcon, hp, hsum⟩ := hpart p
    exact PB030.hasOrderedIntervals_of_partition (scores p) groups hcon hp hsum
  obtain ⟨assign, _, hdisj, hsum⟩ :=
    PB030.greedy_linear n 0 scores (Nat.zero_le m) h_nonneg hint
  let p0 : Fin n := ⟨0, by omega⟩
  let D : Fin m → Fin n := fun c =>
    if h : ∃ p : Fin n, c ∈ assign p then Classical.choose h else p0
  refine ⟨D, ?_⟩
  intro p
  have hsub : assign p ⊆ Finset.univ.filter (fun c : Fin m => D c = p) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hex : ∃ q : Fin n, c ∈ assign q := ⟨p, hc⟩
    dsimp only [D]
    rw [dif_pos hex]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ hne) (Classical.choose_spec hex) hc
  calc (1 : ℝ) ≤ ∑ c ∈ assign p, scores p c := hsum p
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin m => D c = p), scores p c :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => h_nonneg p c)
