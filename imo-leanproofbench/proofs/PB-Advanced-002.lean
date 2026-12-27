import Mathlib

/--
  M(f) is the maximum possible number of distinct subsets A_1, ..., A_t
  such that any pair has a lovely relationship, where f is derived from the love relation L on S.
  This definition is made robust by taking S and L as explicit parameters,
  and defining all intermediate concepts (f, LovelyRelationship, Configuration) locally.
-/
noncomputable
def M_func (S : Type) [Fintype S] (L : S → S → Prop) : ℕ :=
  -- 1. Define f: The function that maps a set X to the set of students loved by someone in X.
  let f : Set S → Set S := fun X => {y : S | ∃ x ∈ X, L x y}

  -- 2. Define Lovely Relationship (reachability)
  let LovelyRelationship (A B : Set S) : Prop := ∃ k : ℕ, f^[k] A = B

  -- 3. Define Mutually Lovely Relationship (symmetric reachability)
  let MutuallyLovelyRelationship (A B : Set S) : Prop :=
    LovelyRelationship A B ∨ LovelyRelationship B A

  -- 4. Type for indexed collection of subsets
  let Configuration (t : ℕ) := Fin t → Set S

  -- 5. Define the predicate for a Lovely Configuration
  let IsLovelyConfiguration (t : ℕ) (A : Configuration t) : Prop :=
    -- Distinctness condition
    (∀ i j : Fin t, i ≠ j → A i ≠ A j) ∧
    -- Mutually related condition
    (∀ i j : Fin t, i ≠ j → MutuallyLovelyRelationship (A i) (A j))

  -- 6. M is the supremum of possible sizes t
  sSup {t : ℕ | ∃ (A : Configuration t), IsLovelyConfiguration t A}

namespace PBAdvanced002Proof

private def HasWalk {S : Type} (L : S → S → Prop) : ℕ → S → S → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, HasWalk L k x z ∧ L z y

private lemma hasWalk_add {S : Type} {L : S → S → Prop} {a b : ℕ} {x y z : S}
    (h1 : HasWalk L a x y) (h2 : HasWalk L b y z) : HasWalk L (a + b) x z := by
  induction b generalizing z with
  | zero =>
    simp only [HasWalk] at h2
    subst h2
    simpa using h1
  | succ b ih =>
    rcases h2 with ⟨w, hw, hwy⟩
    exact ⟨w, ih hw, hwy⟩

private lemma hasWalk_mul {S : Type} {L : S → S → Prop} {d m : ℕ} {v : S}
    (h : HasWalk L d v v) : HasWalk L (d * m) v v := by
  induction m with
  | zero => simp [HasWalk]
  | succ m ih =>
    rw [Nat.mul_succ]
    exact hasWalk_add ih h

private def stepSet {S : Type} (L : S → S → Prop) (X : Set S) : Set S :=
  {y : S | ∃ x ∈ X, L x y}

private lemma mem_iterate_f_iff {S : Type} (L : S → S → Prop) (k : ℕ) (X : Set S) (y : S) :
    y ∈ (stepSet L)^[k] X ↔ ∃ x ∈ X, HasWalk L k x y := by
  induction k generalizing y with
  | zero =>
    simp [HasWalk]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · rintro ⟨z, hz, hzy⟩
      rw [ih z] at hz
      rcases hz with ⟨x, hx, hxz⟩
      exact ⟨x, hx, z, hxz, hzy⟩
    · rintro ⟨x, hx, z, hxz, hzy⟩
      exact ⟨z, (ih z).mpr ⟨x, hx, hxz⟩, hzy⟩

private lemma hasWalk_iff_seq {S : Type} {L : S → S → Prop} {k : ℕ} {x y : S} :
    HasWalk L k x y ↔
      ∃ w : Fin (k + 1) → S, w 0 = x ∧ w (Fin.last k) = y ∧
        ∀ i : Fin k, L (w i.castSucc) (w i.succ) := by
  induction k generalizing y with
  | zero =>
    constructor
    · intro h
      subst h
      exact ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨w, h0, hlast, _⟩
      simp [HasWalk, ← h0, ← hlast]
  | succ k ih =>
    constructor
    · rintro ⟨z, hxz, hzy⟩
      rcases (ih.mp hxz) with ⟨w, h0, hlast, hstep⟩
      refine ⟨Fin.snoc w y, ?_, ?_, ?_⟩
      · simpa [Fin.snoc_castSucc] using h0
      · simp
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast]
          exact hzy
        · intro j
          have hsc : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
          rw [Fin.snoc_castSucc, hsc, Fin.snoc_castSucc]
          exact hstep j
    · rintro ⟨w, h0, hlast, hstep⟩
      refine ⟨w (Fin.last k).castSucc, ?_, ?_⟩
      · apply ih.mpr
        refine ⟨fun i => w i.castSucc, h0, rfl, fun i => ?_⟩
        simpa using hstep i.castSucc
      · rw [← hlast]
        exact hstep (Fin.last k)

private lemma hasWalk_of_seq_sub {S : Type} {L : S → S → Prop} {k : ℕ}
    (w : Fin (k + 1) → S) (hstep : ∀ i : Fin k, L (w i.castSucc) (w i.succ))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    HasWalk L (b - a) (w ⟨a, by omega⟩) (w ⟨b, by omega⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [add_tsub_cancel_left]
  induction d with
  | zero => simp [HasWalk]
  | succ d ih =>
    refine ⟨w ⟨a + d, by omega⟩, ih (by omega) (by omega), ?_⟩
    have h := hstep ⟨a + d, by omega⟩
    simpa [Fin.castSucc, Fin.succ] using h

private def IsCycleSet {S : Type} (L : S → S → Prop) (C : Finset S) : Prop :=
  C.Nonempty ∧ ∀ v ∈ C, HasWalk L C.card v v

private lemma exists_cycleSet_of_walk_in {S : Type} [DecidableEq S] {L : S → S → Prop}
    {U : Finset S} {k : ℕ} (hk : U.card ≤ k)
    (w : Fin (k + 1) → S) (hstep : ∀ i : Fin k, L (w i.castSucc) (w i.succ))
    (hU : ∀ t : Fin (k + 1), w t ∈ U) :
    ∃ C : Finset S, C ⊆ U ∧ IsCycleSet L C := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, ∃ h : a + d ≤ k,
      w ⟨a, by omega⟩ = w ⟨a + d, by omega⟩ := by
    let g : Fin (k + 1) → U := fun t => ⟨w t, hU t⟩
    have hlt : Fintype.card U < Fintype.card (Fin (k + 1)) := by
      simp only [Fintype.card_coe, Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
    have hval : w i = w j := congrArg Subtype.val hEq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
    · exact ⟨j.val - i.val, by omega, i.val, by omega, by
        convert hval using 2; ext; dsimp; omega⟩
    · exact ⟨i.val - j.val, by omega, j.val, by omega, by
        convert hval.symm using 2; ext; dsimp; omega⟩
  let d := Nat.find hex
  have hd_spec := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨a, had, hwa⟩ := hd_spec.2
  have hd_min : ∀ d' < d, 0 < d' → ∀ a' : ℕ, ∀ h' : a' + d' ≤ k,
      w ⟨a', by omega⟩ ≠ w ⟨a' + d', by omega⟩ := by
    intro d' hd' hd'pos a' h' heq
    exact Nat.find_min hex hd' ⟨hd'pos, a', h', heq⟩
  let f : Fin d → S := fun t => w ⟨a + t.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ ht
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hd_min (t₂.val - t₁.val) (by omega) (by omega) (a + t₁.val) (by omega)
      apply this
      convert ht using 2; ext; dsimp; omega
    · have := hd_min (t₁.val - t₂.val) (by omega) (by omega) (a + t₂.val) (by omega)
      apply this
      convert ht.symm using 2; ext; dsimp; omega
  let C : Finset S := Finset.univ.image f
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hU _
  · exact ⟨f ⟨0, hd_pos⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  · intro v hv
    have hcard : C.card = d := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    rw [hcard]
    rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
    have hw1 : HasWalk L (d - t.val) (w ⟨a + t.val, by omega⟩) (w ⟨a + d, by omega⟩) := by
      have hsub := hasWalk_of_seq_sub w hstep (a := a + t.val) (b := a + d) (by omega) had
      have hlen : a + d - (a + t.val) = d - t.val := by omega
      rwa [hlen] at hsub
    have hw2 : HasWalk L t.val (w ⟨a, by omega⟩) (w ⟨a + t.val, by omega⟩) := by
      have hsub := hasWalk_of_seq_sub w hstep (a := a) (b := a + t.val) (by omega) (by omega)
      have hlen : a + t.val - a = t.val := by omega
      rwa [hlen] at hsub
    rw [← hwa] at hw1
    have hwalk := hasWalk_add hw1 hw2
    have heq : d - t.val + t.val = d := by omega
    rwa [heq] at hwalk

private lemma card_mul_succ_le_two_sum (D : Finset ℕ) (hpos : ∀ d ∈ D, 1 ≤ d) :
    D.card * (D.card + 1) ≤ 2 * ∑ d ∈ D, d := by
  classical
  induction hcard : D.card generalizing D with
  | zero => simp
  | succ c ih =>
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    let m := D.max' hne
    have hm_mem : m ∈ D := Finset.max'_mem D hne
    have hsub : D ⊆ Finset.Icc 1 m := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' D x hx⟩
    have hcard_le : D.card ≤ m := by
      calc D.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
        _ = m := by simp
    let D' := D.erase m
    have hD'_card : D'.card = c := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hih := ih D' (fun d hd => hpos d (Finset.mem_of_mem_erase hd)) hD'_card
    have hsum : ∑ d ∈ D, d = ∑ d ∈ D', d + m := by
      rw [← Finset.add_sum_erase D (fun d => d) hm_mem, add_comm]
    rw [hsum]
    have hm_ge : c + 1 ≤ m := by omega
    nlinarith

private lemma pow_four_le_two_pow (d : ℕ) : d ^ 4 ≤ 2 ^ (5 + d) := by
  by_cases h : d ≤ 8
  · interval_cases d <;> norm_num
  · push_neg at h
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases h8 : d ≤ 8
      · have hd : d = 8 := by omega
        subst hd
        norm_num
      · push_neg at h8
        have hih := ih h8
        have hstep : (d + 1) ^ 4 ≤ 2 * d ^ 4 := by
          have h1 : 9 ≤ d := h8
          have h2 : d ^ 3 ≥ 9 * d ^ 2 := by nlinarith
          have h3 : d ^ 2 ≥ 9 * d := by nlinarith
          nlinarith
        calc (d + 1) ^ 4 ≤ 2 * d ^ 4 := hstep
          _ ≤ 2 * 2 ^ (5 + d) := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (5 + (d + 1)) := by rw [← pow_succ', add_assoc]

private lemma prod_le_two_pow_49 (D : Finset ℕ) (hpos : ∀ d ∈ D, 1 ≤ d)
    (hsum : ∑ d ∈ D, d ≤ 120) :
    ∏ d ∈ D, d ≤ 2 ^ 49 := by
  have hcard_ineq : D.card * (D.card + 1) ≤ 240 := by
    have := card_mul_succ_le_two_sum D hpos
    omega
  have hcard_le : D.card ≤ 15 := by
    by_contra h
    push_neg at h
    nlinarith
  have hpow : (∏ d ∈ D, d) ^ 4 ≤ (2 ^ 49) ^ 4 := by
    calc (∏ d ∈ D, d) ^ 4
        = ∏ d ∈ D, d ^ 4 := by rw [Finset.prod_pow]
      _ ≤ ∏ d ∈ D, 2 ^ (5 + d) := Finset.prod_le_prod' (fun d _ => pow_four_le_two_pow d)
      _ = 2 ^ (∑ d ∈ D, (5 + d)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ (5 * D.card + ∑ d ∈ D, d) := by
          congr 1
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 ^ 196 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ 49) ^ 4 := by norm_num
  by_contra hgt
  push_neg at hgt
  have : (2 ^ 49) ^ 4 < (∏ d ∈ D, d) ^ 4 := Nat.pow_lt_pow_left hgt (by norm_num)
  omega

private lemma exists_good_period {S : Type} [Fintype S] (L : S → S → Prop)
    (h_card : Fintype.card S = 120) :
    ∃ P : ℕ, 1 ≤ P ∧ P ≤ 2 ^ 49 ∧
      ∀ (X : Set S) (k : ℕ), 120 ≤ k →
        (stepSet L)^[k] X ⊆ (stepSet L)^[k + P] X := by
  classical
  let Valid (F : Finset (Finset S)) : Prop :=
    (∀ C ∈ F, IsCycleSet L C) ∧ Set.PairwiseDisjoint (F : Set (Finset S)) id
  let allValid : Finset (Finset (Finset S)) := Finset.univ.filter Valid
  have hne : allValid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro C hC; simp at hC
    · simp
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image allValid Finset.card hne
  have hF_valid : Valid F := (Finset.mem_filter.mp hF_mem).2
  have hF_cyc := hF_valid.1
  have hF_disj := hF_valid.2
  let D : Finset ℕ := F.image Finset.card
  let P : ℕ := ∏ d ∈ D, d
  have hD_pos : ∀ d ∈ D, 1 ≤ d := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨C, hC, rfl⟩
    exact Finset.card_pos.mpr (hF_cyc C hC).1
  have hD_sum : ∑ d ∈ D, d ≤ 120 := by
    have hinj : ∀ d ∈ D, ∃ C ∈ F, C.card = d := fun d hd => Finset.mem_image.mp hd
    choose g hg_mem hg_card using hinj
    let F' : Finset (Finset S) := D.attach.image (fun d => g d.1 d.2)
    have hF'_sub : F' ⊆ F := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨d, _, rfl⟩
      exact hg_mem d.1 d.2
    have hsum_eq : ∑ d ∈ D, d = ∑ C ∈ F', C.card := by
      rw [← Finset.sum_attach D (fun d => d)]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun d _ => (hg_card d.1 d.2).symm
      · intro a _ b _ hab
        ext
        dsimp only at hab
        rw [← hg_card a.1 a.2, ← hg_card b.1 b.2, hab]
    have hsum_le : ∑ C ∈ F', C.card ≤ ∑ C ∈ F, C.card :=
      Finset.sum_le_sum_of_subset hF'_sub
    have hbi : (F.biUnion id).card = ∑ C ∈ F, C.card := Finset.card_biUnion hF_disj
    have hle120 : (F.biUnion id).card ≤ 120 := by
      rw [← h_card]
      exact Finset.card_le_univ _
    omega
  have hP_pos : 1 ≤ P := Finset.one_le_prod' hD_pos
  have hP_le : P ≤ 2 ^ 49 := prod_le_two_pow_49 D hD_pos hD_sum
  refine ⟨P, hP_pos, hP_le, ?_⟩
  intro X k hk y hy
  rw [mem_iterate_f_iff] at hy ⊢
  rcases hy with ⟨x, hx, hwalk⟩
  rcases hasWalk_iff_seq.mp hwalk with ⟨w, h0, hlast, hstep⟩
  let B : Finset S := F.biUnion id
  let U : Finset S := Finset.univ \ B
  have hhits : ∃ t : Fin (k + 1), w t ∈ B := by
    by_contra hall
    push_neg at hall
    have hU : ∀ t : Fin (k + 1), w t ∈ U := fun t =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hall t⟩
    have hU_card : U.card ≤ k := by
      have : U.card ≤ Fintype.card S := Finset.card_le_univ U
      omega
    obtain ⟨C, hCU, hC_cyc⟩ := exists_cycleSet_of_walk_in hU_card w hstep hU
    have hC_disj : ∀ C' ∈ F, Disjoint C C' := by
      intro C' hC'
      rw [Finset.disjoint_left]
      intro v hv hv'
      have hvU : v ∈ U := hCU hv
      have hvB : v ∈ B := Finset.mem_biUnion.mpr ⟨C', hC', hv'⟩
      exact (Finset.mem_sdiff.mp hvU).2 hvB
    have hC_not_mem : C ∉ F := by
      intro hmem
      have hd := hC_disj C hmem
      obtain ⟨v, hv⟩ := hC_cyc.1
      exact Finset.disjoint_left.mp hd hv hv
    have hFins : insert C F ∈ allValid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro C' hC'
        rcases Finset.mem_insert.mp hC' with rfl | hC'
        · exact hC_cyc
        · exact hF_cyc C' hC'
      · rw [Finset.coe_insert]
        exact Set.PairwiseDisjoint.insert hF_disj (fun C' hC' _ => hC_disj C' hC')
    have hle := hF_max (insert C F) hFins
    rw [Finset.card_insert_of_notMem hC_not_mem] at hle
    omega
  obtain ⟨t, htB⟩ := hhits
  rcases Finset.mem_biUnion.mp htB with ⟨C, hC_mem, hwtC⟩
  have hC_dvd : C.card ∣ P :=
    Finset.dvd_prod_of_mem (fun d => d) (Finset.mem_image_of_mem Finset.card hC_mem)
  obtain ⟨q, hq⟩ := hC_dvd
  have hloop : HasWalk L P (w t) (w t) := by
    rw [hq]
    exact hasWalk_mul ((hF_cyc C hC_mem).2 (w t) hwtC)
  have h1 : HasWalk L t.val x (w t) := by
    have := hasWalk_of_seq_sub w hstep (a := 0) (b := t.val) (Nat.zero_le _) (by omega)
    simpa [h0] using this
  have h2 : HasWalk L (k - t.val) (w t) y := by
    have := hasWalk_of_seq_sub w hstep (a := t.val) (b := k) (by omega) (le_refl k)
    simpa [← hlast, Fin.last] using this
  have h12 : HasWalk L (t.val + P + (k - t.val)) x y :=
    hasWalk_add (hasWalk_add h1 hloop) h2
  have hlen : t.val + P + (k - t.val) = k + P := by omega
  rw [hlen] at h12
  exact ⟨x, hx, h12⟩

private lemma exists_orbit_bound {S : Type} [Fintype S] (L : S → S → Prop)
    (h_card : Fintype.card S = 120) :
    ∃ M : ℕ, M ≤ 2 ^ 70 ∧
      ∀ (X : Set S) (k : ℕ),
        ∃ k' : ℕ, k' < M ∧ (stepSet L)^[k'] X = (stepSet L)^[k] X := by
  classical
  obtain ⟨P, hP_pos, hP_le, hmono⟩ := exists_good_period L h_card
  let M : ℕ := 120 + 121 * P
  have hM_le : M ≤ 2 ^ 70 := by
    have : 2 ^ 49 * 121 + 120 ≤ 2 ^ 70 := by norm_num
    omega
  refine ⟨M, hM_le, ?_⟩
  intro X k
  let f : Set S → Set S := stepSet L
  let g : ℕ → Finset S := fun m => (f^[120 + m * P] X).toFinset
  have hg_mono : ∀ m : ℕ, g m ⊆ g (m + 1) := by
    intro m x hx
    simp only [g, Set.mem_toFinset] at hx ⊢
    have hsub := hmono X (120 + m * P) (by omega)
    have heq : 120 + (m + 1) * P = 120 + m * P + P := by ring
    rw [heq]
    exact hsub hx
  have hex_eq : ∃ m : ℕ, m ≤ 120 ∧ g m = g (m + 1) := by
    by_contra hall
    push_neg at hall
    have hcard_ge : ∀ m : ℕ, m ≤ 121 → m ≤ (g m).card := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt : g m ⊂ g (m + 1) := ssubset_iff_subset_ne.mpr ⟨hg_mono m, hall m (by omega)⟩
        have hcard_lt := Finset.card_lt_card hlt
        have := ih (by omega)
        omega
    have h121 := hcard_ge 121 (le_refl 121)
    have hle120 : (g 121).card ≤ 120 := by
      rw [← h_card]
      exact Finset.card_le_univ _
    omega
  obtain ⟨m, hm_le, hgm⟩ := hex_eq
  have hset_eq : f^[120 + m * P] X = f^[120 + m * P + P] X := by
    have h1 : (f^[120 + m * P] X).toFinset = (f^[120 + m * P + P] X).toFinset := by
      have heq : 120 + (m + 1) * P = 120 + m * P + P := by ring
      simpa [g, heq] using hgm
    ext x
    have := Finset.ext_iff.mp h1 x
    simpa only [Set.mem_toFinset] using this
  have hper : ∀ j : ℕ, 120 + m * P ≤ j → f^[j + P] X = f^[j] X := by
    intro j hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    have heq1 : 120 + m * P + r + P = r + (120 + m * P + P) := by omega
    have heq2 : 120 + m * P + r = r + (120 + m * P) := by omega
    rw [heq1, heq2, Function.iterate_add_apply f r (120 + m * P + P),
      Function.iterate_add_apply f r (120 + m * P), ← hset_eq]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < M
    · exact ⟨k, hk, rfl⟩
    · push_neg at hk
      have hge : 120 + m * P ≤ k - P := by
        have : m * P ≤ 120 * P := Nat.mul_le_mul_right P hm_le
        omega
      have hklt : k - P < k := by omega
      obtain ⟨k', hk', heq⟩ := ih (k - P) hklt
      refine ⟨k', hk', ?_⟩
      rw [heq]
      have hkp : k - P + P = k := by omega
      rw [← hper (k - P) hge, hkp]

private lemma exists_source_in_finset
    {S : Type} (f : Set S → Set S) {t : ℕ} (A : Fin t → Set S)
    (hmut : ∀ i j : Fin t, i ≠ j → (∃ k : ℕ, f^[k] (A i) = A j) ∨ (∃ k : ℕ, f^[k] (A j) = A i))
    (s : Finset (Fin t)) (hs : s.Nonempty) :
    ∃ i₀ ∈ s, ∀ j ∈ s, ∃ k : ℕ, f^[k] (A i₀) = A j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    by_cases hsne : s.Nonempty
    · obtain ⟨i₀, hi₀s, hi₀⟩ := ih hsne
      have hne : a ≠ i₀ := fun h => ha (h ▸ hi₀s)
      rcases hmut a i₀ hne with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact ⟨0, rfl⟩
        · obtain ⟨k', hk'⟩ := hi₀ j hjs
          exact ⟨k' + k, by rw [Function.iterate_add_apply, hk, hk']⟩
      · refine ⟨i₀, Finset.mem_insert_of_mem hi₀s, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact ⟨k, hk⟩
        · exact hi₀ j hjs
    · rw [Finset.not_nonempty_iff_eq_empty] at hsne
      subst hsne
      exact ⟨a, Finset.mem_singleton_self a, fun j hj => by
        rw [Finset.mem_singleton.mp hj]; exact ⟨0, rfl⟩⟩

end PBAdvanced002Proof

-- The main claim: M(f) <= 2^70 when the number of students is 120.
theorem PBAdvanced002 {S : Type} [Fintype S] {L : S → S → Prop} (h_card : Fintype.card S = 120) :
  M_func S L ≤ 2^70 := by
  classical
  unfold M_func
  dsimp only
  apply csSup_le
  · refine ⟨0, Fin.elim0, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
  · rintro t ⟨A, hdist, hmut⟩
    by_cases ht : t = 0
    · omega
    · haveI : Nonempty (Fin t) := ⟨⟨0, Nat.pos_of_ne_zero ht⟩⟩
      let f : Set S → Set S := fun X => {y : S | ∃ x ∈ X, L x y}
      obtain ⟨i₀, _, hi₀⟩ := PBAdvanced002Proof.exists_source_in_finset f A hmut Finset.univ Finset.univ_nonempty
      obtain ⟨M, hM_le, hM⟩ := PBAdvanced002Proof.exists_orbit_bound L h_card
      have hreach : ∀ j : Fin t, ∃ k' : Fin M, f^[k'.val] (A i₀) = A j := by
        intro j
        obtain ⟨k, hk⟩ := hi₀ j (Finset.mem_univ j)
        obtain ⟨k', hk'M, hk'eq⟩ := hM (A i₀) k
        exact ⟨⟨k', hk'M⟩, hk'eq.trans hk⟩
      choose g hg using hreach
      have hginj : Function.Injective g := by
        intro j₁ j₂ hgj
        by_contra hne
        have heq : A j₁ = A j₂ := by rw [← hg j₁, ← hg j₂, hgj]
        exact hdist j₁ j₂ hne heq
      have htle : t ≤ M := by
        have := Fintype.card_le_of_injective g hginj
        simpa using this
      exact le_trans htle hM_le
