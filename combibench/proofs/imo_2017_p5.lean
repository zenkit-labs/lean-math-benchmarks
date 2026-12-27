import Mathlib

open Equiv Finset

private lemma exists_noninterleaving_pairs {L : ℕ} (hL : 0 < L) (col : Fin L → ℕ) :
    ∀ (k : ℕ) (C : Finset ℕ) (P : Finset (Fin L)),
      C.card = k →
      (∀ c ∈ C, C.card + 1 ≤ (P.filter (fun p => col p = c)).card) →
      ∃ a b : ℕ → Fin L,
        (∀ c ∈ C, a c ∈ P ∧ b c ∈ P ∧ a c < b c ∧ col (a c) = c ∧ col (b c) = c) ∧
        (∀ c ∈ C, ∀ d ∈ C,
          ¬ (a c < a d ∧ a d < b c) ∧ ¬ (a c < b d ∧ b d < b c)) := by
  intro k
  induction k with
  | zero =>
    intro C P hC _
    have hCe : C = ∅ := Finset.card_eq_zero.mp hC
    subst hCe
    exact ⟨fun _ => ⟨0, hL⟩, fun _ => ⟨0, hL⟩, by simp, by simp⟩
  | succ k ih =>
    intro C P hC hcount
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    let PC : Finset (Fin L) := P.filter (fun p => col p ∈ C)
    let Srep : Finset (Fin L) := PC.filter (fun q => ∃ p ∈ PC, p < q ∧ col p = col q)
    have hSrep_ne : Srep.Nonempty := by
      obtain ⟨c, hc⟩ := hCne
      have h2 : 1 < (P.filter (fun p => col p = c)).card := by
        have := hcount c hc
        omega
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h2
      simp only [Finset.mem_filter] at hp₁ hp₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp₂.1, by rw [hp₂.2]; exact hc⟩,
          ⟨p₁, Finset.mem_filter.mpr ⟨hp₁.1, by rw [hp₁.2]; exact hc⟩, hlt, by rw [hp₁.2, hp₂.2]⟩⟩⟩
      · refine ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp₁.1, by rw [hp₁.2]; exact hc⟩,
          ⟨p₂, Finset.mem_filter.mpr ⟨hp₂.1, by rw [hp₂.2]; exact hc⟩, hlt, by rw [hp₁.2, hp₂.2]⟩⟩⟩
    let q₀ : Fin L := Srep.min' hSrep_ne
    have hq₀_mem : q₀ ∈ Srep := Finset.min'_mem Srep hSrep_ne
    have hq₀_PC : q₀ ∈ PC := (Finset.mem_filter.mp hq₀_mem).1
    have hq₀_P : q₀ ∈ P := (Finset.mem_filter.mp hq₀_PC).1
    have hc₀_mem : col q₀ ∈ C := (Finset.mem_filter.mp hq₀_PC).2
    obtain ⟨p₀, hp₀_PC, hp₀_lt, hp₀_col⟩ := (Finset.mem_filter.mp hq₀_mem).2
    have hp₀_P : p₀ ∈ P := (Finset.mem_filter.mp hp₀_PC).1
    let c₀ : ℕ := col q₀
    let C' : Finset ℕ := C.erase c₀
    let P' : Finset (Fin L) := P.filter (fun p => q₀ < p)
    have hC'_card : C'.card = k := by
      rw [Finset.card_erase_of_mem hc₀_mem, hC]
      omega
    have hcount' : ∀ c ∈ C', C'.card + 1 ≤ (P'.filter (fun p => col p = c)).card := by
      intro c hc'
      have hc_ne : c ≠ c₀ := (Finset.mem_erase.mp hc').1
      have hc_C : c ∈ C := (Finset.mem_erase.mp hc').2
      let A := P.filter (fun p => col p = c)
      let A_le := A.filter (fun p => p ≤ q₀)
      let A_gt := A.filter (fun p => q₀ < p)
      have hsplit : A_le.card + A_gt.card = A.card := by
        have hdisj : Disjoint A_le A_gt := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [A_le, A_gt, Finset.mem_filter] at hx₁ hx₂
          exact not_lt_of_ge hx₁.2 hx₂.2
        have hunion : A_le ∪ A_gt = A := by
          ext x
          simp only [A_le, A_gt, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            rcases le_or_gt x q₀ with h | h
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hle1 : A_le.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        by_contra hne
        simp only [A_le, A, Finset.mem_filter] at hx hy
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hy_lt : y < q₀ := lt_of_le_of_ne hy.2 (fun h => hc_ne (by rw [← hy.1.2, h]))
          have hy_Srep : y ∈ Srep :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy.1.1, by rw [hy.1.2]; exact hc_C⟩,
              ⟨x, Finset.mem_filter.mpr ⟨hx.1.1, by rw [hx.1.2]; exact hc_C⟩, hlt, by rw [hx.1.2, hy.1.2]⟩⟩
          exact not_le_of_gt hy_lt (Finset.min'_le Srep y hy_Srep)
        · have hx_lt : x < q₀ := lt_of_le_of_ne hx.2 (fun h => hc_ne (by rw [← hx.1.2, h]))
          have hx_Srep : x ∈ Srep :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx.1.1, by rw [hx.1.2]; exact hc_C⟩,
              ⟨y, Finset.mem_filter.mpr ⟨hy.1.1, by rw [hy.1.2]; exact hc_C⟩, hlt, by rw [hx.1.2, hy.1.2]⟩⟩
          exact not_le_of_gt hx_lt (Finset.min'_le Srep x hx_Srep)
      have hAgt_eq : P'.filter (fun p => col p = c) = A_gt := by
        ext x
        simp only [P', A_gt, A, Finset.mem_filter]
        tauto
      rw [hAgt_eq]
      have hAcard : C.card + 1 ≤ A.card := hcount c hc_C
      omega
    obtain ⟨a', b', hab', hno'⟩ := ih C' P' hC'_card hcount'
    classical
    refine ⟨fun c => if c = c₀ then p₀ else a' c, fun c => if c = c₀ then q₀ else b' c, ?_, ?_⟩
    · intro c hc
      by_cases hcc : c = c₀
      · subst hcc
        simp only [↓reduceIte]
        exact ⟨hp₀_P, hq₀_P, hp₀_lt, hp₀_col, rfl⟩
      · simp only [hcc, ↓reduceIte]
        have hc' : c ∈ C' := Finset.mem_erase.mpr ⟨hcc, hc⟩
        obtain ⟨haP', hbP', hlt, hac, hbc⟩ := hab' c hc'
        exact ⟨(Finset.mem_filter.mp haP').1, (Finset.mem_filter.mp hbP').1, hlt, hac, hbc⟩
    · intro c hc d hd
      by_cases hcc : c = c₀ <;> by_cases hdd : d = c₀
      · subst hcc; subst hdd
        simp only [↓reduceIte]
        exact ⟨fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.2⟩
      · subst hcc
        simp only [↓reduceIte, hdd]
        have hd' : d ∈ C' := Finset.mem_erase.mpr ⟨hdd, hd⟩
        obtain ⟨haP', hbP', _, _, _⟩ := hab' d hd'
        have ha_gt : q₀ < a' d := (Finset.mem_filter.mp haP').2
        have hb_gt : q₀ < b' d := (Finset.mem_filter.mp hbP').2
        exact ⟨fun h => not_lt_of_gt ha_gt h.2, fun h => not_lt_of_gt hb_gt h.2⟩
      · subst hdd
        simp only [↓reduceIte, hcc]
        have hc' : c ∈ C' := Finset.mem_erase.mpr ⟨hcc, hc⟩
        obtain ⟨haP', _, _, _, _⟩ := hab' c hc'
        have ha_gt : q₀ < a' c := (Finset.mem_filter.mp haP').2
        exact ⟨fun h => not_lt_of_gt (lt_trans hp₀_lt ha_gt) h.1,
               fun h => not_lt_of_gt ha_gt h.1⟩
      · simp only [hcc, hdd, ↓reduceIte]
        exact hno' c (Finset.mem_erase.mpr ⟨hcc, hc⟩) d (Finset.mem_erase.mpr ⟨hdd, hd⟩)

/--
An integer $N \ge 2$ is given. A collection of $N(N + 1)$ soccer players, no two of whom are of the same height, stand in a row. Sir Alex wants to remove $N(N - 1)$ players from this row leaving a new row of $2N$ players in which the following $N$ conditions hold: ($1$) no one stands between the two tallest players, ($2$) no one stands between the third and fourth tallest players, $\cdots$ ($N$) no one stands between the two shortest players. Show that this is always possible.
-/
theorem imo_2017_p5 (N : ℕ) (h_N : N ≥ 2) (height : Perm (Fin (N * (N + 1)))) :
    ∃ kept : Fin (2 * N) ↪o Fin (N * (N + 1)),
    -- For any i, j, such that the ith kept player in the line has an even number kept players shorter than them
    ∀ i j, Even #{l | height (kept l) < height (kept i)} →
      -- and the jth kept player has one more kept player shorter than them
      #{l | height (kept l) < height (kept i)} + 1 = #{l | height (kept l) < height (kept j)} →
        -- There is no kept player between the ith and jth kept players
         (¬ ∃ k, (i < k ∧ k < j) ∨ (j < k ∧ k < i)) := by
  let L := N * (N + 1)
  let col : Fin L → ℕ := fun p => (height p).val / (N + 1)
  have hcount : ∀ c ∈ Finset.range N, (Finset.range N).card + 1 ≤
      ((Finset.univ : Finset (Fin L)).filter (fun p => col p = c)).card := by
    intro c hc
    rw [Finset.mem_range] at hc
    rw [Finset.card_range]
    let f : Fin (N + 1) → Fin L := fun r =>
      height.symm ⟨c * (N + 1) + r.val, by
        have hr := r.isLt
        have : (c + 1) * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right (N + 1) (by omega)
        linarith⟩
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ h
      have h' := height.symm.injective h
      have hval : c * (N + 1) + r₁.val = c * (N + 1) + r₂.val := congrArg Fin.val h'
      exact Fin.ext (by omega)
    have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset (Fin L)).filter (fun p => col p = c) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, col, f, Equiv.apply_symm_apply]
      have hr := r.isLt
      have hpos : 0 < N + 1 := by omega
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
    calc N + 1 = (Finset.univ : Finset (Fin (N + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin L)).filter (fun p => col p = c)).card := Finset.card_le_card hsub
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  obtain ⟨a, b, hab, hno⟩ := exists_noninterleaving_pairs hL col N (Finset.range N) Finset.univ (Finset.card_range N) hcount
  let K : Finset (Fin L) := (Finset.range N).biUnion (fun c => {a c, b c})
  have hpair_disj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (fun c => ({a c, b c} : Finset (Fin L))) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h₁ : col x = c₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁
      rcases hx₁ with rfl | rfl
      · exact (hab c₁ (Finset.mem_coe.mp hc₁)).2.2.2.1
      · exact (hab c₁ (Finset.mem_coe.mp hc₁)).2.2.2.2
    have h₂ : col x = c₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂
      rcases hx₂ with rfl | rfl
      · exact (hab c₂ (Finset.mem_coe.mp hc₂)).2.2.2.1
      · exact (hab c₂ (Finset.mem_coe.mp hc₂)).2.2.2.2
    exact hne (h₁.symm.trans h₂)
  have hKcard : K.card = 2 * N := by
    rw [Finset.card_biUnion hpair_disj]
    have h2 : ∀ c ∈ Finset.range N, ({a c, b c} : Finset (Fin L)).card = 2 := by
      intro c hc
      exact Finset.card_pair (ne_of_lt (hab c hc).2.2.1)
    rw [Finset.sum_congr rfl h2]
    simp [mul_comm]
  let kept : Fin (2 * N) ↪o Fin L := K.orderEmbOfFin hKcard
  refine ⟨kept, ?_⟩
  have hkept_mem : ∀ l : Fin (2 * N), kept l ∈ K := fun l => Finset.orderEmbOfFin_mem K hKcard l
  have hkept_bij : ∀ x ∈ K, ∃ l : Fin (2 * N), kept l = x := by
    intro x hx
    have : x ∈ Set.range kept := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  have hcount_eq : ∀ i : Fin (2 * N),
      #{l | height (kept l) < height (kept i)} = (K.filter (fun y => height y < height (kept i))).card := by
    intro i
    have hset : (Finset.univ.filter (fun l : Fin (2 * N) => height (kept l) < height (kept i))).image kept =
        K.filter (fun y => height y < height (kept i)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨hkept_mem l, hl⟩
      · rintro ⟨hyK, hylt⟩
        obtain ⟨l, rfl⟩ := hkept_bij y hyK
        exact ⟨l, hylt, rfl⟩
    rw [← hset, Finset.card_image_of_injective _ kept.injective]
  have hrank_cases : ∀ x ∈ K,
      (K.filter (fun y => height y < height x)).card = 2 * col x ∨
      (K.filter (fun y => height y < height x)).card = 2 * col x + 1 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxpair⟩
    have hcolx : col x = c := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
      rcases hxpair with rfl | rfl
      · exact (hab c hc).2.2.2.1
      · exact (hab c hc).2.2.2.2
    rw [hcolx]
    let B_lt : Finset (Fin L) := (Finset.range c).biUnion (fun d => {a d, b d})
    have hBlt_card : B_lt.card = 2 * c := by
      have hsub : (Finset.range c : Set ℕ) ⊆ (Finset.range N : Set ℕ) := by
        intro d hd
        simp only [Finset.mem_coe, Finset.mem_range] at hd ⊢
        have := Finset.mem_range.mp hc
        omega
      rw [Finset.card_biUnion (hpair_disj.subset hsub)]
      have h2 : ∀ d ∈ Finset.range c, ({a d, b d} : Finset (Fin L)).card = 2 := by
        intro d hd
        have hdN : d ∈ Finset.range N := Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hd) (Finset.mem_range.mp hc))
        exact Finset.card_pair (ne_of_lt (hab d hdN).2.2.1)
      rw [Finset.sum_congr rfl h2]
      simp [mul_comm]
    have hcol_of_K : ∀ y ∈ K, ∀ d, y ∈ ({a d, b d} : Finset (Fin L)) → d ∈ Finset.range N → col y = d := by
      intro y _ d hy hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (hab d hd).2.2.2.1
      · exact (hab d hd).2.2.2.2
    have hlt_imp : ∀ y ∈ K, col y < c → height y < height x := by
      intro y _ hlt
      change (height y).val < (height x).val
      have : (height y).val / (N + 1) < (height x).val / (N + 1) := by
        simpa [col, hcolx] using hlt
      by_contra hge
      push_neg at hge
      exact not_le_of_gt this (Nat.div_le_div_right hge)
    have hgt_imp : ∀ y ∈ K, c < col y → ¬ (height y < height x) := by
      intro y _ hgt hlt
      have h1 : (height y).val < (height x).val := hlt
      have h2 : (height x).val / (N + 1) < (height y).val / (N + 1) := by
        simpa [col, hcolx] using hgt
      exact not_le_of_gt h2 (Nat.div_le_div_right (le_of_lt h1))
    let other : Fin L := if x = a c then b c else a c
    have hother_K : other ∈ K := by
      refine Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩
      dsimp only [other]
      split_ifs <;> simp
    have hother_not_Blt : other ∉ B_lt := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨d, hd, hpair⟩
      have hdN : d ∈ Finset.range N := Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hd) (Finset.mem_range.mp hc))
      have hcol_o : col other = c := by
        dsimp only [other]
        split_ifs
        · exact (hab c hc).2.2.2.2
        · exact (hab c hc).2.2.2.1
      have hcol_d : col other = d := hcol_of_K other hother_K d hpair hdN
      have := Finset.mem_range.mp hd
      omega
    have hpair_eq : ∀ y ∈ ({a c, b c} : Finset (Fin L)), y = x ∨ y = other := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hxpair
      dsimp only [other]
      rcases hxpair with rfl | rfl
      · simp only [↓reduceIte]; exact hy
      · have hne : b c ≠ a c := ne_of_gt (hab c hc).2.2.1
        simp only [hne, ↓reduceIte]; tauto
    by_cases hoth : height other < height x
    · right
      have heq : K.filter (fun y => height y < height x) = insert other B_lt := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hyK, hylt⟩
          rcases Finset.mem_biUnion.mp hyK with ⟨d, hdN, hypair⟩
          have hcold : col y = d := hcol_of_K y hyK d hypair hdN
          rcases lt_trichotomy d c with hlt | rfl | hgt
          · exact Or.inr (Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hlt, hypair⟩)
          · rcases hpair_eq y hypair with rfl | rfl
            · exact absurd hylt (lt_irrefl _)
            · exact Or.inl rfl
          · exact absurd hylt (hgt_imp y hyK (by omega))
        · rintro (rfl | hyBlt)
          · exact ⟨hother_K, hoth⟩
          · rcases Finset.mem_biUnion.mp hyBlt with ⟨d, hd, hypair⟩
            have hdN : d ∈ Finset.range N := Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hd) (Finset.mem_range.mp hc))
            have hyK : y ∈ K := Finset.mem_biUnion.mpr ⟨d, hdN, hypair⟩
            exact ⟨hyK, hlt_imp y hyK (by rw [hcol_of_K y hyK d hypair hdN]; exact Finset.mem_range.mp hd)⟩
      rw [heq, Finset.card_insert_of_notMem hother_not_Blt, hBlt_card]
    · left
      have heq : K.filter (fun y => height y < height x) = B_lt := by
        ext y
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hyK, hylt⟩
          rcases Finset.mem_biUnion.mp hyK with ⟨d, hdN, hypair⟩
          have hcold : col y = d := hcol_of_K y hyK d hypair hdN
          rcases lt_trichotomy d c with hlt | rfl | hgt
          · exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hlt, hypair⟩
          · rcases hpair_eq y hypair with rfl | rfl
            · exact absurd hylt (lt_irrefl _)
            · exact absurd hylt hoth
          · exact absurd hylt (hgt_imp y hyK (by omega))
        · intro hyBlt
          rcases Finset.mem_biUnion.mp hyBlt with ⟨d, hd, hypair⟩
          have hdN : d ∈ Finset.range N := Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hd) (Finset.mem_range.mp hc))
          have hyK : y ∈ K := Finset.mem_biUnion.mpr ⟨d, hdN, hypair⟩
          exact ⟨hyK, hlt_imp y hyK (by rw [hcol_of_K y hyK d hypair hdN]; exact Finset.mem_range.mp hd)⟩
      rw [heq, hBlt_card]
  intro i j heven hsucc
  rw [hcount_eq i] at heven hsucc
  rw [hcount_eq j] at hsucc
  have hri := hrank_cases (kept i) (hkept_mem i)
  have hrj := hrank_cases (kept j) (hkept_mem j)
  have hcol_eq : col (kept i) = col (kept j) := by
    rcases heven with ⟨m, hm⟩
    omega
  have hij_ne : i ≠ j := by
    intro h; subst h; omega
  have hkept_ne : kept i ≠ kept j := fun h => hij_ne (kept.injective h)
  rcases Finset.mem_biUnion.mp (hkept_mem i) with ⟨ci, hci, hi_pair⟩
  rcases Finset.mem_biUnion.mp (hkept_mem j) with ⟨cj, hcj, hj_pair⟩
  have hci_eq : col (kept i) = ci := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_pair
    rcases hi_pair with h | h <;> rw [h]
    · exact (hab ci hci).2.2.2.1
    · exact (hab ci hci).2.2.2.2
  have hcj_eq : col (kept j) = cj := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_pair
    rcases hj_pair with h | h <;> rw [h]
    · exact (hab cj hcj).2.2.2.1
    · exact (hab cj hcj).2.2.2.2
  have hc_eq : ci = cj := by omega
  subst hc_eq
  rintro ⟨k, hbet⟩
  have hk_bet : a ci < kept k ∧ kept k < b ci := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_pair hj_pair
    rcases hbet with ⟨hik, hkj⟩ | ⟨hjk, hki⟩
    · have h1 : kept i < kept k := kept.strictMono hik
      have h2 : kept k < kept j := kept.strictMono hkj
      rcases hi_pair with hi_eq | hi_eq <;> rcases hj_pair with hj_eq | hj_eq
      · exact absurd (hi_eq.trans hj_eq.symm) hkept_ne
      · rw [hi_eq] at h1; rw [hj_eq] at h2; exact ⟨h1, h2⟩
      · rw [hi_eq] at h1; rw [hj_eq] at h2
        exact absurd (lt_trans h1 h2) (not_lt_of_gt (hab ci hci).2.2.1)
      · exact absurd (hi_eq.trans hj_eq.symm) hkept_ne
    · have h1 : kept j < kept k := kept.strictMono hjk
      have h2 : kept k < kept i := kept.strictMono hki
      rcases hi_pair with hi_eq | hi_eq <;> rcases hj_pair with hj_eq | hj_eq
      · exact absurd (hi_eq.trans hj_eq.symm) hkept_ne
      · rw [hj_eq] at h1; rw [hi_eq] at h2
        exact absurd (lt_trans h1 h2) (not_lt_of_gt (hab ci hci).2.2.1)
      · rw [hj_eq] at h1; rw [hi_eq] at h2; exact ⟨h1, h2⟩
      · exact absurd (hi_eq.trans hj_eq.symm) hkept_ne
  rcases Finset.mem_biUnion.mp (hkept_mem k) with ⟨d, hd, hk_pair⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk_pair
  rcases hk_pair with hk_eq | hk_eq
  · rw [hk_eq] at hk_bet
    exact (hno ci hci d hd).1 hk_bet
  · rw [hk_eq] at hk_bet
    exact (hno ci hci d hd).2 hk_bet
