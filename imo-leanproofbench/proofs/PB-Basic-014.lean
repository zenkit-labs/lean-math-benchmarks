import Mathlib

-- In Shoreline Amphitheatre, 2024 Googlers each hold up to five flags of various colors. Any group of three Googlers will always have at least two people holding flags of the same color. Prove that one specific flag color is held by at least 200 Googlers.

variable (Googler Color : Type) (flags : Googler → Finset Color)

-- the main condition: Any group of three Googlers will always have at least two people holding flags of the same color
def tripleCond : Prop :=
  ∀ triple : Finset Googler, triple.card = 3 →
    ∃ g1 ∈ triple, ∃ g2 ∈ triple, g1 ≠ g2 ∧ ¬ Disjoint (flags g1) (flags g2)

theorem PBBasic014
    -- there are 2024 Googlers
    (num_googlers : Googler ≃ Fin 2024)
    -- each holding flags of up to 5 colors
    (num_flags : ∀ googler, (flags googler).card ≤ 5)
    (cond : tripleCond Googler Color flags) :
    -- one specific flag color is held by at least 200 Googlers.
    ∃ color : Color, Nat.card {g : Googler | color ∈ flags g } ≥ 200 := by
  classical
  letI : Fintype Googler := Fintype.ofEquiv (Fin 2024) num_googlers.symm
  have hU : (Finset.univ : Finset Googler).card = 2024 := by
    rw [Finset.card_univ]
    simpa using Fintype.card_congr num_googlers
  have hholder : ∀ c : Color,
      (Finset.univ.filter (fun g : Googler => c ∈ flags g)).card =
        Nat.card {g : Googler | c ∈ flags g} := by
    intro c
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  by_contra hgoal
  push_neg at hgoal
  have hbound : ∀ c : Color, Nat.card {g : Googler | c ∈ flags g} ≤ 199 := by
    intro c
    have := hgoal c
    omega

  -- some Googler must hold a flag
  have hex : ∃ g : Googler, (flags g).Nonempty := by
    by_contra hne
    have hempty : ∀ g : Googler, flags g = ∅ := by
      intro g
      ext c
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      exact hne ⟨g, ⟨c, hc⟩⟩
    obtain ⟨triple, htsub, hcard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset Googler)) (n := 3) (by omega)
    obtain ⟨a, ha, b, hb, hab, hdisj⟩ := cond triple hcard
    rw [hempty a, hempty b] at hdisj
    exact hdisj (by simp)
  obtain ⟨g, hgne⟩ := hex
  have hg_self : ¬ Disjoint (flags g) (flags g) := by
    rw [Finset.not_disjoint_iff]
    obtain ⟨c, hc⟩ := hgne
    exact ⟨c, hc, hc⟩

  let D : Finset Googler :=
    Finset.univ.filter (fun h : Googler => Disjoint (flags h) (flags g))
  let ND : Finset Googler :=
    Finset.univ.filter (fun h : Googler => ¬ Disjoint (flags h) (flags g))

  have hsplit : D.card + ND.card = 2024 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Googler))
      (p := fun h : Googler => Disjoint (flags h) (flags g))
    rw [hU] at h
    simpa [D, ND] using h

  have hNDsub : ND ⊆ (flags g).biUnion
      (fun c : Color => Finset.univ.filter (fun h : Googler => c ∈ flags h)) := by
    intro h hh
    simp only [ND, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rw [Finset.not_disjoint_iff] at hh
    obtain ⟨c, hch, hcg⟩ := hh
    exact Finset.mem_biUnion.mpr
      ⟨c, hcg, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hch⟩

  have hNDcard : ND.card ≤ 995 := by
    calc
      ND.card ≤ ((flags g).biUnion
          (fun c : Color => Finset.univ.filter (fun h : Googler => c ∈ flags h))).card :=
        Finset.card_le_card hNDsub
      _ ≤ ∑ c ∈ flags g, (Finset.univ.filter (fun h : Googler => c ∈ flags h)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ c ∈ flags g, 199 := by
        refine Finset.sum_le_sum ?_
        intro c hc
        rw [hholder c]
        exact hbound c
      _ = (flags g).card * 199 := by simp
      _ ≤ 5 * 199 := by
        gcongr
        exact num_flags g
      _ = 995 := by norm_num

  have hDcard : 1029 ≤ D.card := by omega
  obtain ⟨h0, h0D⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  have h0Dp : Disjoint (flags h0) (flags g) :=
    (Finset.mem_filter.mp h0D).2

  have hpair : ∀ {h1 h2 : Googler}, h1 ∈ D → h2 ∈ D → h1 ≠ h2 →
      ¬ Disjoint (flags h1) (flags h2) := by
    intro h1 h2 h1D h2D h12
    have h1Dp : Disjoint (flags h1) (flags g) := (Finset.mem_filter.mp h1D).2
    have h2Dp : Disjoint (flags h2) (flags g) := (Finset.mem_filter.mp h2D).2
    have hg1 : g ≠ h1 := by
      intro hgh
      apply hg_self
      simpa [hgh] using h1Dp
    have hg2 : g ≠ h2 := by
      intro hgh
      apply hg_self
      simpa [hgh] using h2Dp
    have hcard : ({g, h1, h2} : Finset Googler).card = 3 := by
      simp [hg1, hg2, h12]
    obtain ⟨x, hx, y, hy, hxy, hnd⟩ := cond {g, h1, h2} hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact (hnd (h1Dp.symm)).elim
    · exact (hnd (h2Dp.symm)).elim
    · exact (hnd h1Dp).elim
    · exact (hxy rfl).elim
    · exact hnd
    · exact (hnd h2Dp).elim
    · exact fun hd => hnd hd.symm
    · exact (hxy rfl).elim

  have h0_nonempty : (flags h0).Nonempty := by
    by_contra hne0
    have hemp : flags h0 = ∅ := by
      ext c
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      exact hne0 ⟨c, hc⟩
    have hsub : D ⊆ {h0} := by
      intro h hh
      by_cases heq : h = h0
      · simp [heq]
      · exfalso
        have hp := hpair hh h0D heq
        apply hp
        rw [hemp]
        simp
    have : D.card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

  have hDsub : D ⊆ (flags h0).biUnion
      (fun c : Color => Finset.univ.filter (fun h : Googler => c ∈ flags h)) := by
    intro h hh
    by_cases heq : h = h0
    · subst h
      obtain ⟨c, hc⟩ := h0_nonempty
      exact Finset.mem_biUnion.mpr
        ⟨c, hc, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc⟩
    · have hdisj := hpair hh h0D heq
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨c, hch, hch0⟩ := hdisj
      exact Finset.mem_biUnion.mpr
        ⟨c, hch0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hch⟩

  have hDle : D.card ≤ 995 := by
    calc
      D.card ≤ ((flags h0).biUnion
          (fun c : Color => Finset.univ.filter (fun h : Googler => c ∈ flags h))).card :=
        Finset.card_le_card hDsub
      _ ≤ ∑ c ∈ flags h0, (Finset.univ.filter (fun h : Googler => c ∈ flags h)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ c ∈ flags h0, 199 := by
        refine Finset.sum_le_sum ?_
        intro c hc
        rw [hholder c]
        exact hbound c
      _ = (flags h0).card * 199 := by simp
      _ ≤ 5 * 199 := by
        gcongr
        exact num_flags h0
      _ = 995 := by norm_num
  omega
