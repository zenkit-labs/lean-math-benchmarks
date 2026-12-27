import Mathlib

noncomputable def red_points {k} (points : Fin k → ℝ × ℝ) : Finset (ℝ × ℝ) :=
  (((Finset.univ (α := Fin k × Fin k)) \ (Finset.univ).image (fun i => (i, i))).image
    (fun x => midpoint ℝ (points x.1) (points x.2)))

private lemma mid_fst (p q : ℝ × ℝ) : (midpoint ℝ p q).1 = (p.1 + q.1) / 2 := by
  simp [midpoint, AffineMap.lineMap_apply]
  ring

private lemma mid_snd (p q : ℝ × ℝ) : (midpoint ℝ p q).2 = (p.2 + q.2) / 2 := by
  simp [midpoint, AffineMap.lineMap_apply]
  ring

private lemma mid_eq_iff (p q r s : ℝ × ℝ) :
    midpoint ℝ p q = midpoint ℝ r s ↔ p.1 + q.1 = r.1 + s.1 ∧ p.2 + q.2 = r.2 + s.2 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [mid_fst, mid_fst] at h1
    rw [mid_snd, mid_snd] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · rw [mid_fst, mid_fst]; linarith
    · rw [mid_snd, mid_snd]; linarith

private lemma mid_right_cancel (p q r : ℝ × ℝ)
    (h : midpoint ℝ p q = midpoint ℝ p r) : q = r := by
  have hh := (mid_eq_iff p q p r).1 h
  exact Prod.ext (by linarith [hh.1]) (by linarith [hh.2])

private lemma exists_lex_min {k : ℕ} [NeZero k] (points : Fin k → ℝ × ℝ) :
    ∃ a : Fin k, ∀ i : Fin k,
      (points a).1 ≤ (points i).1 ∧
        ((points a).1 = (points i).1 → (points a).2 ≤ (points i).2) := by
  obtain ⟨a0, _, ha0⟩ :=
    Finset.exists_min_image Finset.univ (fun i => (points i).1) Finset.univ_nonempty
  let Smin : Finset (Fin k) := Finset.univ.filter (fun i => (points i).1 = (points a0).1)
  have hSmin_ne : Smin.Nonempty := ⟨a0, Finset.mem_filter.2 ⟨Finset.mem_univ a0, rfl⟩⟩
  obtain ⟨a, haS, ha2⟩ := Finset.exists_min_image Smin (fun i => (points i).2) hSmin_ne
  have ha1 : (points a).1 = (points a0).1 := (Finset.mem_filter.1 haS).2
  refine ⟨a, fun i => ⟨?_, ?_⟩⟩
  · rw [ha1]
    exact ha0 i (Finset.mem_univ i)
  · intro heq
    apply ha2 i
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, heq.symm.trans ha1⟩

private lemma exists_lex_max {k : ℕ} [NeZero k] (points : Fin k → ℝ × ℝ) :
    ∃ b : Fin k, ∀ i : Fin k,
      (points i).1 ≤ (points b).1 ∧
        ((points i).1 = (points b).1 → (points i).2 ≤ (points b).2) := by
  obtain ⟨b0, _, hb0⟩ :=
    Finset.exists_max_image Finset.univ (fun i => (points i).1) Finset.univ_nonempty
  let Smax : Finset (Fin k) := Finset.univ.filter (fun i => (points i).1 = (points b0).1)
  have hSmax_ne : Smax.Nonempty := ⟨b0, Finset.mem_filter.2 ⟨Finset.mem_univ b0, rfl⟩⟩
  obtain ⟨b, hbS, hb2⟩ := Finset.exists_max_image Smax (fun i => (points i).2) hSmax_ne
  have hb1 : (points b).1 = (points b0).1 := (Finset.mem_filter.1 hbS).2
  refine ⟨b, fun i => ⟨?_, ?_⟩⟩
  · rw [hb1]
    exact hb0 i (Finset.mem_univ i)
  · intro heq
    apply hb2 i
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, heq.trans hb1⟩

private lemma pair_not_diag {k : ℕ} {u v : Fin k} (h : u ≠ v) :
    (u, v) ∉ (Finset.univ : Finset (Fin k)).image (fun i => (i, i)) := by
  intro hmem
  obtain ⟨c, _, hc⟩ := Finset.mem_image.1 hmem
  have h1 : c = u := congrArg Prod.fst hc
  have h2 : c = v := congrArg Prod.snd hc
  exact h (h1.symm.trans h2)

private lemma mem_red_points {k : ℕ} (points : Fin k → ℝ × ℝ) {u v : Fin k} (h : u ≠ v) :
    midpoint ℝ (points u) (points v) ∈ red_points points := by
  unfold red_points
  exact Finset.mem_image.2 ⟨(u, v), Finset.mem_sdiff.2 ⟨Finset.mem_univ _, pair_not_diag h⟩, rfl⟩

private lemma apmo_1991_p2_general (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (points : Fin k → ℝ × ℝ) (hpoints : Function.Injective points) :
    (red_points points).card ≥ 2 * k - 3 := by
  classical
  obtain ⟨a, ha⟩ := exists_lex_min points
  obtain ⟨b, hb⟩ := exists_lex_max points
  let A : Finset (ℝ × ℝ) :=
    (Finset.univ.erase a).image (fun j => midpoint ℝ (points a) (points j))
  let B : Finset (ℝ × ℝ) :=
    (Finset.univ.erase b).image (fun i => midpoint ℝ (points b) (points i))
  have hAcard : A.card = k - 1 := by
    have hinj : Set.InjOn (fun j : Fin k => midpoint ℝ (points a) (points j))
        ((Finset.univ.erase a : Finset (Fin k)) : Set (Fin k)) := by
      intro x _ y _ hxy
      exact hpoints (mid_right_cancel (points a) (points x) (points y) hxy)
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = k - 1 := by
    have hinj : Set.InjOn (fun i : Fin k => midpoint ℝ (points b) (points i))
        ((Finset.univ.erase b : Finset (Fin k)) : Set (Fin k)) := by
      intro x _ y _ hxy
      exact hpoints (mid_right_cancel (points b) (points x) (points y) hxy)
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_univ, Fintype.card_fin]
  have hInter_sub : A ∩ B ⊆ {midpoint ℝ (points a) (points b)} := by
    intro x hx
    rw [Finset.mem_inter] at hx
    obtain ⟨j, _, hjx⟩ := Finset.mem_image.1 hx.1
    obtain ⟨i, _, hix⟩ := Finset.mem_image.1 hx.2
    rw [Finset.mem_singleton]
    rw [← hjx]
    have heq : (points b).1 + (points i).1 = (points a).1 + (points j).1 ∧
        (points b).2 + (points i).2 = (points a).2 + (points j).2 :=
      (mid_eq_iff (points b) (points i) (points a) (points j)).1 (hix.trans hjx.symm)
    have ha_i1 : (points a).1 ≤ (points i).1 := (ha i).1
    have hj_b1 : (points j).1 ≤ (points b).1 := (hb j).1
    have h1_ai : (points a).1 = (points i).1 := by linarith [heq.1]
    have h1_jb : (points j).1 = (points b).1 := by linarith [heq.1]
    have ha_i2 : (points a).2 ≤ (points i).2 := (ha i).2 h1_ai
    have hj_b2 : (points j).2 ≤ (points b).2 := (hb j).2 h1_jb
    have h2_jb : (points j).2 = (points b).2 := by linarith [heq.2]
    have hjb : points j = points b := Prod.ext h1_jb h2_jb
    rw [hjb]
  have hInter_card : (A ∩ B).card ≤ 1 := by
    calc (A ∩ B).card
        ≤ ({midpoint ℝ (points a) (points b)} : Finset (ℝ × ℝ)).card :=
          Finset.card_le_card hInter_sub
      _ = 1 := Finset.card_singleton _
  have hAsub : A ⊆ red_points points := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 hx
    have hja : j ≠ a := (Finset.mem_erase.1 hj).1
    rw [← hjx]
    exact mem_red_points points hja.symm
  have hBsub : B ⊆ red_points points := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hx
    have hib : i ≠ b := (Finset.mem_erase.1 hi).1
    rw [← hix]
    exact mem_red_points points hib.symm
  have hunion_sub : A ∪ B ⊆ red_points points := Finset.union_subset hAsub hBsub
  have hunion_le : (A ∪ B).card ≤ (red_points points).card := Finset.card_le_card hunion_sub
  have hunion_eq : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  omega

/--
Suppose there are 997 points given in a plane. If every two points are joined by a line segment with its midpoint coloured in red, show that there are at least 1991 red points in the plane.
-/
theorem apmo_1991_p2 (points : Fin 997 → ℝ × ℝ) (hpoints : Function.Injective points) :
    (red_points points).card ≥ 1991 := by
  exact apmo_1991_p2_general 997 (by omega) points hpoints
