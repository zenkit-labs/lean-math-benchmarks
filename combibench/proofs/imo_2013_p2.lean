import Mathlib

structure Colombian_config : Type where
  (R B : Finset (ℝ × ℝ))
  (hR : R.card = 2013)
  (hB : B.card = 2014)
  (hC : R ∩ B = ∅)
  (h_no_collinear : ∀ p ∈ R ∪ B, ∀ q ∈ R ∪ B, ∀ r ∈ R ∪ B, p ≠ q → p ≠ r → q ≠ r →
    ¬ ∃ t : ℝ, t ≠ 0 ∧ t * (q.1 - p.1) = (r.1 - p.1) ∧ t * (q.2 - p.2) = (r.2 - p.2))

def Good_arrange (C : Colombian_config) (L : Finset (ℝ × ℝ × ℝ)) : Prop :=
  (∀ l ∈ L, l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
  (∀ p ∈ C.R ∪ C.B, ∀ l ∈ L, l.1 * p.1 + l.2.1 * p.2 + l.2.2 ≠ 0) ∧
    ¬ (∃ q ∈ C.R, ∃ p ∈ C.B, ∀ l ∈ L,
      Real.sign (l.1 * p.1 + l.2.1 * p.2 + l.2.2) = Real.sign (l.1 * q.1 + l.2.1 * q.2 + l.2.2))

abbrev imo_2013_p2_solution : ℕ := 2013

private def evalLine (l : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  l.1 * p.1 + l.2.1 * p.2 + l.2.2

private lemma sign_ne_of_pos_neg {x y : ℝ} (hx : 0 < x) (hy : y < 0) :
    Real.sign x ≠ Real.sign y := by
  rw [Real.sign_of_pos hx, Real.sign_of_neg hy]
  norm_num

private lemma sign_ne_of_neg_pos {x y : ℝ} (hx : x < 0) (hy : 0 < y) :
    Real.sign x ≠ Real.sign y := by
  rw [Real.sign_of_neg hx, Real.sign_of_pos hy]
  norm_num

private lemma mul_neg_of_sign_ne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : Real.sign x ≠ Real.sign y) : x * y < 0 := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · exfalso; apply hne; rw [Real.sign_of_neg hx', Real.sign_of_neg hy']
  · exact mul_neg_of_neg_of_pos hx' hy'
  · exact mul_neg_of_pos_of_neg hx' hy'
  · exfalso; apply hne; rw [Real.sign_of_pos hx', Real.sign_of_pos hy']

private lemma exists_three_of_card_ge {S : Finset ℕ} (h : 3 ≤ S.card) :
    ∃ a b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h1
  have ha : a ∈ S := Finset.min'_mem S h1
  have h2 : (S.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
  let b := (S.erase a).min' h2
  have hb_er : b ∈ S.erase a := Finset.min'_mem _ h2
  have hb : b ∈ S := (Finset.mem_erase.mp hb_er).2
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b hb) (Finset.mem_erase.mp hb_er).1.symm
  have h3 : ((S.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha]; omega
  let c := ((S.erase a).erase b).min' h3
  have hc_er2 : c ∈ (S.erase a).erase b := Finset.min'_mem _ h3
  have hc_er1 : c ∈ S.erase a := (Finset.mem_erase.mp hc_er2).2
  have hc : c ∈ S := (Finset.mem_erase.mp hc_er1).2
  have hbc : b < c :=
    lt_of_le_of_ne (Finset.min'_le _ c hc_er1) (Finset.mem_erase.mp hc_er2).1.symm
  exact ⟨a, b, c, ha, hb, hc, hab, hbc⟩

private lemma quad_no_four_alt (A B C x y z w : ℝ)
    (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (h1 : (A * x ^ 2 + B * x + C) * (A * y ^ 2 + B * y + C) < 0)
    (h2 : (A * y ^ 2 + B * y + C) * (A * z ^ 2 + B * z + C) < 0)
    (h3 : (A * z ^ 2 + B * z + C) * (A * w ^ 2 + B * w + C) < 0) : False := by
  let P : ℝ → ℝ := fun u => A * u ^ 2 + B * u + C
  have hid : ∀ u v t : ℝ,
      (t - v) * P u + (v - u) * P t - (t - u) * P v = A * (t - v) * (v - u) * (t - u) := by
    intro u v t; dsimp only [P]; ring
  have hpos_of_neg : ∀ a b : ℝ, a < 0 → a * b < 0 → 0 < b := fun a b ha hab => by
    by_contra hle; have := mul_nonneg_of_nonpos_of_nonpos ha.le (not_lt.mp hle); linarith
  have hneg_of_pos : ∀ a b : ℝ, 0 < a → a * b < 0 → b < 0 := fun a b ha hab => by
    by_contra hge; have := mul_nonneg ha.le (not_lt.mp hge); linarith
  have hpx_ne : P x ≠ 0 := by intro h0; dsimp only [P] at h0; rw [h0, zero_mul] at h1; linarith
  rcases lt_or_gt_of_ne hpx_ne with hpx | hpx
  · have hpy : 0 < P y := hpos_of_neg _ _ hpx h1
    have hpz : P z < 0 := hneg_of_pos _ _ hpy h2
    have hpw : 0 < P w := hpos_of_neg _ _ hpz h3
    rcases le_or_gt 0 A with hA | hA
    · have h_id := hid x y z
      have h_rhs : 0 ≤ A * (z - y) * (y - x) * (z - x) :=
        mul_nonneg (mul_nonneg (mul_nonneg hA (by linarith)) (by linarith)) (by linarith)
      have t1 : (z - y) * P x < 0 := mul_neg_of_pos_of_neg (by linarith) hpx
      have t2 : (y - x) * P z < 0 := mul_neg_of_pos_of_neg (by linarith) hpz
      have t3 : 0 < (z - x) * P y := mul_pos (by linarith) hpy
      linarith
    · have h_id := hid y z w
      have h_rhs : A * (w - z) * (z - y) * (w - y) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hA (by linarith)) (by linarith)) (by linarith)
      have t1 : 0 < (w - z) * P y := mul_pos (by linarith) hpy
      have t2 : 0 < (z - y) * P w := mul_pos (by linarith) hpw
      have t3 : (w - y) * P z < 0 := mul_neg_of_pos_of_neg (by linarith) hpz
      linarith
  · have hpy : P y < 0 := hneg_of_pos _ _ hpx h1
    have hpz : 0 < P z := hpos_of_neg _ _ hpy h2
    have hpw : P w < 0 := hneg_of_pos _ _ hpz h3
    rcases le_or_gt 0 A with hA | hA
    · have h_id := hid y z w
      have h_rhs : 0 ≤ A * (w - z) * (z - y) * (w - y) :=
        mul_nonneg (mul_nonneg (mul_nonneg hA (by linarith)) (by linarith)) (by linarith)
      have t1 : (w - z) * P y < 0 := mul_neg_of_pos_of_neg (by linarith) hpy
      have t2 : (z - y) * P w < 0 := mul_neg_of_pos_of_neg (by linarith) hpw
      have t3 : 0 < (w - y) * P z := mul_pos (by linarith) hpz
      linarith
    · have h_id := hid x y z
      have h_rhs : A * (z - y) * (y - x) * (z - x) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hA (by linarith)) (by linarith)) (by linarith)
      have t1 : 0 < (z - y) * P x := mul_pos (by linarith) hpx
      have t2 : 0 < (y - x) * P z := mul_pos (by linarith) hpz
      have t3 : (z - x) * P y < 0 := mul_neg_of_pos_of_neg (by linarith) hpy
      linarith

private def paraPt (i : ℕ) : ℝ × ℝ := ((i : ℝ), (i : ℝ) ^ 2)

private lemma paraPt_inj : Function.Injective paraPt := by
  intro i j hij
  have h1 : (i : ℝ) = (j : ℝ) := congrArg Prod.fst hij
  exact Nat.cast_injective h1

private noncomputable def lowerConfig : Colombian_config where
  R := (Finset.range 2013).image (fun i => paraPt (2 * i + 1))
  B := (Finset.range 2014).image (fun i => paraPt (2 * i))
  hR := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have := paraPt_inj hij
      omega
  hB := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have := paraPt_inj hij
      omega
  hC := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hR, hB⟩
    rcases Finset.mem_image.mp hR with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, -, hj⟩
    have := paraPt_inj hj
    omega
  h_no_collinear := by
    have hpara : ∀ p ∈ (Finset.range 2013).image (fun i => paraPt (2 * i + 1)) ∪
        (Finset.range 2014).image (fun i => paraPt (2 * i)), p.2 = p.1 ^ 2 := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩; rfl
      · rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩; rfl
    intro p hp q hq r hr hpq hpr hqr ⟨t, ht0, ht1, ht2⟩
    have hp2 : p.2 = p.1 ^ 2 := hpara p hp
    have hq2 : q.2 = q.1 ^ 2 := hpara q hq
    have hr2 : r.2 = r.1 ^ 2 := hpara r hr
    have hqp1 : q.1 ≠ p.1 := by
      intro h; apply hpq; exact Prod.ext h.symm (by rw [hp2, hq2, h])
    have hrq1 : r.1 ≠ q.1 := by
      intro h; apply hqr; exact Prod.ext h.symm (by rw [hq2, hr2, h])
    have hfac : t * (q.1 - p.1) * (q.1 + p.1) = (r.1 - p.1) * (r.1 + p.1) := by
      rw [hp2, hq2, hr2] at ht2
      calc t * (q.1 - p.1) * (q.1 + p.1) = t * (q.1 ^ 2 - p.1 ^ 2) := by ring
        _ = r.1 ^ 2 - p.1 ^ 2 := ht2
        _ = (r.1 - p.1) * (r.1 + p.1) := by ring
    rw [ht1] at hfac
    have hrp1 : r.1 - p.1 ≠ 0 := by
      intro h; apply hpr
      have hx : r.1 = p.1 := sub_eq_zero.mp h
      exact Prod.ext hx.symm (by rw [hp2, hr2, hx])
    have : q.1 + p.1 = r.1 + p.1 := mul_left_cancel₀ hrp1 hfac
    exact hrq1 (by linarith)

private lemma paraPt_mem_lower (i : ℕ) (hi : i < 4027) :
    paraPt i ∈ lowerConfig.R ∪ lowerConfig.B := by
  rw [Finset.mem_union]
  by_cases hev : i % 2 = 0
  · right
    dsimp only [lowerConfig]
    rw [Finset.mem_image]
    refine ⟨i / 2, Finset.mem_range.mpr (by omega), ?_⟩
    congr 1; omega
  · left
    dsimp only [lowerConfig]
    rw [Finset.mem_image]
    refine ⟨i / 2, Finset.mem_range.mpr (by omega), ?_⟩
    congr 1; omega

private lemma lower_general : ∀ k : ℕ,
    (∀ C : Colombian_config, ∃ L : Finset (ℝ × ℝ × ℝ), L.card = k ∧ Good_arrange C L) → 2013 ≤ k := by
  intro k hk
  obtain ⟨L, hLcard, _, hLne0, hLsep⟩ := hk lowerConfig
  let sep : (ℝ × ℝ × ℝ) → Finset ℕ := fun l =>
    (Finset.range 4026).filter (fun i =>
      Real.sign (evalLine l (paraPt i)) ≠ Real.sign (evalLine l (paraPt (i + 1))))
  have hcover : Finset.range 4026 ⊆ L.biUnion sep := by
    intro i hi
    have hi' : i < 4026 := Finset.mem_range.mp hi
    rw [Finset.mem_biUnion]
    by_cases hev : i % 2 = 0
    · have hpB : paraPt i ∈ lowerConfig.B := by
        dsimp only [lowerConfig]; rw [Finset.mem_image]
        refine ⟨i / 2, Finset.mem_range.mpr (by omega), ?_⟩
        congr 1; omega
      have hqR : paraPt (i + 1) ∈ lowerConfig.R := by
        dsimp only [lowerConfig]; rw [Finset.mem_image]
        refine ⟨i / 2, Finset.mem_range.mpr (by omega), ?_⟩
        congr 1; omega
      by_contra hno
      push_neg at hno
      apply hLsep
      refine ⟨paraPt (i + 1), hqR, paraPt i, hpB, fun l hl => ?_⟩
      have hnot := hno l hl
      simp only [sep, Finset.mem_filter, Finset.mem_range, hi', true_and, not_not] at hnot
      exact hnot
    · have hqR : paraPt i ∈ lowerConfig.R := by
        dsimp only [lowerConfig]; rw [Finset.mem_image]
        refine ⟨i / 2, Finset.mem_range.mpr (by omega), ?_⟩
        congr 1; omega
      have hpB : paraPt (i + 1) ∈ lowerConfig.B := by
        dsimp only [lowerConfig]; rw [Finset.mem_image]
        refine ⟨i / 2 + 1, Finset.mem_range.mpr (by omega), ?_⟩
        congr 1; omega
      by_contra hno
      push_neg at hno
      apply hLsep
      refine ⟨paraPt i, hqR, paraPt (i + 1), hpB, fun l hl => ?_⟩
      have hnot := hno l hl
      simp only [sep, Finset.mem_filter, Finset.mem_range, hi', true_and, not_not] at hnot
      exact hnot.symm
  have hsep_le : ∀ l ∈ L, (sep l).card ≤ 2 := by
    intro l hl
    by_contra hgt
    have hge3 : 3 ≤ (sep l).card := by omega
    obtain ⟨j₁, j₂, j₃, hj1, hj2, hj3, h12, h23⟩ := exists_three_of_card_ge hge3
    simp only [sep, Finset.mem_filter, Finset.mem_range] at hj1 hj2 hj3
    let P : ℕ → ℝ := fun m => l.2.1 * (m : ℝ) ^ 2 + l.1 * (m : ℝ) + l.2.2
    have hP_eq : ∀ m, P m = evalLine l (paraPt m) := by
      intro m; simp [P, evalLine, paraPt]; ring
    have hP_ne0 : ∀ m < 4027, P m ≠ 0 := by
      intro m hm; rw [hP_eq]; exact hLne0 (paraPt m) (paraPt_mem_lower m hm) l hl
    have hmul1 : P j₁ * P (j₁ + 1) < 0 := by
      apply mul_neg_of_sign_ne (hP_ne0 j₁ (by omega)) (hP_ne0 (j₁ + 1) (by omega))
      rw [hP_eq, hP_eq]; exact hj1.2
    have hmul2 : P j₂ * P (j₂ + 1) < 0 := by
      apply mul_neg_of_sign_ne (hP_ne0 j₂ (by omega)) (hP_ne0 (j₂ + 1) (by omega))
      rw [hP_eq, hP_eq]; exact hj2.2
    have hmul3 : P j₃ * P (j₃ + 1) < 0 := by
      apply mul_neg_of_sign_ne (hP_ne0 j₃ (by omega)) (hP_ne0 (j₃ + 1) (by omega))
      rw [hP_eq, hP_eq]; exact hj3.2
    have hne_12 : P (j₁ + 1) * P j₂ ≠ 0 :=
      mul_ne_zero (hP_ne0 (j₁ + 1) (by omega)) (hP_ne0 j₂ (by omega))
    have hmul_trans : ∀ a b c : ℝ, a * b > 0 → b * c < 0 → a * c < 0 := fun a b c hab hbc => by
      have h1 : (a * b) * (b * c) < 0 := mul_neg_of_pos_of_neg hab hbc
      have h2 : (a * b) * (b * c) = (b * b) * (a * c) := by ring
      rw [h2] at h1
      have hb2 : 0 ≤ b * b := mul_self_nonneg b
      by_contra hge
      have := mul_nonneg hb2 (not_lt.mp hge)
      linarith
    rcases lt_or_gt_of_ne hne_12 with hlt12 | hgt12
    · have hj12_lt : j₁ + 1 < j₂ := by
        by_contra hge
        have heq : j₁ + 1 = j₂ := by omega
        rw [heq] at hlt12
        have := mul_self_nonneg (P j₂)
        linarith
      exact quad_no_four_alt l.2.1 l.1 l.2.2 (j₁ : ℝ) ((j₁ + 1 : ℕ) : ℝ) (j₂ : ℝ) ((j₂ + 1 : ℕ) : ℝ)
        (by exact_mod_cast Nat.lt_succ_self j₁)
        (by exact_mod_cast hj12_lt)
        (by exact_mod_cast Nat.lt_succ_self j₂)
        hmul1 hlt12 hmul2
    · have hmul12 : P (j₁ + 1) * P (j₂ + 1) < 0 := hmul_trans _ _ _ hgt12 hmul2
      have hne_23 : P (j₂ + 1) * P j₃ ≠ 0 :=
        mul_ne_zero (hP_ne0 (j₂ + 1) (by omega)) (hP_ne0 j₃ (by omega))
      rcases lt_or_gt_of_ne hne_23 with hlt23 | hgt23
      · have hj23_lt : j₂ + 1 < j₃ := by
          by_contra hge
          have heq : j₂ + 1 = j₃ := by omega
          rw [heq] at hlt23
          have := mul_self_nonneg (P j₃)
          linarith
        exact quad_no_four_alt l.2.1 l.1 l.2.2 (j₁ : ℝ) ((j₁ + 1 : ℕ) : ℝ) ((j₂ + 1 : ℕ) : ℝ) (j₃ : ℝ)
          (by exact_mod_cast Nat.lt_succ_self j₁)
          (by exact_mod_cast (by omega : j₁ + 1 < j₂ + 1))
          (by exact_mod_cast hj23_lt)
          hmul1 hmul12 hlt23
      · have hmul23 : P (j₂ + 1) * P (j₃ + 1) < 0 := hmul_trans _ _ _ hgt23 hmul3
        exact quad_no_four_alt l.2.1 l.1 l.2.2 (j₁ : ℝ) ((j₁ + 1 : ℕ) : ℝ) ((j₂ + 1 : ℕ) : ℝ) ((j₃ + 1 : ℕ) : ℝ)
          (by exact_mod_cast Nat.lt_succ_self j₁)
          (by exact_mod_cast (by omega : j₁ + 1 < j₂ + 1))
          (by exact_mod_cast (by omega : j₂ + 1 < j₃ + 1))
          hmul1 hmul12 hmul23
  have hcount : 4026 ≤ ∑ l ∈ L, (sep l).card := by
    calc 4026 = (Finset.range 4026).card := by simp
      _ ≤ (L.biUnion sep).card := Finset.card_le_card hcover
      _ ≤ ∑ l ∈ L, (sep l).card := Finset.card_biUnion_le
  have hsum_le : ∑ l ∈ L, (sep l).card ≤ ∑ _l ∈ L, 2 := Finset.sum_le_sum hsep_le
  simp only [Finset.sum_const, smul_eq_mul, hLcard] at hsum_le
  omega

private lemma line_through_two_ne_zero {S : Finset (ℝ × ℝ)}
    (h_no_col : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      ¬ ∃ t : ℝ, t ≠ 0 ∧ t * (q.1 - p.1) = (r.1 - p.1) ∧ t * (q.2 - p.2) = (r.2 - p.2))
    {u v : ℝ × ℝ} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    let l : ℝ × ℝ × ℝ := (-(v.2 - u.2), v.1 - u.1, -(-(v.2 - u.2) * u.1 + (v.1 - u.1) * u.2))
    (l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
    evalLine l u = 0 ∧ evalLine l v = 0 ∧
    ∀ w ∈ S, w ≠ u → w ≠ v → evalLine l w ≠ 0 := by
  intro l
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h0
    push_neg at h0
    apply huv
    exact Prod.ext (by linarith [h0.2]) (by linarith [h0.1])
  · simp [evalLine, l]; ring
  · simp [evalLine, l]; ring
  · intro w hw hwu hwv hzero
    simp only [evalLine, l] at hzero
    have hdet : (v.1 - u.1) * (w.2 - u.2) = (v.2 - u.2) * (w.1 - u.1) := by linarith
    by_cases hx : v.1 = u.1
    · have hy : v.2 ≠ u.2 := by
        intro hy; apply huv; exact Prod.ext hx.symm hy.symm
      have hwx : w.1 = u.1 := by
        have : (v.2 - u.2) * (w.1 - u.1) = 0 := by rw [← hdet, hx]; ring
        rcases mul_eq_zero.mp this with h1 | h2
        · exact absurd (by linarith) hy
        · linarith
      have hwy : w.2 ≠ u.2 := by
        intro hwy; apply hwu; exact Prod.ext hwx hwy
      refine h_no_col u hu v hv w hw huv hwu.symm hwv.symm ⟨(w.2 - u.2) / (v.2 - u.2), ?_, ?_, ?_⟩
      · exact div_ne_zero (sub_ne_zero.mpr hwy) (sub_ne_zero.mpr hy)
      · rw [hx, hwx]; ring
      · exact div_mul_cancel₀ _ (sub_ne_zero.mpr hy)
    · have hwx : w.1 ≠ u.1 := by
        intro hwx
        have : (v.1 - u.1) * (w.2 - u.2) = 0 := by rw [hdet, hwx]; ring
        rcases mul_eq_zero.mp this with h1 | h2
        · exact hx (by linarith)
        · exact hwu (Prod.ext hwx (by linarith))
      refine h_no_col u hu v hv w hw huv hwu.symm hwv.symm ⟨(w.1 - u.1) / (v.1 - u.1), ?_, ?_, ?_⟩
      · exact div_ne_zero (sub_ne_zero.mpr hwx) (sub_ne_zero.mpr hx)
      · exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
      · rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hx)]
        linarith

private lemma exists_pos_lt_abs {S : Finset (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ S, f p ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ε < |f p| := by
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S (fun p => |f p|) hne
    have hpos : 0 < |f p₀| := abs_pos.mpr (hf p₀ hp₀)
    refine ⟨|f p₀| / 2, by linarith, fun p hp => by have := hmin p hp; linarith⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩

private lemma exists_pos_lt_pos {S : Finset (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ S, 0 < f p) : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ε < f p := by
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S f hne
    have hpos : 0 < f p₀ := hf p₀ hp₀
    refine ⟨f p₀ / 2, by linarith, fun p hp => by have := hmin p hp; linarith⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩

private lemma isolate_even (S : Finset (ℝ × ℝ))
    (h_no_col : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      ¬ ∃ t : ℝ, t ≠ 0 ∧ t * (q.1 - p.1) = (r.1 - p.1) ∧ t * (q.2 - p.2) = (r.2 - p.2)) :
    ∀ (m : ℕ) (T : Finset (ℝ × ℝ)), T ⊆ S → T.card = 2 * m →
    ∃ L : Finset (ℝ × ℝ × ℝ), L.card ≤ 2 * m ∧
      (∀ l ∈ L, l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
      (∀ p ∈ S, ∀ l ∈ L, evalLine l p ≠ 0) ∧
      (∀ u ∈ T, ∀ v ∈ S \ T, ∃ l ∈ L, Real.sign (evalLine l u) ≠ Real.sign (evalLine l v))
  | 0, T, _, hcard => by
    have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hTe
    exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | m + 1, T, hTS, hcard => by
    have h1 : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huT⟩ := h1
    have h2 : (T.erase u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem huT]; omega
    obtain ⟨v, hv_er⟩ := h2
    have huv : u ≠ v := (Finset.mem_erase.mp hv_er).1.symm
    have hvT : v ∈ T := (Finset.mem_erase.mp hv_er).2
    let T' := (T.erase u).erase v
    have hT'S : T' ⊆ S := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hTS)
    have hT'card : T'.card = 2 * m := by
      simp only [T', Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huT]; omega
    obtain ⟨L', hL'card, hL'nz, hL'ne0, hL'sep⟩ := isolate_even S h_no_col m T' hT'S hT'card
    let l₀ : ℝ × ℝ × ℝ :=
      (-(v.2 - u.2), v.1 - u.1, -(-(v.2 - u.2) * u.1 + (v.1 - u.1) * u.2))
    obtain ⟨hl0_nz, hl0_u, hl0_v, hl0_other⟩ :=
      line_through_two_ne_zero h_no_col (hTS huT) (hTS hvT) huv
    let Srest := (S.erase u).erase v
    obtain ⟨ε, hε, hε_lt⟩ := exists_pos_lt_abs (S := Srest) (f := evalLine l₀) (fun w hw => by
      have hw1 := Finset.mem_erase.mp hw
      have hw2 := Finset.mem_erase.mp hw1.2
      exact hl0_other w hw2.2 hw2.1 hw1.1)
    let lp : ℝ × ℝ × ℝ := (l₀.1, l₀.2.1, l₀.2.2 + ε)
    let lm : ℝ × ℝ × ℝ := (l₀.1, l₀.2.1, l₀.2.2 - ε)
    have hlp_eq : ∀ w, evalLine lp w = evalLine l₀ w + ε := fun w => by simp [evalLine, lp]; ring
    have hlm_eq : ∀ w, evalLine lm w = evalLine l₀ w - ε := fun w => by simp [evalLine, lm]; ring
    refine ⟨L' ∪ {lp, lm}, ?_, ?_, ?_, ?_⟩
    · calc (L' ∪ {lp, lm}).card ≤ L'.card + ({lp, lm} : Finset _).card := Finset.card_union_le _ _
        _ ≤ 2 * m + 2 := by
          have : ({lp, lm} : Finset (ℝ × ℝ × ℝ)).card ≤ 2 := Finset.card_le_two
          omega
        _ = 2 * (m + 1) := by omega
    · intro l hl
      rcases Finset.mem_union.mp hl with hl' | hl'
      · exact hL'nz l hl'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
        rcases hl' with rfl | rfl <;> exact hl0_nz
    · intro p hp l hl
      rcases Finset.mem_union.mp hl with hl' | hl'
      · exact hL'ne0 p hp l hl'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
        by_cases hpu : p = u
        · subst hpu; rcases hl' with rfl | rfl
          · rw [hlp_eq, hl0_u]; intro h; linarith
          · rw [hlm_eq, hl0_u]; intro h; linarith
        · by_cases hpv : p = v
          · subst hpv; rcases hl' with rfl | rfl
            · rw [hlp_eq, hl0_v]; intro h; linarith
            · rw [hlm_eq, hl0_v]; intro h; linarith
          · have hmem : p ∈ Srest := Finset.mem_erase.mpr ⟨hpv, Finset.mem_erase.mpr ⟨hpu, hp⟩⟩
            have habs := hε_lt p hmem
            rcases lt_or_gt_of_ne (hl0_other p hp hpu hpv) with hneg | hpos
            · rw [abs_of_neg hneg] at habs
              rcases hl' with rfl | rfl
              · rw [hlp_eq]; intro h; linarith
              · rw [hlm_eq]; intro h; linarith
            · rw [abs_of_pos hpos] at habs
              rcases hl' with rfl | rfl
              · rw [hlp_eq]; intro h; linarith
              · rw [hlm_eq]; intro h; linarith
    · intro x hxT w hwST
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hwST).1
      have hwT : w ∉ T := (Finset.mem_sdiff.mp hwST).2
      have hwu : w ≠ u := fun h => hwT (h ▸ huT)
      have hwv : w ≠ v := fun h => hwT (h ▸ hvT)
      by_cases hxu : x = u
      · subst hxu
        have hmem : w ∈ Srest := Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwS⟩⟩
        have habs := hε_lt w hmem
        rcases lt_or_gt_of_ne (hl0_other w hwS hwu hwv) with hneg | hpos
        · rw [abs_of_neg hneg] at habs
          refine ⟨lp, Finset.mem_union_right _ (by simp), ?_⟩
          rw [hlp_eq, hl0_u, hlp_eq]
          exact sign_ne_of_pos_neg (by linarith) (by linarith)
        · rw [abs_of_pos hpos] at habs
          refine ⟨lm, Finset.mem_union_right _ (by simp), ?_⟩
          rw [hlm_eq, hl0_u, hlm_eq]
          exact sign_ne_of_neg_pos (by linarith) (by linarith)
      · by_cases hxv : x = v
        · subst hxv
          have hmem : w ∈ Srest := Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwS⟩⟩
          have habs := hε_lt w hmem
          rcases lt_or_gt_of_ne (hl0_other w hwS hwu hwv) with hneg | hpos
          · rw [abs_of_neg hneg] at habs
            refine ⟨lp, Finset.mem_union_right _ (by simp), ?_⟩
            rw [hlp_eq, hl0_v, hlp_eq]
            exact sign_ne_of_pos_neg (by linarith) (by linarith)
          · rw [abs_of_pos hpos] at habs
            refine ⟨lm, Finset.mem_union_right _ (by simp), ?_⟩
            rw [hlm_eq, hl0_v, hlm_eq]
            exact sign_ne_of_neg_pos (by linarith) (by linarith)
        · have hxT' : x ∈ T' := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hxT⟩⟩
          have hwST' : w ∈ S \ T' := Finset.mem_sdiff.mpr ⟨hwS, fun h => hwT ((Finset.erase_subset _ _) ((Finset.erase_subset _ _) h))⟩
          obtain ⟨l, hl, hsep⟩ := hL'sep x hxT' w hwST'
          exact ⟨l, Finset.mem_union_left _ hl, hsep⟩

private lemma exists_hull_edge (S : Finset (ℝ × ℝ)) (hcard : 3 ≤ S.card)
    (h_no_col : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      ¬ ∃ t : ℝ, t ≠ 0 ∧ t * (q.1 - p.1) = (r.1 - p.1) ∧ t * (q.2 - p.2) = (r.2 - p.2)) :
    ∃ p₀ ∈ S, ∃ p₁ ∈ S, p₀ ≠ p₁ ∧ ∃ l : ℝ × ℝ × ℝ,
      (l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
      evalLine l p₀ = 0 ∧ evalLine l p₁ = 0 ∧
      ∀ q ∈ S, q ≠ p₀ → q ≠ p₁ → 0 < evalLine l q := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image S Prod.fst hSne
  by_cases htie : ∃ p₁ ∈ S.erase p₀, p₁.1 = p₀.1
  · obtain ⟨p₁, hp1_er, hp1_x⟩ := htie
    have hp1 : p₁ ∈ S := (Finset.mem_erase.mp hp1_er).2
    have h01 : p₀ ≠ p₁ := (Finset.mem_erase.mp hp1_er).1.symm
    refine ⟨p₀, hp₀, p₁, hp1, h01, (1, 0, -p₀.1), Or.inl one_ne_zero, ?_, ?_, ?_⟩
    · simp [evalLine]
    · simp [evalLine, hp1_x]
    · intro q hq hq0 hq1
      have hge : p₀.1 ≤ q.1 := hp₀_min q hq
      have hne : q.1 ≠ p₀.1 := by
        intro hqx
        have h01_y : p₁.2 ≠ p₀.2 := fun hy => h01 (Prod.ext hp1_x.symm hy.symm)
        have hq0_y : q.2 ≠ p₀.2 := fun hy => hq0 (Prod.ext hqx hy)
        refine h_no_col p₀ hp₀ p₁ hp1 q hq h01 hq0.symm hq1.symm ⟨(q.2 - p₀.2) / (p₁.2 - p₀.2), ?_, ?_, ?_⟩
        · exact div_ne_zero (sub_ne_zero.mpr hq0_y) (sub_ne_zero.mpr h01_y)
        · rw [hp1_x, hqx]; ring
        · exact div_mul_cancel₀ _ (sub_ne_zero.mpr h01_y)
      simp only [evalLine]
      have : p₀.1 < q.1 := lt_of_le_of_ne hge hne.symm
      linarith
  · push_neg at htie
    have hgt_x : ∀ q ∈ S.erase p₀, p₀.1 < q.1 := by
      intro q hq
      exact lt_of_le_of_ne (hp₀_min q (Finset.mem_erase.mp hq).2) (htie q hq).symm
    have hSer_ne : (S.erase p₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hp₀]; omega
    let slope : ℝ × ℝ → ℝ := fun q => (q.2 - p₀.2) / (q.1 - p₀.1)
    obtain ⟨p₁, hp1_er, hp1_min⟩ := Finset.exists_min_image (S.erase p₀) slope hSer_ne
    have hp1 : p₁ ∈ S := (Finset.mem_erase.mp hp1_er).2
    have h01 : p₀ ≠ p₁ := (Finset.mem_erase.mp hp1_er).1.symm
    have hp1_gt : 0 < p₁.1 - p₀.1 := sub_pos.mpr (hgt_x p₁ hp1_er)
    let l : ℝ × ℝ × ℝ :=
      (-(p₁.2 - p₀.2), p₁.1 - p₀.1, -(-(p₁.2 - p₀.2) * p₀.1 + (p₁.1 - p₀.1) * p₀.2))
    obtain ⟨hl_nz, hl_p0, hl_p1, hl_ne0⟩ := line_through_two_ne_zero h_no_col hp₀ hp1 h01
    refine ⟨p₀, hp₀, p₁, hp1, h01, l, hl_nz, hl_p0, hl_p1, ?_⟩
    intro q hq hq0 hq1
    have hq_er : q ∈ S.erase p₀ := Finset.mem_erase.mpr ⟨hq0, hq⟩
    have hq_gt : 0 < q.1 - p₀.1 := sub_pos.mpr (hgt_x q hq_er)
    have hsl : slope p₁ ≤ slope q := hp1_min q hq_er
    have hge : 0 ≤ evalLine l q := by
      have hmul : (p₁.2 - p₀.2) / (p₁.1 - p₀.1) * ((p₁.1 - p₀.1) * (q.1 - p₀.1)) ≤
          (q.2 - p₀.2) / (q.1 - p₀.1) * ((p₁.1 - p₀.1) * (q.1 - p₀.1)) :=
        mul_le_mul_of_nonneg_right hsl (mul_nonneg hp1_gt.le hq_gt.le)
      have h1 : (p₁.2 - p₀.2) / (p₁.1 - p₀.1) * ((p₁.1 - p₀.1) * (q.1 - p₀.1)) =
          (p₁.2 - p₀.2) * (q.1 - p₀.1) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hp1_gt.ne']
      have h2 : (q.2 - p₀.2) / (q.1 - p₀.1) * ((p₁.1 - p₀.1) * (q.1 - p₀.1)) =
          (q.2 - p₀.2) * (p₁.1 - p₀.1) := by
        rw [mul_comm (p₁.1 - p₀.1), ← mul_assoc, div_mul_cancel₀ _ hq_gt.ne']
      rw [h1, h2] at hmul
      simp only [evalLine, l]
      linarith
    exact lt_of_le_of_ne hge (hl_ne0 q hq hq0 hq1).symm

private lemma isolate_hull_vertex (S : Finset (ℝ × ℝ)) {p₀ p₁ : ℝ × ℝ}
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (h01 : p₀ ≠ p₁) {l : ℝ × ℝ × ℝ}
    (hl0 : evalLine l p₀ = 0) (hl1 : evalLine l p₁ = 0)
    (hlpos : ∀ q ∈ S, q ≠ p₀ → q ≠ p₁ → 0 < evalLine l q) :
    ∃ l₁ : ℝ × ℝ × ℝ, (l₁.1 ≠ 0 ∨ l₁.2.1 ≠ 0) ∧
      evalLine l₁ p₀ < 0 ∧ ∀ q ∈ S, q ≠ p₀ → 0 < evalLine l₁ q := by
  let dx := p₁.1 - p₀.1
  let dy := p₁.2 - p₀.2
  let g : ℝ × ℝ → ℝ := fun q => dx * (q.1 - p₀.1) + dy * (q.2 - p₀.2)
  have hgp1 : 0 < g p₁ := by
    have : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h0; push_neg at h0
      exact h01 (Prod.ext (by linarith [h0.1]) (by linarith [h0.2]))
    dsimp only [g, dx, dy]
    rcases this with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)
  let Srest := (S.erase p₀).erase p₁
  obtain ⟨m, hm, hm_lt⟩ := exists_pos_lt_pos (S := Srest) (f := evalLine l) (fun q hq => by
    have hq1 := Finset.mem_erase.mp hq
    have hq2 := Finset.mem_erase.mp hq1.2
    exact hlpos q hq2.2 hq2.1 hq1.1)
  have hM : ∃ M : ℝ, 0 < M ∧ ∀ q ∈ Srest, |g q| ≤ M := by
    by_cases hne : Srest.Nonempty
    · obtain ⟨q₀, _, hmax⟩ := Finset.exists_max_image Srest (fun q => |g q|) hne
      exact ⟨|g q₀| + 1, by linarith [abs_nonneg (g q₀)], fun q hq => by linarith [hmax q hq]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun _ h => by rw [hne] at h; exact absurd h (Finset.notMem_empty _)⟩
  obtain ⟨M, hMpos, hMle⟩ := hM
  let δ := m / (2 * M)
  have hδ : 0 < δ := div_pos hm (by linarith)
  let ltilt : ℝ × ℝ × ℝ := (l.1 + δ * dx, l.2.1 + δ * dy, l.2.2 - δ * (dx * p₀.1 + dy * p₀.2))
  have hltilt_eq : ∀ q, evalLine ltilt q = evalLine l q + δ * g q := by
    intro q; simp [evalLine, ltilt, g]; ring
  have hltilt_p0 : evalLine ltilt p₀ = 0 := by
    rw [hltilt_eq, hl0]; simp [g]
  have hltilt_pos : ∀ q ∈ S.erase p₀, 0 < evalLine ltilt q := by
    intro q hq
    have hq0 : q ≠ p₀ := (Finset.mem_erase.mp hq).1
    have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
    by_cases hq1 : q = p₁
    · subst hq1; rw [hltilt_eq, hl1, zero_add]; exact mul_pos hδ hgp1
    · have hqrest : q ∈ Srest := Finset.mem_erase.mpr ⟨hq1, hq⟩
      have h1 := hm_lt q hqrest
      have h2 := hMle q hqrest
      have h3 : -M ≤ g q := (abs_le.mp h2).1
      rw [hltilt_eq]
      have h4 : δ * g q ≥ δ * (-M) := mul_le_mul_of_nonneg_left h3 hδ.le
      have h5 : δ * (-M) = -(m / 2) := by
        dsimp only [δ]
        rw [mul_neg, div_mul_eq_mul_div, mul_div_mul_right m 2 hMpos.ne']
      linarith
  obtain ⟨ε, hε, hε_lt⟩ := exists_pos_lt_pos (S := S.erase p₀) (f := evalLine ltilt) hltilt_pos
  let l₁ : ℝ × ℝ × ℝ := (ltilt.1, ltilt.2.1, ltilt.2.2 - ε)
  have hl1_eq : ∀ q, evalLine l₁ q = evalLine ltilt q - ε := fun q => by simp [evalLine, l₁]; ring
  have hl1_p0 : evalLine l₁ p₀ < 0 := by rw [hl1_eq, hltilt_p0]; linarith
  have hl1_pos : ∀ q ∈ S, q ≠ p₀ → 0 < evalLine l₁ q := by
    intro q hq hq0
    rw [hl1_eq]
    have := hε_lt q (Finset.mem_erase.mpr ⟨hq0, hq⟩)
    linarith
  have hl1_nz : l₁.1 ≠ 0 ∨ l₁.2.1 ≠ 0 := by
    by_contra h0; push_neg at h0
    have h1 : evalLine l₁ p₀ = l₁.2.2 := by simp [evalLine, h0.1, h0.2]
    have h2 : evalLine l₁ p₁ = l₁.2.2 := by simp [evalLine, h0.1, h0.2]
    have := hl1_pos p₁ hp₁ h01.symm
    linarith
  exact ⟨l₁, hl1_nz, hl1_p0, hl1_pos⟩

private lemma pad_good_arrange (C : Colombian_config) (L₀ : Finset (ℝ × ℝ × ℝ))
    (hcard : L₀.card ≤ 2013) (hgood : Good_arrange C L₀) :
    ∃ L : Finset (ℝ × ℝ × ℝ), L.card = 2013 ∧ Good_arrange C L := by
  let S := C.R ∪ C.B
  have hM1 : ∃ M1 : ℝ, ∀ p ∈ S, p.1 < M1 := by
    by_cases hne : S.Nonempty
    · obtain ⟨p₀, _, hmax⟩ := Finset.exists_max_image S Prod.fst hne
      exact ⟨p₀.1 + 1, fun p hp => by linarith [hmax p hp]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun _ h => by rw [hne] at h; exact absurd h (Finset.notMem_empty _)⟩
  have hM2 : ∃ M2 : ℝ, ∀ l ∈ L₀, -l.2.2 < M2 := by
    by_cases hne : L₀.Nonempty
    · obtain ⟨l₀, _, hmax⟩ := Finset.exists_max_image L₀ (fun l => -l.2.2) hne
      exact ⟨-l₀.2.2 + 1, fun l hl => by linarith [hmax l hl]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun _ h => by rw [hne] at h; exact absurd h (Finset.notMem_empty _)⟩
  obtain ⟨M1, hM1⟩ := hM1
  obtain ⟨M2, hM2⟩ := hM2
  let M := max M1 M2
  let extra : ℕ → ℝ × ℝ × ℝ := fun j => (1, 0, -(M + (j : ℝ) + 1))
  let pad : Finset (ℝ × ℝ × ℝ) := (Finset.range (2013 - L₀.card)).image extra
  have hextra_inj : Function.Injective extra := by
    intro i j hij
    have h3 : -(M + (i : ℝ) + 1) = -(M + (j : ℝ) + 1) := congrArg (fun x => x.2.2) hij
    have : (i : ℝ) = (j : ℝ) := by linarith
    exact Nat.cast_injective this
  have hdisj : Disjoint L₀ pad := by
    rw [Finset.disjoint_left]
    intro l hl hpad
    rcases Finset.mem_image.mp hpad with ⟨j, -, rfl⟩
    have hlt := hM2 (extra j) hl
    have : M2 ≤ M := le_max_right M1 M2
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    simp only [extra] at hlt
    linarith
  refine ⟨L₀ ∪ pad, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hextra_inj,
        Finset.card_range]
    omega
  · rcases hgood with ⟨hnz, hne0, hsep⟩
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_union.mp hl with hl' | hl'
      · exact hnz l hl'
      · rcases Finset.mem_image.mp hl' with ⟨j, -, rfl⟩
        exact Or.inl one_ne_zero
    · intro p hp l hl
      rcases Finset.mem_union.mp hl with hl' | hl'
      · exact hne0 p hp l hl'
      · rcases Finset.mem_image.mp hl' with ⟨j, -, rfl⟩
        have hlt := hM1 p hp
        have : M1 ≤ M := le_max_left M1 M2
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        simp only [extra]
        intro h; linarith
    · rintro ⟨q, hqR, p, hpB, hall⟩
      exact hsep ⟨q, hqR, p, hpB, fun l hl => hall l (Finset.mem_union_left _ hl)⟩

private lemma upper_2013 : ∀ C : Colombian_config,
    ∃ L : Finset (ℝ × ℝ × ℝ), L.card = 2013 ∧ Good_arrange C L := by
  intro C
  let S := C.R ∪ C.B
  have hdisjRB : Disjoint C.R C.B := Finset.disjoint_iff_inter_eq_empty.mpr C.hC
  have hScard : S.card = 4027 := by
    rw [Finset.card_union_of_disjoint hdisjRB, C.hR, C.hB]
  obtain ⟨p₀, hp₀, p₁, hp₁, h01, ledge, hedge_nz, hedge0, hedge1, hedge_pos⟩ :=
    exists_hull_edge S (by omega) C.h_no_collinear
  have hcase_red : ∀ r₀ ∈ C.R, ∀ r₁ ∈ S, r₀ ≠ r₁ → ∀ le : ℝ × ℝ × ℝ,
      evalLine le r₀ = 0 → evalLine le r₁ = 0 →
      (∀ q ∈ S, q ≠ r₀ → q ≠ r₁ → 0 < evalLine le q) →
      ∃ L₀ : Finset (ℝ × ℝ × ℝ), L₀.card ≤ 2013 ∧ Good_arrange C L₀ := by
    intro r₀ hr₀ r₁ hr₁ hr01 le hle0 hle1 hle_pos
    obtain ⟨l₁, hl1_nz, hl1_r0, hl1_pos⟩ :=
      isolate_hull_vertex S (Finset.mem_union_left _ hr₀) hr₁ hr01 hle0 hle1 hle_pos
    let T := C.R.erase r₀
    have hTS : T ⊆ S := (Finset.erase_subset _ _).trans Finset.subset_union_left
    have hTcard : T.card = 2 * 1006 := by
      rw [Finset.card_erase_of_mem hr₀, C.hR]
    obtain ⟨L', hL'card, hL'nz, hL'ne0, hL'sep⟩ :=
      isolate_even S C.h_no_collinear 1006 T hTS hTcard
    refine ⟨insert l₁ L', ?_, ?_, ?_, ?_⟩
    · calc (insert l₁ L').card ≤ L'.card + 1 := Finset.card_insert_le _ _
        _ ≤ 2013 := by omega
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact hl1_nz
      · exact hL'nz l hl'
    · intro p hp l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · by_cases hpr : p = r₀
        · subst hpr; exact hl1_r0.ne
        · exact (hl1_pos p hp hpr).ne'
      · exact hL'ne0 p hp l hl'
    · rintro ⟨q, hqR, p, hpB, hall⟩
      have hpS : p ∈ S := Finset.mem_union_right _ hpB
      have hp_notR : p ∉ C.R := Finset.disjoint_right.mp hdisjRB hpB
      by_cases hqr : q = r₀
      · have hp_ne : p ≠ r₀ := fun h => hp_notR (h ▸ hr₀)
        have heq := hall l₁ (Finset.mem_insert_self _ _)
        rw [hqr] at heq
        exact sign_ne_of_pos_neg (hl1_pos p hpS hp_ne) hl1_r0 heq
      · have hqT : q ∈ T := Finset.mem_erase.mpr ⟨hqr, hqR⟩
        have hpST : p ∈ S \ T := Finset.mem_sdiff.mpr ⟨hpS, fun h => hp_notR (Finset.erase_subset _ _ h)⟩
        obtain ⟨l, hl, hsep⟩ := hL'sep q hqT p hpST
        exact hsep (hall l (Finset.mem_insert_of_mem hl)).symm
  by_cases hp0R : p₀ ∈ C.R
  · obtain ⟨L₀, hcard, hgood⟩ := hcase_red p₀ hp0R p₁ hp₁ h01 ledge hedge0 hedge1 hedge_pos
    exact pad_good_arrange C L₀ hcard hgood
  · by_cases hp1R : p₁ ∈ C.R
    · obtain ⟨L₀, hcard, hgood⟩ :=
        hcase_red p₁ hp1R p₀ hp₀ h01.symm ledge hedge1 hedge0 (fun q hq h1 h0 => hedge_pos q hq h0 h1)
      exact pad_good_arrange C L₀ hcard hgood
    · have hp0B : p₀ ∈ C.B := by
        rcases Finset.mem_union.mp hp₀ with h | h
        · exact absurd h hp0R
        · exact h
      have hp1B : p₁ ∈ C.B := by
        rcases Finset.mem_union.mp hp₁ with h | h
        · exact absurd h hp1R
        · exact h
      let Srest := (S.erase p₀).erase p₁
      obtain ⟨ε, hε, hε_lt⟩ := exists_pos_lt_pos (S := Srest) (f := evalLine ledge) (fun q hq => by
        have hq1 := Finset.mem_erase.mp hq
        have hq2 := Finset.mem_erase.mp hq1.2
        exact hedge_pos q hq2.2 hq2.1 hq1.1)
      let l₁ : ℝ × ℝ × ℝ := (ledge.1, ledge.2.1, ledge.2.2 - ε)
      have hl1_eq : ∀ q, evalLine l₁ q = evalLine ledge q - ε := fun q => by simp [evalLine, l₁]; ring
      have hl1_p0 : evalLine l₁ p₀ < 0 := by rw [hl1_eq, hedge0]; linarith
      have hl1_p1 : evalLine l₁ p₁ < 0 := by rw [hl1_eq, hedge1]; linarith
      have hl1_pos : ∀ q ∈ S, q ≠ p₀ → q ≠ p₁ → 0 < evalLine l₁ q := by
        intro q hq hq0 hq1
        rw [hl1_eq]
        have := hε_lt q (Finset.mem_erase.mpr ⟨hq1, Finset.mem_erase.mpr ⟨hq0, hq⟩⟩)
        linarith
      let T := (C.B.erase p₀).erase p₁
      have hTS : T ⊆ S :=
        (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans Finset.subset_union_right)
      have hp1_er : p₁ ∈ C.B.erase p₀ := Finset.mem_erase.mpr ⟨h01.symm, hp1B⟩
      have hTcard : T.card = 2 * 1006 := by
        rw [Finset.card_erase_of_mem hp1_er, Finset.card_erase_of_mem hp0B, C.hB]
      obtain ⟨L', hL'card, hL'nz, hL'ne0, hL'sep⟩ :=
        isolate_even S C.h_no_collinear 1006 T hTS hTcard
      have hL0 : ∃ L₀ : Finset (ℝ × ℝ × ℝ), L₀.card ≤ 2013 ∧ Good_arrange C L₀ := by
        refine ⟨insert l₁ L', ?_, ?_, ?_, ?_⟩
        · calc (insert l₁ L').card ≤ L'.card + 1 := Finset.card_insert_le _ _
            _ ≤ 2013 := by omega
        · intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hl'
          · exact hedge_nz
          · exact hL'nz l hl'
        · intro p hp l hl
          rcases Finset.mem_insert.mp hl with rfl | hl'
          · by_cases hp0' : p = p₀
            · subst hp0'; exact hl1_p0.ne
            · by_cases hp1' : p = p₁
              · subst hp1'; exact hl1_p1.ne
              · exact (hl1_pos p hp hp0' hp1').ne'
          · exact hL'ne0 p hp l hl'
        · rintro ⟨q, hqR, p, hpB, hall⟩
          have hqS : q ∈ S := Finset.mem_union_left _ hqR
          have hq_notB : q ∉ C.B := Finset.disjoint_left.mp hdisjRB hqR
          have hq0 : q ≠ p₀ := fun h => hq_notB (h ▸ hp0B)
          have hq1 : q ≠ p₁ := fun h => hq_notB (h ▸ hp1B)
          by_cases hp0' : p = p₀
          · subst hp0'
            have heq := hall l₁ (Finset.mem_insert_self _ _)
            exact sign_ne_of_neg_pos hl1_p0 (hl1_pos q hqS hq0 hq1) heq
          · by_cases hp1' : p = p₁
            · subst hp1'
              have heq := hall l₁ (Finset.mem_insert_self _ _)
              exact sign_ne_of_neg_pos hl1_p1 (hl1_pos q hqS hq0 hq1) heq
            · have hpT : p ∈ T :=
                Finset.mem_erase.mpr ⟨hp1', Finset.mem_erase.mpr ⟨hp0', hpB⟩⟩
              have hqST : q ∈ S \ T := Finset.mem_sdiff.mpr ⟨hqS, fun h =>
                hq_notB ((Finset.erase_subset _ _) ((Finset.erase_subset _ _) h))⟩
              obtain ⟨l, hl, hsep⟩ := hL'sep p hpT q hqST
              exact hsep (hall l (Finset.mem_insert_of_mem hl))
      obtain ⟨L₀, hcard, hgood⟩ := hL0
      exact pad_good_arrange C L₀ hcard hgood

/--
A configuration of $4027$ points in the plane is called Colombian if it consists of $2013$ red points and $2014$ blue points, and no three of the points of the configuration are collinear. By drawing some lines, the plane is divided into several regions. An arrangement of lines is good for a Colombian configuration if the following two conditions are satisfied: (1) no line passes through any point of the configuration; (2)no region contains points of both colours. Find the least value of $k$ such that for any Colombian configuration of $4027$ points, there is a good arrangement of $k$ lines.
-/
theorem imo_2013_p2 : IsLeast
    {k | ∀ C : Colombian_config, ∃ L : Finset (ℝ × ℝ × ℝ), L.card = k ∧ Good_arrange C L}
    imo_2013_p2_solution := by
  constructor
  · exact upper_2013
  · intro k hk
    exact lower_general k hk
