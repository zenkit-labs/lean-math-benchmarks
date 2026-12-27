import Mathlib

open Affine.Simplex EuclideanGeometry Real
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private def det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma euclid_dist_sq (P Q : ℝ²) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma euclid_norm_sq (u : ℝ²) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := euclid_dist_sq u 0
  simpa [dist_zero_right] using h

private lemma euclid_inner_eq (u v : ℝ²) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma lagrange_id (u v : ℝ²) :
    det2 u v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [det2, euclid_inner_eq, euclid_norm_sq, euclid_norm_sq]
  ring

private lemma det2_linear_comb (v₁ v₂ : ℝ²) (p₁ q₁ p₂ q₂ : ℝ) :
    det2 (p₁ • v₁ + q₁ • v₂) (p₂ • v₁ + q₂ • v₂) = (p₁ * q₂ - q₁ * p₂) * det2 v₁ v₂ := by
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma inner_linear_comb (v₁ v₂ : ℝ²) (p₁ q₁ p₂ q₂ : ℝ) :
    inner ℝ (p₁ • v₁ + q₁ • v₂) (p₂ • v₁ + q₂ • v₂) =
      p₁ * p₂ * ‖v₁‖ ^ 2 + (p₁ * q₂ + q₁ * p₂) * inner ℝ v₁ v₂ + q₁ * q₂ * ‖v₂‖ ^ 2 := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm v₂ v₁]
  ring

private lemma norm_sq_linear_comb (v₁ v₂ : ℝ²) (p q : ℝ) :
    ‖p • v₁ + q • v₂‖ ^ 2 = p ^ 2 * ‖v₁‖ ^ 2 + 2 * p * q * inner ℝ v₁ v₂ + q ^ 2 * ‖v₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_linear_comb]
  ring

private lemma det2_eq_zero_of_collinear {P Q R : ℝ²} (h : Collinear ℝ ({P, Q, R} : Set ℝ²)) :
    det2 (P -ᵥ Q) (R -ᵥ Q) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨rP, hrP⟩ := hv P (by simp)
  obtain ⟨rQ, hrQ⟩ := hv Q (by simp)
  obtain ⟨rR, hrR⟩ := hv R (by simp)
  rw [hrP, hrQ, hrR]
  simp only [vadd_vsub_vadd_cancel_right, ← sub_smul, det2, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det2_ne_zero_of_affineIndependent {A B C : ℝ²}
    (tri : AffineIndependent ℝ ![A, B, C]) :
    det2 (B -ᵥ A) (C -ᵥ A) ≠ 0 := by
  intro h0
  have hcol : Collinear ℝ (Set.range ![A, B, C]) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hBA : B -ᵥ A = 0
    · refine ⟨A, C -ᵥ A, ?_⟩
      rintro x ⟨i, rfl⟩
      match i with
      | 0 => exact ⟨0, by simp⟩
      | 1 => exact ⟨0, by simp [sub_eq_zero.mp hBA]⟩
      | 2 => exact ⟨1, by simp⟩
    · refine ⟨A, B -ᵥ A, ?_⟩
      rintro x ⟨i, rfl⟩
      match i with
      | 0 => exact ⟨0, by simp⟩
      | 1 => exact ⟨1, by simp⟩
      | 2 =>
        have hnorm : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 ≠ 0 := by
          intro hz
          apply hBA
          ext j
          match j with
          | 0 =>
            simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.zero_apply]
            nlinarith only [hz, sq_nonneg (B 1 - A 1)]
          | 1 =>
            simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.zero_apply]
            nlinarith only [hz, sq_nonneg (B 0 - A 0)]
        refine ⟨((C 0 - A 0) * (B 0 - A 0) + (C 1 - A 1) * (B 1 - A 1)) /
            ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2), ?_⟩
        simp only [det2, vsub_eq_sub, PiLp.sub_apply] at h0
        ext j
        match j with
        | 0 =>
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hnorm]
          linear_combination -(B 1 - A 1) * h0
        | 1 =>
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hnorm]
          linear_combination (B 0 - A 0) * h0
  have h1 := tri.finrank_vectorSpan (Fintype.card_fin 3)
  have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ![A, B, C])) ≤ 1 :=
    collinear_iff_finrank_le_one.mp hcol
  omega

private lemma exists_coords_of_det2_ne_zero {v₁ v₂ : ℝ²} (h : det2 v₁ v₂ ≠ 0) (w : ℝ²) :
    ∃ u v : ℝ, w = u • v₁ + v • v₂ := by
  refine ⟨det2 w v₂ / det2 v₁ v₂, det2 v₁ w / det2 v₁ v₂, ?_⟩
  have hd : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := h
  ext i
  match i with
  | 0 =>
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    ring
  | 1 =>
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    ring

private lemma triangle_height_mul_dist {A B C : ℝ²} (tri : AffineIndependent ℝ ![A, B, C]) :
    let s : Affine.Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
    s.height 0 * dist B C = |det2 (B -ᵥ A) (C -ᵥ A)| ∧
    s.height 1 * dist C A = |det2 (B -ᵥ A) (C -ᵥ A)| ∧
    s.height 2 * dist A B = |det2 (B -ᵥ A) (C -ᵥ A)| := by
  intro s
  have aux : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      s.height i * dist (s.points j) (s.points k) =
        |det2 (s.points j -ᵥ s.points i) (s.points k -ᵥ s.points i)| := by
    intro i j k hij hik hjk
    have hmem : s.altitudeFoot i ∈ affineSpan ℝ (s.points '' {i}ᶜ) :=
      s.altitudeFoot_mem_affineSpan_image_compl i
    have hcompl : s.points '' ({i}ᶜ : Set (Fin 3)) = {s.points j, s.points k} := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have : m = i ∨ m = j ∨ m = k := by clear hmem; omega
        rcases this with rfl | rfl | rfl
        · exact (hm rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨j, hij.symm, rfl⟩
        · exact ⟨k, hik.symm, rfl⟩
    rw [hcompl] at hmem
    have hcol : Collinear ℝ ({s.altitudeFoot i, s.points j, s.points k} : Set ℝ²) := by
      rw [collinear_iff_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))]
      refine ⟨s.points k -ᵥ s.points j, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
        obtain ⟨r, hr⟩ := hmem
        refine ⟨r, ?_⟩
        rw [← hr, AffineMap.lineMap_apply]
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hdet_foot : det2 (s.altitudeFoot i -ᵥ s.points j) (s.points k -ᵥ s.points j) = 0 :=
      det2_eq_zero_of_collinear hcol
    have hortho : inner ℝ (s.points i -ᵥ s.altitudeFoot i) (s.points k -ᵥ s.points j) = 0 := by
      have h1 := s.inner_vsub_vsub_altitudeFoot_eq_height_sq hij
      have h2 := s.inner_vsub_vsub_altitudeFoot_eq_height_sq hik
      have hsub : s.points k -ᵥ s.points j =
          (s.points i -ᵥ s.points j) - (s.points i -ᵥ s.points k) := by
        simp [vsub_eq_sub]
      rw [hsub, inner_sub_right,
        real_inner_comm (s.points i -ᵥ s.points j) (s.points i -ᵥ s.altitudeFoot i),
        real_inner_comm (s.points i -ᵥ s.points k) (s.points i -ᵥ s.altitudeFoot i),
        h1, h2, sub_self]
    have hdet_eq : det2 (s.points i -ᵥ s.altitudeFoot i) (s.points k -ᵥ s.points j) =
        -det2 (s.points j -ᵥ s.points i) (s.points k -ᵥ s.points i) := by
      simp only [det2, vsub_eq_sub, PiLp.sub_apply] at hdet_foot ⊢
      linarith only [hdet_foot]
    have hlag := lagrange_id (s.points i -ᵥ s.altitudeFoot i) (s.points k -ᵥ s.points j)
    rw [hortho, zero_pow two_ne_zero, add_zero, hdet_eq, neg_sq] at hlag
    have hsq : (s.height i * dist (s.points j) (s.points k)) ^ 2 =
        |det2 (s.points j -ᵥ s.points i) (s.points k -ᵥ s.points i)| ^ 2 := by
      rw [sq_abs, mul_pow, height, dist_eq_norm_vsub, dist_comm, dist_eq_norm_vsub, hlag]
    have hnn : 0 ≤ s.height i * dist (s.points j) (s.points k) :=
      mul_nonneg (s.height_pos i).le dist_nonneg
    have hnn2 : 0 ≤ |det2 (s.points j -ᵥ s.points i) (s.points k -ᵥ s.points i)| := abs_nonneg _
    nlinarith only [hsq, hnn, hnn2]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := aux 0 1 2 (by decide) (by decide) (by decide)
    simpa [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h0
  · have h1 := aux 1 2 0 (by decide) (by decide) (by decide)
    have hd : det2 (C -ᵥ B) (A -ᵥ B) = det2 (B -ᵥ A) (C -ᵥ A) := by
      simp only [det2, vsub_eq_sub, PiLp.sub_apply]; ring
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h1
    rwa [hd] at h1
  · have h2 := aux 2 0 1 (by decide) (by decide) (by decide)
    have hd : det2 (A -ᵥ C) (B -ᵥ C) = det2 (B -ᵥ A) (C -ᵥ A) := by
      simp only [det2, vsub_eq_sub, PiLp.sub_apply]; ring
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h2
    rwa [hd] at h2

private lemma incenter_barycentric {A B C I : ℝ²} (tri : AffineIndependent ℝ ![A, B, C])
    (hI : I = incenter ⟨![A, B, C], tri⟩) :
    dist B C • (A -ᵥ I) + dist C A • (B -ᵥ I) + dist A B • (C -ᵥ I) = 0 := by
  let s : Affine.Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
  set a := dist B C
  set b := dist C A
  set c := dist A B
  set Δ := |det2 (B -ᵥ A) (C -ᵥ A)|
  have hΔpos : 0 < Δ := abs_pos.mpr (det2_ne_zero_of_affineIndependent tri)
  have ⟨hh0, hh1, hh2⟩ := triangle_height_mul_dist tri
  have hinv0 : (s.height 0)⁻¹ = a / Δ := by
    rw [eq_div_iff hΔpos.ne', show Δ = s.height 0 * a from hh0.symm,
      inv_mul_cancel_left₀ (s.height_pos 0).ne']
  have hinv1 : (s.height 1)⁻¹ = b / Δ := by
    rw [eq_div_iff hΔpos.ne', show Δ = s.height 1 * b from hh1.symm,
      inv_mul_cancel_left₀ (s.height_pos 1).ne']
  have hinv2 : (s.height 2)⁻¹ = c / Δ := by
    rw [eq_div_iff hΔpos.ne', show Δ = s.height 2 * c from hh2.symm,
      inv_mul_cancel_left₀ (s.height_pos 2).ne']
  have hsum_unnorm : ∑ i : Fin 3, s.excenterWeightsUnnorm ∅ i = (a + b + c) / Δ := by
    rw [Fin.sum_univ_three]
    simp only [excenterWeightsUnnorm_empty_apply, hinv0, hinv1, hinv2]
    ring
  have habc_pos : 0 < a + b + c := by
    have hpos := s.sum_excenterWeightsUnnorm_empty_pos
    rw [hsum_unnorm] at hpos
    exact (div_pos_iff_of_pos_right hΔpos).mp hpos
  have hw0 : s.excenterWeights ∅ 0 = a / (a + b + c) := by
    rw [excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_unnorm,
      excenterWeightsUnnorm_empty_apply, hinv0]
    field_simp [hΔpos.ne', habc_pos.ne']
  have hw1 : s.excenterWeights ∅ 1 = b / (a + b + c) := by
    rw [excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_unnorm,
      excenterWeightsUnnorm_empty_apply, hinv1]
    field_simp [hΔpos.ne', habc_pos.ne']
  have hw2 : s.excenterWeights ∅ 2 = c / (a + b + c) := by
    rw [excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_unnorm,
      excenterWeightsUnnorm_empty_apply, hinv2]
    field_simp [hΔpos.ne', habc_pos.ne']
  have hcomb : I = Finset.univ.affineCombination ℝ s.points (s.excenterWeights ∅) := by
    rw [hI, incenter_eq_affineCombination]
  have hsum1 : ∑ i : Fin 3, s.excenterWeights ∅ i = 1 :=
    s.excenterExists_empty.sum_excenterWeights_eq_one
  have hvsub : ∑ i : Fin 3, s.excenterWeights ∅ i • (s.points i -ᵥ I) = 0 := by
    have h1 := Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      Finset.univ (s.excenterWeights ∅) s.points hsum1 I
    rw [← hcomb] at h1
    have h2 : Finset.univ.weightedVSubOfPoint s.points I (s.excenterWeights ∅) = 0 := by
      have := congr_arg (· -ᵥ I) h1
      simpa using this.symm
    simpa [Finset.weightedVSubOfPoint_apply] using h2
  rw [Fin.sum_univ_three, hw0, hw1, hw2] at hvsub
  simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hvsub
  have hmul := congr_arg ((a + b + c) • ·) hvsub
  simp only [smul_add, smul_smul, smul_zero] at hmul
  have ha' : (a + b + c) * (a / (a + b + c)) = a := by field_simp [habc_pos.ne']
  have hb' : (a + b + c) * (b / (a + b + c)) = b := by field_simp [habc_pos.ne']
  have hc' : (a + b + c) * (c / (a + b + c)) = c := by field_simp [habc_pos.ne']
  rw [ha', hb', hc'] at hmul
  exact hmul

private lemma incenter_gram {A B C I : ℝ²} (tri : AffineIndependent ℝ ![A, B, C])
    (hI : I = incenter ⟨![A, B, C], tri⟩)
    {a b c x y z s : ℝ}
    (ha_d : dist B C = a) (hb_d : dist C A = b) (hc_d : dist A B = c)
    (hx_d : (b + c - a) / 2 = x) (hy_d : (a + c - b) / 2 = y)
    (hz_d : (a + b - c) / 2 = z) (hs_d : x + y + z = s) :
    0 < x ∧ 0 < y ∧ 0 < z ∧
    det2 (B -ᵥ I) (C -ᵥ I) ≠ 0 ∧
    ‖B -ᵥ I‖ ^ 2 = a * c * y / s ∧
    ‖C -ᵥ I‖ ^ 2 = a * b * z / s ∧
    inner ℝ (B -ᵥ I) (C -ᵥ I) = -(a * y * z) / s := by
  have hdet : det2 (B -ᵥ A) (C -ᵥ A) ≠ 0 := det2_ne_zero_of_affineIndependent tri
  have ha2 : a ^ 2 = ‖B -ᵥ C‖ ^ 2 := by rw [← ha_d, dist_eq_norm_vsub]
  have hb2 : b ^ 2 = ‖C -ᵥ A‖ ^ 2 := by rw [← hb_d, dist_eq_norm_vsub]
  have hc2 : c ^ 2 = ‖B -ᵥ A‖ ^ 2 := by rw [← hc_d, dist_comm, dist_eq_norm_vsub]
  have hheron : 4 * det2 (B -ᵥ A) (C -ᵥ A) ^ 2 =
      (b + c + a) * (b + c - a) * (a + c - b) * (a + b - c) := by
    have hdot : 2 * inner ℝ (B -ᵥ A) (C -ᵥ A) = c ^ 2 + b ^ 2 - a ^ 2 := by
      have hBC : B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) := by simp [vsub_eq_sub]
      rw [ha2, hBC, norm_sub_sq_real, ← hc2, ← hb2]
      ring
    have hlag := lagrange_id (B -ᵥ A) (C -ᵥ A)
    rw [← hc2, ← hb2] at hlag
    linear_combination 4 * hlag - (2 * inner ℝ (B -ᵥ A) (C -ᵥ A) + (c ^ 2 + b ^ 2 - a ^ 2)) * hdot
  have hpos_h : 0 < (b + c + a) * (b + c - a) * (a + c - b) * (a + b - c) := by
    rw [← hheron]; positivity
  have h1 : 0 ≤ b + c - a := by
    rw [← ha_d, ← hb_d, ← hc_d]
    linarith [dist_triangle B A C, dist_comm B A, dist_comm A C]
  have h2 : 0 ≤ a + c - b := by
    rw [← ha_d, ← hb_d, ← hc_d]
    linarith [dist_triangle C B A, dist_comm C B, dist_comm B A]
  have h3 : 0 ≤ a + b - c := by
    rw [← ha_d, ← hb_d, ← hc_d]
    linarith [dist_triangle A C B, dist_comm A C, dist_comm C B]
  have hx : 0 < x := by
    have hne : b + c - a ≠ 0 := by intro heq; rw [heq] at hpos_h; simp at hpos_h
    linarith [lt_of_le_of_ne h1 hne.symm, hx_d]
  have hy : 0 < y := by
    have hne : a + c - b ≠ 0 := by intro heq; rw [heq] at hpos_h; simp at hpos_h
    linarith [lt_of_le_of_ne h2 hne.symm, hy_d]
  have hz : 0 < z := by
    have hne : a + b - c ≠ 0 := by intro heq; rw [heq] at hpos_h; simp at hpos_h
    linarith [lt_of_le_of_ne h3 hne.symm, hz_d]
  have ha : a = y + z := by linarith only [hx_d, hy_d, hz_d]
  have hb : b = z + x := by linarith only [hx_d, hy_d, hz_d]
  have hc : c = x + y := by linarith only [hx_d, hy_d, hz_d]
  have ha_pos : 0 < a := by linarith only [ha, hy, hz]
  have hs_pos : 0 < s := by linarith only [hs_d, hx, hy, hz]
  have hbary := incenter_barycentric tri hI
  rw [ha_d, hb_d, hc_d] at hbary
  have hAI : A -ᵥ I = (-(b / a)) • (B -ᵥ I) + (-(c / a)) • (C -ᵥ I) := by
    have h1' : a • (A -ᵥ I) = (-b) • (B -ᵥ I) + (-c) • (C -ᵥ I) := by
      ext i
      have hi := congr_arg (fun w : ℝ² => w i) hbary
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
      linarith only [hi]
    have h2' := congr_arg (a⁻¹ • ·) h1'
    simp only [smul_add, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul] at h2'
    rw [h2']; congr 1 <;> congr 1 <;> field_simp [ha_pos.ne']
  have hdetBC : det2 (B -ᵥ I) (C -ᵥ I) ≠ 0 := by
    have hBA : B -ᵥ A = (1 + b / a) • (B -ᵥ I) + (c / a) • (C -ᵥ I) := by
      have : B -ᵥ A = (B -ᵥ I) - (A -ᵥ I) := by simp [vsub_eq_sub]
      rw [this, hAI]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hCA : C -ᵥ A = (b / a) • (B -ᵥ I) + (1 + c / a) • (C -ᵥ I) := by
      have : C -ᵥ A = (C -ᵥ I) - (A -ᵥ I) := by simp [vsub_eq_sub]
      rw [this, hAI]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hBA, hCA, det2_linear_comb] at hdet
    intro h0; rw [h0, mul_zero] at hdet; exact hdet rfl
  generalize hgBB_d : ‖B -ᵥ I‖ ^ 2 = gBB
  generalize hgCC_d : ‖C -ᵥ I‖ ^ 2 = gCC
  generalize hgBC_d : inner ℝ (B -ᵥ I) (C -ᵥ I) = gBC
  have eq1 : gBB - 2 * gBC + gCC = a ^ 2 := by
    have hBC : B -ᵥ C = (B -ᵥ I) - (C -ᵥ I) := by simp [vsub_eq_sub]
    rw [ha2, hBC, norm_sub_sq_real, hgBB_d, hgCC_d, hgBC_d]
  have eq2 : (b / a) ^ 2 * gBB + 2 * (b / a) * (1 + c / a) * gBC + (1 + c / a) ^ 2 * gCC = b ^ 2 := by
    have hCA : C -ᵥ A = (b / a) • (B -ᵥ I) + (1 + c / a) • (C -ᵥ I) := by
      have : C -ᵥ A = (C -ᵥ I) - (A -ᵥ I) := by simp [vsub_eq_sub]
      rw [this, hAI]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hb2, hCA, norm_sq_linear_comb, hgBB_d, hgCC_d, hgBC_d]
  have eq3 : (1 + b / a) ^ 2 * gBB + 2 * (1 + b / a) * (c / a) * gBC + (c / a) ^ 2 * gCC = c ^ 2 := by
    have hBA : B -ᵥ A = (1 + b / a) • (B -ᵥ I) + (c / a) • (C -ᵥ I) := by
      have : B -ᵥ A = (B -ᵥ I) - (A -ᵥ I) := by simp [vsub_eq_sub]
      rw [this, hAI]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hc2, hBA, norm_sq_linear_comb, hgBB_d, hgCC_d, hgBC_d]
  have eq2' : b ^ 2 * gBB + 2 * b * (a + c) * gBC + (a + c) ^ 2 * gCC = a ^ 2 * b ^ 2 := by
    have h := congr_arg (a ^ 2 * ·) eq2
    field_simp [ha_pos.ne'] at h
    linarith only [h]
  have eq3' : (a + b) ^ 2 * gBB + 2 * (a + b) * c * gBC + c ^ 2 * gCC = a ^ 2 * c ^ 2 := by
    have h := congr_arg (a ^ 2 * ·) eq3
    field_simp [ha_pos.ne'] at h
    linarith only [h]
  have hrelC : y * gCC = -(b * gBC) := by
    have hsub : (a + b + c) * (2 * (y * gCC + b * gBC)) = 0 := by
      have hid : (a + b + c) * (2 * (y * gCC + b * gBC)) =
          (b ^ 2 * gBB + 2 * b * (a + c) * gBC + (a + c) ^ 2 * gCC - a ^ 2 * b ^ 2) -
          b ^ 2 * (gBB - 2 * gBC + gCC - a ^ 2) := by
        rw [ha, hb, hc]; ring
      rw [hid]; linear_combination eq2' - b ^ 2 * eq1
    have habc : a + b + c ≠ 0 := by linarith only [ha, hb, hc, hx, hy, hz]
    have h2' : 2 * (y * gCC + b * gBC) = 0 := (mul_eq_zero.mp hsub).resolve_left habc
    linarith only [h2']
  have hrelB : z * gBB = -(c * gBC) := by
    have hsub : (a + b + c) * (2 * (z * gBB + c * gBC)) = 0 := by
      have hid : (a + b + c) * (2 * (z * gBB + c * gBC)) =
          ((a + b) ^ 2 * gBB + 2 * (a + b) * c * gBC + c ^ 2 * gCC - a ^ 2 * c ^ 2) -
          c ^ 2 * (gBB - 2 * gBC + gCC - a ^ 2) := by
        rw [ha, hb, hc]; ring
      rw [hid]; linear_combination eq3' - c ^ 2 * eq1
    have habc : a + b + c ≠ 0 := by linarith only [ha, hb, hc, hx, hy, hz]
    have h2' : 2 * (z * gBB + c * gBC) = 0 := (mul_eq_zero.mp hsub).resolve_left habc
    linarith only [h2']
  have hgBC : gBC = -(a * y * z) / s := by
    rw [eq_div_iff hs_pos.ne']
    have h1' : y * (z * gBB) + z * (y * gCC) - 2 * y * z * gBC = a ^ 2 * y * z := by
      linear_combination y * z * eq1
    rw [hrelB, hrelC] at h1'
    have h2' : a * (s * gBC + a * y * z) = 0 := by
      have h3' : -(a * (s * gBC)) = y * -(c * gBC) + z * -(b * gBC) - 2 * y * z * gBC := by
        rw [← hs_d, ha, hb, hc]; ring
      linarith only [h3', h1']
    have := (mul_eq_zero.mp h2').resolve_left ha_pos.ne'
    linarith only [this]
  have hgBB : gBB = a * c * y / s := by
    have hbc_s : s * gBC = -(a * y * z) := by rw [hgBC]; field_simp [hs_pos.ne']
    have h1' : z * (s * gBB - a * c * y) = 0 := by
      linear_combination s * hrelB - c * hbc_s
    have h2' := (mul_eq_zero.mp h1').resolve_left hz.ne'
    rw [eq_div_iff hs_pos.ne']; linarith only [h2']
  have hgCC : gCC = a * b * z / s := by
    have hbc_s : s * gBC = -(a * y * z) := by rw [hgBC]; field_simp [hs_pos.ne']
    have h1' : y * (s * gCC - a * b * z) = 0 := by
      linear_combination s * hrelC - b * hbc_s
    have h2' := (mul_eq_zero.mp h1').resolve_left hy.ne'
    rw [eq_div_iff hs_pos.ne']; linarith only [h2']
  exact ⟨hx, hy, hz, hdetBC, hgBB, hgCC, hgBC⟩

private lemma second_inter_coords
    {A B C I E U L X : ℝ²}
    (tri : AffineIndependent ℝ ![A, B, C])
    (hI : I = incenter ⟨![A, B, C], tri⟩)
    (hE : Collinear ℝ ({E, B, I} : Set ℝ²) ∧ Collinear ℝ ({E, A, C} : Set ℝ²))
    (hU : Sbtw ℝ A U B ∧ dist A U = dist A E)
    (hL : ∠ A I L = π / 2 ∧ Collinear ℝ ({L, B, C} : Set ℝ²))
    (hX : X ≠ L ∧ Cospherical ({X, I, L, C} : Set ℝ²) ∧ Collinear ℝ ({X, L, U} : Set ℝ²))
    {a b c x y z s D : ℝ}
    (ha_d : dist B C = a) (hb_d : dist C A = b) (hc_d : dist A B = c)
    (hbc : b ≠ c)
    (hx_d : (b + c - a) / 2 = x) (hy_d : (a + c - b) / 2 = y)
    (hz_d : (a + b - c) / 2 = z) (hs_d : x + y + z = s)
    (hD_d : a ^ 3 + a ^ 2 * (b + c) - a * (b ^ 2 + c ^ 2) + 3 * a * b * c -
      (b ^ 3 + c ^ 3) + b * c * (b + c) = D) :
    X -ᵥ I =
      (b * (b - c) * (a + b - c) * (a + b + c) / (a * D)) • (B -ᵥ I) +
      (c * ((b - c) ^ 2 * (a + b + c) - a ^ 2 * (a + c)) / (a * D)) • (C -ᵥ I) := by
  have ⟨hx, hy, hz, hdetBC, hgBB, hgCC, hgBC⟩ :=
    incenter_gram tri hI ha_d hb_d hc_d hx_d hy_d hz_d hs_d
  have ha_eq : a = y + z := by linarith only [hx_d, hy_d, hz_d]
  have hb_eq : b = z + x := by linarith only [hx_d, hy_d, hz_d]
  have hc_eq : c = x + y := by linarith only [hx_d, hy_d, hz_d]
  have ha_pos : 0 < a := by linarith only [ha_eq, hy, hz]
  have hb_pos : 0 < b := by linarith only [hb_eq, hz, hx]
  have hc_pos : 0 < c := by linarith only [hc_eq, hx, hy]
  have hs_pos : 0 < s := by linarith only [hs_d, hx, hy, hz]
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hD_eq : D = x ^ 2 * y + x ^ 2 * z + x * y ^ 2 + 10 * x * y * z +
      x * z ^ 2 + 9 * y ^ 2 * z + 9 * y * z ^ 2 := by
    rw [← hD_d, ha_eq, hb_eq, hc_eq]; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hbary := incenter_barycentric tri hI
  rw [ha_d, hb_d, hc_d] at hbary
  set vB := B -ᵥ I
  set vC := C -ᵥ I
  have hAI : A -ᵥ I = (-(b / a)) • vB + (-(c / a)) • vC := by
    have h1 : a • (A -ᵥ I) = (-b) • vB + (-c) • vC := by
      ext i
      have hi := congr_arg (fun w : ℝ² => w i) hbary
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
      linarith only [hi]
    have h2 := congr_arg (a⁻¹ • ·) h1
    simp only [smul_add, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul] at h2
    rw [h2]; congr 1 <;> congr 1 <;> field_simp [ha_pos.ne']
  -- Step 1: E -ᵥ I = (-(b / (a + c))) • vB
  have hEI : E -ᵥ I = (-(b / (a + c))) • vB + (0 : ℝ) • vC := by
    obtain ⟨uE, vE, hE_eq⟩ := exists_coords_of_det2_ne_zero hdetBC (E -ᵥ I)
    have hd1 := det2_eq_zero_of_collinear hE.1
    have hEBI : det2 (E -ᵥ I) (B -ᵥ I) = 0 := by
      have h1 : E -ᵥ B = (E -ᵥ I) - (B -ᵥ I) := by simp [vsub_eq_sub]
      have h2 : I -ᵥ B = -(B -ᵥ I) := by simp [vsub_eq_sub]
      rw [h1, h2] at hd1
      simp only [det2, PiLp.sub_apply, PiLp.neg_apply] at hd1 ⊢
      linarith only [hd1]
    rw [hE_eq] at hEBI
    have hEBI' := det2_linear_comb vB vC uE vE 1 0
    simp only [one_smul, zero_smul, add_zero, mul_zero, mul_one, zero_sub] at hEBI'
    rw [hEBI'] at hEBI
    have hvE : vE = 0 := by
      have := (mul_eq_zero.mp hEBI).resolve_right hdetBC
      linarith only [this]
    have hd2 := det2_eq_zero_of_collinear hE.2
    have hEC : E -ᵥ C = uE • vB + (-1 : ℝ) • vC := by
      have : E -ᵥ C = (E -ᵥ I) - vC := by simp [vC, vsub_eq_sub]
      rw [this, hE_eq, hvE]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hAC : A -ᵥ C = (-(b / a)) • vB + (-(c / a) - 1) • vC := by
      have : A -ᵥ C = (A -ᵥ I) - vC := by simp [vC, vsub_eq_sub]
      rw [this, hAI]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hEAC : det2 (E -ᵥ C) (A -ᵥ C) = 0 := by
      have h1 : E -ᵥ A = (E -ᵥ C) - (A -ᵥ C) := by simp [vsub_eq_sub]
      have h2 : C -ᵥ A = -(A -ᵥ C) := by simp [vsub_eq_sub]
      rw [h1, h2] at hd2
      simp only [det2, PiLp.sub_apply, PiLp.neg_apply] at hd2 ⊢
      linarith only [hd2]
    rw [hEC, hAC, det2_linear_comb] at hEAC
    have huE_eq : uE * (-(c / a) - 1) - (-1) * (-(b / a)) = 0 :=
      (mul_eq_zero.mp hEAC).resolve_right hdetBC
    have huE : uE = -(b / (a + c)) := by
      have hac : a + c ≠ 0 := by linarith only [ha_pos, hc_pos]
      field_simp [ha_pos.ne', hac] at huE_eq ⊢
      linarith only [huE_eq]
    rw [hE_eq, huE, hvE]
  -- Step 2: dist A E = b * c / (a + c), hence U -ᵥ I
  have hUI : U -ᵥ I = (b * (b - c) / (a * (a + c))) • vB + (-(2 * c * y) / (a * (a + c))) • vC := by
    have hEA : E -ᵥ A = (c / (a + c)) • (C -ᵥ A) := by
      have h1 : E -ᵥ A = (E -ᵥ I) - (A -ᵥ I) := by simp [vsub_eq_sub]
      have h2 : C -ᵥ A = vC - (A -ᵥ I) := by simp [vC, vsub_eq_sub]
      rw [h1, h2, hEI, hAI]
      have hac : a + c ≠ 0 := by linarith only [ha_pos, hc_pos]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [ha_pos.ne', hac]
      ring
    have hdAE : dist A E = b * c / (a + c) := by
      rw [dist_comm, dist_eq_norm_vsub, hEA, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), ← dist_eq_norm_vsub, hb_d]
      ring
    obtain ⟨t, ht, hUt⟩ := hU.1.wbtw
    have hdAU : dist A U = t * c := by
      rw [dist_comm, ← hUt, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, hc_d]
    have ht_eq : t = b / (a + c) := by
      have h1 : t * c = b * c / (a + c) := by linarith only [hU.2, hdAE, hdAU]
      have hac : a + c ≠ 0 := by linarith only [ha_pos, hc_pos]
      field_simp [hc_pos.ne', hac] at h1 ⊢
      linarith only [h1]
    have hU_eq : U -ᵥ I = (1 - t) • (A -ᵥ I) + t • vB := by
      have : U -ᵥ I = (AffineMap.lineMap A B t) -ᵥ I := by rw [hUt]
      rw [this, AffineMap.lineMap_apply]
      ext i
      simp only [vB, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hU_eq, ht_eq, hAI]
    have hac : a + c ≠ 0 := by linarith only [ha_pos, hc_pos]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [ha_pos.ne', hac]
    rw [ha_eq, hb_eq, hc_eq]
    ring
  -- Step 3: L -ᵥ I = (b * z / (s * (b - c))) • vB + (-(c * y) / (s * (b - c))) • vC
  have hLI : L -ᵥ I = (b * z / (s * (b - c))) • vB + (-(c * y) / (s * (b - c))) • vC := by
    obtain ⟨uL, vL, hL_eq⟩ := exists_coords_of_det2_ne_zero hdetBC (L -ᵥ I)
    have hdL := det2_eq_zero_of_collinear hL.2
    have hLBC : uL + vL = 1 := by
      have h1 : L -ᵥ B = (uL - 1) • vB + vL • vC := by
        have : L -ᵥ B = (L -ᵥ I) - vB := by simp [vB, vsub_eq_sub]
        rw [this, hL_eq]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h2 : C -ᵥ B = (-1 : ℝ) • vB + (1 : ℝ) • vC := by
        ext i; simp only [vB, vC, vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1, h2, det2_linear_comb] at hdL
      have := (mul_eq_zero.mp hdL).resolve_right hdetBC
      linarith only [this]
    have hperp : inner ℝ (A -ᵥ I) (L -ᵥ I) = 0 := by
      have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A -ᵥ I) (L -ᵥ I)
      have hang : InnerProductGeometry.angle (A -ᵥ I) (L -ᵥ I) = π / 2 := hL.1
      rw [hang, Real.cos_pi_div_two, zero_mul] at hcos
      exact hcos.symm
    rw [hAI, hL_eq, inner_linear_comb, hgBB, hgCC, hgBC] at hperp
    have huL : uL = b * z / (s * (b - c)) := by
      have h3 : (-(b / a)) * uL * (a * c * y / s) +
          ((-(b / a)) * (1 - uL) + (-(c / a)) * uL) * (-(a * y * z) / s) +
          (-(c / a)) * (1 - uL) * (a * b * z / s) = 0 := by
        rw [show 1 - uL = vL by linarith only [hLBC]]; exact hperp
      field_simp [ha_pos.ne', hs_pos.ne'] at h3
      have h4 : x * (uL * (s * (b - c)) - b * z) = 0 := by
        rw [← hs_d, hb_eq, hc_eq] at h3 ⊢
        linear_combination h3
      have h5 := (mul_eq_zero.mp h4).resolve_left hx.ne'
      rw [eq_div_iff (mul_ne_zero hs_pos.ne' hbc')]
      linarith only [h5]
    have hvL : vL = -(c * y) / (s * (b - c)) := by
      rw [show vL = 1 - uL by linarith only [hLBC], huL]
      field_simp [hs_pos.ne', hbc']
      rw [← hs_d, hb_eq, hc_eq]; ring
    rw [hL_eq, huL, hvL]
  -- Step 4: Circumcenter O of {X, I, L, C} equals O₁
  obtain ⟨O, r, hO⟩ := hX.2.1
  have hOX : ‖X -ᵥ O‖ ^ 2 = r ^ 2 := by
    have := hO X (by simp); rw [← dist_eq_norm_vsub, this]
  have hOI : ‖I -ᵥ O‖ ^ 2 = r ^ 2 := by
    have := hO I (by simp); rw [← dist_eq_norm_vsub, this]
  have hOL : ‖L -ᵥ O‖ ^ 2 = r ^ 2 := by
    have := hO L (by simp); rw [← dist_eq_norm_vsub, this]
  have hOC : ‖C -ᵥ O‖ ^ 2 = r ^ 2 := by
    have := hO C (by simp); rw [← dist_eq_norm_vsub, this]
  have h_circ_eq : ∀ Q : ℝ², ‖Q -ᵥ O‖ ^ 2 = ‖I -ᵥ O‖ ^ 2 →
      2 * inner ℝ (O -ᵥ I) (Q -ᵥ I) = ‖Q -ᵥ I‖ ^ 2 := by
    intro Q hQ
    have h1 : Q -ᵥ O = (Q -ᵥ I) - (O -ᵥ I) := by simp [vsub_eq_sub]
    have h2 : I -ᵥ O = -(O -ᵥ I) := by simp [vsub_eq_sub]
    rw [h1, h2, norm_sub_sq_real, norm_neg, real_inner_comm] at hQ
    linarith only [hQ]
  have hO_C := h_circ_eq C (by linarith only [hOC, hOI])
  have hO_L := h_circ_eq L (by linarith only [hOL, hOI])
  generalize hD1_d : x * s * (b - c) = D1
  have hD1_ne : D1 ≠ 0 := by
    rw [← hD1_d]; exact mul_ne_zero (mul_ne_zero hx.ne' hs_pos.ne') hbc'
  have hO_eq : O -ᵥ I = (b * z * (s + x) / (2 * D1)) • vB + (c * (s * z - x * y) / (2 * D1)) • vC := by
    obtain ⟨uO, vO, hO_coords⟩ := exists_coords_of_det2_ne_zero hdetBC (O -ᵥ I)
    have hC_eq : 2 * inner ℝ (uO • vB + vO • vC) ((0 : ℝ) • vB + (1 : ℝ) • vC) = ‖vC‖ ^ 2 := by
      rw [← hO_coords, zero_smul, one_smul, zero_add]
      exact hO_C
    rw [inner_linear_comb, hgBB, hgCC, hgBC] at hC_eq
    have hL_eq' : 2 * inner ℝ (uO • vB + vO • vC)
        ((b * z / (s * (b - c))) • vB + (-(c * y) / (s * (b - c))) • vC) =
        ‖(b * z / (s * (b - c))) • vB + (-(c * y) / (s * (b - c))) • vC‖ ^ 2 := by
      rw [← hO_coords, ← hLI]
      exact hO_L
    rw [inner_linear_comb, norm_sq_linear_comb, hgBB, hgCC, hgBC] at hL_eq'
    have eqC : 2 * (-y * uO + b * vO) = b := by
      have hC' : 2 * (uO * (-(a * y * z) / s) + vO * (a * b * z / s)) = a * b * z / s := by
        linarith only [hC_eq]
      field_simp [hs_pos.ne', ha_pos.ne', hz.ne'] at hC'
      linarith only [hC']
    have eqL : 2 * s * (b - c) * (c * uO - b * vO) = a * b * c := by
      field_simp [hs_pos.ne', hbc'] at hL_eq'
      have h1 : s * (2 * s * (b - c) * (c * uO - b * vO) - a * b * c) = 0 := by
        rw [← hs_d, hb_eq, hc_eq] at hL_eq'
        rw [← hs_d, ha_eq, hb_eq, hc_eq]
        linear_combination hL_eq'
      have := (mul_eq_zero.mp h1).resolve_left hs_pos.ne'
      linarith only [this]
    have huO : uO = b * z * (s + x) / (2 * D1) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hD1_ne)]
      have hcomb : uO * (2 * D1) =
          2 * s * (b - c) * (c * uO - b * vO) + s * (b - c) * (2 * (-y * uO + b * vO)) := by
        rw [← hD1_d, ← hs_d, hb_eq, hc_eq]; ring
      rw [hcomb, eqL, eqC, ← hs_d, ha_eq, hb_eq, hc_eq]; ring
    have hvO : vO = c * (s * z - x * y) / (2 * D1) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hD1_ne)]
      have huO' : uO * (2 * D1) = b * z * (s + x) := by
        rw [huO]; field_simp [hD1_ne]
      have h1 : b * (vO * (2 * D1) - c * (s * z - x * y)) = 0 := by
        have hid : b * (vO * (2 * D1) - c * (s * z - x * y)) =
            D1 * (2 * (-y * uO + b * vO) - b) + y * (uO * (2 * D1) - b * z * (s + x)) +
            (D1 * b + y * (b * z * (s + x)) - b * c * (s * z - x * y)) := by ring
        rw [hid, eqC, huO', sub_self, sub_self, mul_zero, mul_zero, add_zero, zero_add]
        rw [← hD1_d, ← hs_d, hb_eq, hc_eq]; ring
      have := (mul_eq_zero.mp h1).resolve_left hb_pos.ne'
      linarith only [this]
    rw [hO_coords, huO, hvO]
  -- Step 5: U ≠ L and X -ᵥ L = t • (U -ᵥ L) with t ≠ 0
  have hUL_ne : U ≠ L := by
    intro hUL
    obtain ⟨t, ht, hUt⟩ := hU.1.wbtw
    have ht1 : t ≠ 1 := by
      intro h1; rw [h1, AffineMap.lineMap_apply_one] at hUt
      exact hU.1.ne_right hUt.symm
    have hd := det2_eq_zero_of_collinear hL.2
    rw [← hUL] at hd
    have hUB : U -ᵥ B = (t - 1) • (B -ᵥ A) := by
      rw [← hUt, AffineMap.lineMap_apply]
      ext i; simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    have hdet' : det2 (U -ᵥ B) (C -ᵥ B) = (t - 1) * det2 (B -ᵥ A) (C -ᵥ A) := by
      rw [hUB]
      simp only [det2, vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hdet'] at hd
    exact (mul_ne_zero (sub_ne_zero.mpr ht1) (det2_ne_zero_of_affineIndependent tri)) hd
  have hXL_smul : ∃ t : ℝ, t ≠ 0 ∧ X -ᵥ L = t • (U -ᵥ L) := by
    have hcol := hX.2.2
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hv⟩ := hcol
    obtain ⟨rX, hrX⟩ := hv X (by simp)
    obtain ⟨rL, hrL⟩ := hv L (by simp)
    obtain ⟨rU, hrU⟩ := hv U (by simp)
    have hrUL : rU - rL ≠ 0 := by
      intro h0
      apply hUL_ne
      rw [hrU, hrL, sub_eq_zero.mp h0]
    have hrXL : rX - rL ≠ 0 := by
      intro h0
      apply hX.1
      rw [hrX, hrL, sub_eq_zero.mp h0]
    refine ⟨(rX - rL) / (rU - rL), div_ne_zero hrXL hrUL, ?_⟩
    rw [hrX, hrL, hrU]
    simp only [vadd_vsub_vadd_cancel_right, ← sub_smul, smul_smul, div_mul_cancel₀ _ hrUL]
  obtain ⟨t, ht_ne, ht_eq⟩ := hXL_smul
  -- Step 6: Quadratic equation for t reduces to linear equation
  have hlin_t : t * ‖U -ᵥ L‖ ^ 2 + 2 * inner ℝ (U -ᵥ L) (L -ᵥ O) = 0 := by
    have h1 : X -ᵥ O = t • (U -ᵥ L) + (L -ᵥ O) := by
      have : X -ᵥ O = (X -ᵥ L) + (L -ᵥ O) := by simp [vsub_eq_sub]
      rw [this, ht_eq]
    have h2 : ‖t • (U -ᵥ L) + (L -ᵥ O)‖ ^ 2 = ‖L -ᵥ O‖ ^ 2 := by
      rw [← h1, hOX, hOL]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left] at h2
    simp only [RCLike.conj_to_real] at h2
    have h3 : t * (t * ‖U -ᵥ L‖ ^ 2 + 2 * inner ℝ (U -ᵥ L) (L -ᵥ O)) = 0 := by linarith only [h2]
    exact (mul_eq_zero.mp h3).resolve_left ht_ne
  -- Step 7: Compare with exact algebraic tX!
  generalize htX_d : (y * D - b * (b - c) ^ 2 * s) / (y * D) = tX
  have hlin_tX : tX * ‖U -ᵥ L‖ ^ 2 + 2 * inner ℝ (U -ᵥ L) (L -ᵥ O) = 0 := by
    have hac : a + c ≠ 0 := by linarith only [ha_pos, hc_pos]
    generalize hdUL_d : a * (a + c) * s * (b - c) = dUL
    have hdUL_ne : dUL ≠ 0 := by
      rw [← hdUL_d]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha_pos.ne' hac) hs_pos.ne') hbc'
    generalize hULu_d : b * (b - c) ^ 2 * s - a * b * z * (a + c) = ULu
    generalize hULv_d : -2 * c * y * s * (b - c) + a * c * y * (a + c) = ULv
    have hUL_eq : U -ᵥ L = (1 / dUL) • (ULu • vB + ULv • vC) := by
      have : U -ᵥ L = (U -ᵥ I) - (L -ᵥ I) := by simp [vsub_eq_sub]
      rw [this, hUI, hLI]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← hdUL_d, ← hULu_d, ← hULv_d]
      field_simp [ha_pos.ne', hac, hs_pos.ne', hbc']
      ring
    generalize hLOu_d : 2 * x * b * z - b * z * (s + x) = LOu
    generalize hLOv_d : -2 * x * c * y - c * (s * z - x * y) = LOv
    have hLO_eq : L -ᵥ O = (1 / (2 * D1)) • (LOu • vB + LOv • vC) := by
      have : L -ᵥ O = (L -ᵥ I) - (O -ᵥ I) := by simp [vsub_eq_sub]
      rw [this, hLI, hO_eq]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← hD1_d, ← hLOu_d, ← hLOv_d]
      field_simp [hx.ne', hs_pos.ne', hbc']
      ring
    have hnormUL : ‖U -ᵥ L‖ ^ 2 = (ULu ^ 2 * (a * c * y) + 2 * ULu * ULv * (-(a * y * z)) +
        ULv ^ 2 * (a * b * z)) / (s * dUL ^ 2) := by
      rw [hUL_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_linear_comb,
        hgBB, hgCC, hgBC]
      field_simp [hs_pos.ne', hdUL_ne]
    have hinnerULLO : inner ℝ (U -ᵥ L) (L -ᵥ O) =
        (ULu * LOu * (a * c * y) + (ULu * LOv + ULv * LOu) * (-(a * y * z)) +
          ULv * LOv * (a * b * z)) / (2 * s * dUL * D1) := by
      rw [hUL_eq, hLO_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        inner_linear_comb, hgBB, hgCC, hgBC]
      field_simp [hs_pos.ne', hdUL_ne, hD1_ne]
    rw [hnormUL, hinnerULLO]
    have hkey : (y * D - b * (b - c) ^ 2 * s) * x *
          (ULu ^ 2 * (a * c * y) + 2 * ULu * ULv * (-(a * y * z)) + ULv ^ 2 * (a * b * z)) +
        y * D * (a * (a + c)) *
          (ULu * LOu * (a * c * y) + (ULu * LOv + ULv * LOu) * (-(a * y * z)) +
            ULv * LOv * (a * b * z)) = 0 := by
      rw [← hULu_d, ← hULv_d, ← hLOu_d, ← hLOv_d, ← hD_d, ← hs_d, ha_eq, hb_eq, hc_eq]
      ring
    rw [← htX_d]
    have hdUL_rel : dUL * x = a * (a + c) * D1 := by rw [← hdUL_d, ← hD1_d]; ring
    field_simp [hs_pos.ne', hdUL_ne, hy.ne', hD_pos.ne', hD1_ne]
    have hgoal_mul : x * ((y * D - b * (b - c) ^ 2 * s) *
          (ULu ^ 2 * (a * c * y) + 2 * ULu * ULv * -(a * y * z) + ULv ^ 2 * (a * b * z)) * D1 +
        y * D * (ULu * LOu * (a * c * y) + (ULu * LOv + ULv * LOu) * -(a * y * z) +
          ULv * LOv * (a * b * z)) * dUL) = 0 := by
      calc
        x * ((y * D - b * (b - c) ^ 2 * s) *
              (ULu ^ 2 * (a * c * y) + 2 * ULu * ULv * -(a * y * z) + ULv ^ 2 * (a * b * z)) * D1 +
            y * D * (ULu * LOu * (a * c * y) + (ULu * LOv + ULv * LOu) * -(a * y * z) +
              ULv * LOv * (a * b * z)) * dUL)
          = D1 * ((y * D - b * (b - c) ^ 2 * s) * x *
              (ULu ^ 2 * (a * c * y) + 2 * ULu * ULv * -(a * y * z) + ULv ^ 2 * (a * b * z)) +
            y * D * (a * (a + c)) *
              (ULu * LOu * (a * c * y) + (ULu * LOv + ULv * LOu) * -(a * y * z) +
                ULv * LOv * (a * b * z))) := by
              linear_combination (y * D * (ULu * LOu * (a * c * y) +
                (ULu * LOv + ULv * LOu) * -(a * y * z) + ULv * LOv * (a * b * z))) * hdUL_rel
        _ = 0 := by rw [hkey, mul_zero]
    have := (mul_eq_zero.mp hgoal_mul).resolve_left hx.ne'
    linarith only [this]
  have ht_val : t = tX := by
    have hUL_pos : 0 < ‖U -ᵥ L‖ ^ 2 := by
      have : U -ᵥ L ≠ 0 := vsub_ne_zero.mpr hUL_ne
      positivity
    have hsub : (t - tX) * ‖U -ᵥ L‖ ^ 2 = 0 := by linarith only [hlin_t, hlin_tX]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hUL_pos.ne')
  -- Step 8: Expand X -ᵥ I = (L -ᵥ I) + tX • (U -ᵥ L)
  have hXI : X -ᵥ I = (L -ᵥ I) + tX • ((U -ᵥ I) - (L -ᵥ I)) := by
    have h1 : X -ᵥ I = (X -ᵥ L) + (L -ᵥ I) := by simp [vsub_eq_sub]
    have h2 : U -ᵥ L = (U -ᵥ I) - (L -ᵥ I) := by simp [vsub_eq_sub]
    rw [h1, ht_eq, ht_val, h2, add_comm]
  rw [hXI, hLI, hUI]
  have hac : a + c ≠ 0 := by linarith only [ha_pos, hc_pos]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← htX_d]
  field_simp [ha_pos.ne', hs_pos.ne', hbc', hac, hy.ne', hD_pos.ne']
  rw [← hD_d, ← hs_d, ha_eq, hb_eq, hc_eq]
  ring

private lemma parallel_of_vsub_scalar
    {A B C D : ℝ²} {t : ℝ} (ht : t ≠ 0) (h : C -ᵥ A = t • (D -ᵥ B)) :
    (affineSpan ℝ ({A, C} : Set ℝ²)).Parallel (affineSpan ℝ ({B, D} : Set ℝ²)) := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨?_, ?_⟩
  · simp only [direction_affineSpan, vectorSpan_pair]
    have h1 : A -ᵥ C = t • (B -ᵥ D) := by
      ext i
      have hi := congr_arg (fun w : ℝ² => w i) h
      simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith only [hi]
    rw [h1, Submodule.span_singleton_smul_eq ht.isUnit]
  · constructor <;> intro hbot
    · exfalso
      have : A ∈ (affineSpan ℝ ({A, C} : Set ℝ²)) := left_mem_affineSpan_pair ℝ A C
      rw [hbot] at this
      exact this
    · exfalso
      have : B ∈ (affineSpan ℝ ({B, D} : Set ℝ²)) := left_mem_affineSpan_pair ℝ B D
      rw [hbot] at this
      exact this

theorem PBAdvanced016
    -- a triangle ABC
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    -- ABC is non-isosceles
    (n_isosceles : [dist A B, dist A C, dist B C].Nodup )
    (I : ℝ²) (hI : I = incenter ⟨![A, B, C], tri⟩) -- I is the incenter
    (E : ℝ²) (hE : Collinear ℝ {E, B, I} ∧ Collinear ℝ {E, A, C}) -- BI intersect AC at E
    (F : ℝ²) (hF : Collinear ℝ {F, C, I} ∧ Collinear ℝ {F, A, B}) -- CI intersect AB at E
    -- Two Points $U$ and $V$ are on segments $AB$ and $AC$ respectively, such that $AU = AE$ and $AV = AF$.
    (U : ℝ²) (hU : Sbtw ℝ A U B ∧ dist A U = dist A E)
    (V : ℝ²) (hV : Sbtw ℝ A V C ∧ dist A V = dist A F)
    -- the line passing through $I$ and perpendicular to $AI$ intersect line $BC$ at $L$.
    (L : ℝ²) (hL : ∠ A I L = π / 2 ∧ Collinear ℝ {L, B, C})
    -- The circumcircle of ILC intersects line LU at X (other than L),
    (X : ℝ²) (hX : X ≠ L ∧ Cospherical {X, I, L, C} ∧ Collinear ℝ {X, L, U})
    -- the circumcircle of ILB intersects line LV at Y (other than L).
    (Y : ℝ²) (hY : Y ≠ L ∧ Cospherical {Y, I, L, B} ∧ Collinear ℝ {Y, L, V})
    -- P is the intersection of lines YB and XC
    (P : ℝ²) (hP : Collinear ℝ {P, Y, B} ∧ Collinear ℝ {P, X, C}) :
    -- Prove that line $IP$ is parallel to line $XY$.
    (affineSpan ℝ {I, P}).Parallel (affineSpan ℝ {X, Y}) := by
  generalize ha_d : dist B C = a
  generalize hb_d : dist C A = b
  generalize hc_d : dist A B = c
  generalize hx_d : (b + c - a) / 2 = x
  generalize hy_d : (a + c - b) / 2 = y
  generalize hz_d : (a + b - c) / 2 = z
  generalize hs_d : x + y + z = s
  generalize hD_d : a ^ 3 + a ^ 2 * (b + c) - a * (b ^ 2 + c ^ 2) + 3 * a * b * c -
    (b ^ 3 + c ^ 3) + b * c * (b + c) = D
  have ⟨hx, hy, hz, hdetBC, _, _, _⟩ :=
    incenter_gram tri hI ha_d hb_d hc_d hx_d hy_d hz_d hs_d
  have ha_eq : a = y + z := by linarith only [hx_d, hy_d, hz_d]
  have hb_eq : b = z + x := by linarith only [hx_d, hy_d, hz_d]
  have hc_eq : c = x + y := by linarith only [hx_d, hy_d, hz_d]
  have ha_pos : 0 < a := by linarith only [ha_eq, hy, hz]
  have hs_pos : 0 < s := by linarith only [hs_d, hx, hy, hz]
  have hD_eq : D = x ^ 2 * y + x ^ 2 * z + x * y ^ 2 + 10 * x * y * z +
      x * z ^ 2 + 9 * y ^ 2 * z + 9 * y * z ^ 2 := by
    rw [← hD_d, ha_eq, hb_eq, hc_eq]; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hbc : b ≠ c := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n_isosceles
    intro heq
    exact n_isosceles.1.1 (by rw [dist_comm A C, hb_d, hc_d]; exact heq.symm)
  -- Apply second_inter_coords to X
  have hXI := second_inter_coords tri hI hE hU hL hX ha_d hb_d hc_d hbc hx_d hy_d hz_d hs_d hD_d
  -- Apply second_inter_coords to Y by swapping B and C
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
  have hpts_swap : ![A, C, B] = ![A, B, C] ∘ e := by
    ext i; fin_cases i <;> rfl
  have tri' : AffineIndependent ℝ ![A, C, B] := by
    rw [hpts_swap]
    exact tri.comp_embedding e.toEmbedding
  have hI' : I = incenter ⟨![A, C, B], tri'⟩ := by
    have hre : (⟨![A, B, C], tri⟩ : Affine.Triangle ℝ ℝ²).reindex e.symm = ⟨![A, C, B], tri'⟩ := by
      ext i; fin_cases i <;> rfl
    rw [← hre, incenter_reindex, hI]
  have hL' : ∠ A I L = π / 2 ∧ Collinear ℝ ({L, C, B} : Set ℝ²) := by
    refine ⟨hL.1, ?_⟩
    have : ({L, C, B} : Set ℝ²) = {L, B, C} := by ext p; simp [or_comm, or_left_comm]
    rw [this]; exact hL.2
  have hYI_raw := second_inter_coords tri' hI' hF hV hL' hY
    (a := a) (b := c) (c := b) (x := x) (y := z) (z := y) (s := s) (D := D)
    (by rw [dist_comm C B]; exact ha_d)
    (by rw [dist_comm B A]; exact hc_d)
    (by rw [dist_comm A C]; exact hb_d)
    hbc.symm
    (by linarith only [hx_d])
    (by linarith only [hz_d])
    (by linarith only [hy_d])
    (by linarith only [hs_d])
    (by rw [← hD_d]; ring)
  have hYI : Y -ᵥ I =
      (b * ((b - c) ^ 2 * (a + b + c) - a ^ 2 * (a + b)) / (a * D)) • (B -ᵥ I) +
      (c * (c - b) * (a + c - b) * (a + b + c) / (a * D)) • (C -ᵥ I) := by
    rw [add_comm] at hYI_raw
    convert hYI_raw using 2
    · congr 1; ring
    · congr 1; ring
  -- Now determine P -ᵥ I uniquely!
  set vB := B -ᵥ I
  set vC := C -ᵥ I
  set uX := b * (b - c) * (a + b - c) * (a + b + c) / (a * D)
  set vX := c * ((b - c) ^ 2 * (a + b + c) - a ^ 2 * (a + c)) / (a * D)
  set uY := b * ((b - c) ^ 2 * (a + b + c) - a ^ 2 * (a + b)) / (a * D)
  set vY := c * (c - b) * (a + c - b) * (a + b + c) / (a * D)
  set uP0 := (c - b) / a * (uY - uX)
  set vP0 := (c - b) / a * (vY - vX)
  obtain ⟨uP, vP, hP_coords⟩ := exists_coords_of_det2_ne_zero hdetBC (P -ᵥ I)
  have hPYB : (uP - 1) * vY - vP * (uY - 1) = 0 := by
    have hd := det2_eq_zero_of_collinear hP.1
    have hPB : P -ᵥ B = (uP - 1) • vB + vP • vC := by
      have : P -ᵥ B = (P -ᵥ I) - vB := by simp [vB, vsub_eq_sub]
      rw [this, hP_coords]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hYB : Y -ᵥ B = (uY - 1) • vB + vY • vC := by
      have : Y -ᵥ B = (Y -ᵥ I) - vB := by simp [vB, vsub_eq_sub]
      rw [this, hYI]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hd' : det2 (P -ᵥ B) (Y -ᵥ B) = 0 := by
      have h1 : P -ᵥ Y = (P -ᵥ B) - (Y -ᵥ B) := by simp [vsub_eq_sub]
      have h2 : B -ᵥ Y = -(Y -ᵥ B) := by simp [vsub_eq_sub]
      rw [h1, h2] at hd
      simp only [det2, PiLp.sub_apply, PiLp.neg_apply] at hd ⊢
      linarith only [hd]
    rw [hPB, hYB, det2_linear_comb] at hd'
    exact (mul_eq_zero.mp hd').resolve_right hdetBC
  have hPXC : uP * (vX - 1) - (vP - 1) * uX = 0 := by
    have hd := det2_eq_zero_of_collinear hP.2
    have hPC : P -ᵥ C = uP • vB + (vP - 1) • vC := by
      have : P -ᵥ C = (P -ᵥ I) - vC := by simp [vC, vsub_eq_sub]
      rw [this, hP_coords]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hXC : X -ᵥ C = uX • vB + (vX - 1) • vC := by
      have : X -ᵥ C = (X -ᵥ I) - vC := by simp [vC, vsub_eq_sub]
      rw [this, hXI]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hd' : det2 (P -ᵥ C) (X -ᵥ C) = 0 := by
      have h1 : P -ᵥ X = (P -ᵥ C) - (X -ᵥ C) := by simp [vsub_eq_sub]
      have h2 : C -ᵥ X = -(X -ᵥ C) := by simp [vsub_eq_sub]
      rw [h1, h2] at hd
      simp only [det2, PiLp.sub_apply, PiLp.neg_apply] at hd ⊢
      linarith only [hd]
    rw [hPC, hXC, det2_linear_comb] at hd'
    exact (mul_eq_zero.mp hd').resolve_right hdetBC
  have hP0_YB : (uP0 - 1) * vY - vP0 * (uY - 1) = 0 := by
    simp only [uP0, vP0, uX, vX, uY, vY]
    field_simp [ha_pos.ne', hD_pos.ne']
    rw [← hD_d]
    ring
  have hP0_XC : uP0 * (vX - 1) - (vP0 - 1) * uX = 0 := by
    simp only [uP0, vP0, uX, vX, uY, vY]
    field_simp [ha_pos.ne', hD_pos.ne']
    rw [← hD_d]
    ring
  have hdet_sys : (uY - 1) * (vX - 1) - vY * uX = 16 * a * D * s ^ 2 * y * z / (a * D) ^ 2 := by
    simp only [uX, vX, uY, vY]
    field_simp [ha_pos.ne', hD_pos.ne']
    rw [← hD_d, ← hs_d, ha_eq, hb_eq, hc_eq]
    ring
  have hdet_sys_ne : (uY - 1) * (vX - 1) - vY * uX ≠ 0 := by
    rw [hdet_sys]
    positivity
  have hdu : (uP - uP0) * ((uY - 1) * (vX - 1) - vY * uX) = 0 := by
    linear_combination -uX * hPYB + (uY - 1) * hPXC + uX * hP0_YB - (uY - 1) * hP0_XC
  have hdv : (vP - vP0) * ((uY - 1) * (vX - 1) - vY * uX) = 0 := by
    linear_combination -(vX - 1) * hPYB + vY * hPXC + (vX - 1) * hP0_YB - vY * hP0_XC
  have huP_eq : uP = uP0 := sub_eq_zero.mp ((mul_eq_zero.mp hdu).resolve_right hdet_sys_ne)
  have hvP_eq : vP = vP0 := sub_eq_zero.mp ((mul_eq_zero.mp hdv).resolve_right hdet_sys_ne)
  have hPI_eq : P -ᵥ I = ((c - b) / a) • (Y -ᵥ X) := by
    have hYX : Y -ᵥ X = (uY - uX) • vB + (vY - vX) • vC := by
      have : Y -ᵥ X = (Y -ᵥ I) - (X -ᵥ I) := by simp [vsub_eq_sub]
      rw [this, hYI, hXI]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hP_coords, huP_eq, hvP_eq, hYX]
    ext i
    simp only [uP0, vP0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact parallel_of_vsub_scalar (div_ne_zero (sub_ne_zero.mpr hbc.symm) ha_pos.ne') hPI_eq
