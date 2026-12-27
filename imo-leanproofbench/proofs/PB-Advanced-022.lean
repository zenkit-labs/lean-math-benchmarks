import Mathlib

open Real EuclideanGeometry Affine.Simplex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation degrees "ᵒ" => (degrees * π / 180)

def IsParaTangentFoot (A B C B' : ℝ²) (ω : Sphere ℝ²) : Prop :=
  B' ≠ C ∧ Collinear ℝ {B', B, C} ∧
  ∃ t : AffineSubspace ℝ ℝ², t.Parallel (affineSpan ℝ {A, C}) ∧ ω.IsTangent t ∧ B' ∈ t

private def det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma euclid_dist_sq (P Q : ℝ²) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma euclid_norm_sq (u : ℝ²) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := euclid_dist_sq u 0
  simpa [dist_zero_right] using h

private lemma euclid_inner_eq (u v : ℝ²) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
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

private lemma det2_eq_zero_of_ortho_ne_zero {u v w : ℝ²} (hw : w ≠ 0)
    (hu : inner ℝ u w = 0) (hv : inner ℝ v w = 0) : det2 u v = 0 := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := by positivity
  rw [euclid_inner_eq] at hu hv
  rw [euclid_norm_sq] at hw2
  have h1 : det2 u v * w 0 = 0 := by
    simp only [det2]
    linear_combination v 1 * hu - u 1 * hv
  have h2 : det2 u v * w 1 = 0 := by
    simp only [det2]
    linear_combination -v 0 * hu + u 0 * hv
  have hsq : det2 u v ^ 2 * (w 0 ^ 2 + w 1 ^ 2) = 0 := by
    linear_combination (det2 u v * w 0) * h1 + (det2 u v * w 1) * h2
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hw2)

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

private lemma inner_vsub_eq_of_mem_affineSpan_pair {P Q p n : ℝ²}
    (hp : p ∈ affineSpan ℝ ({P, Q} : Set ℝ²)) (hn : inner ℝ (Q -ᵥ P) n = 0) :
    inner ℝ (p -ᵥ P) n = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
  obtain ⟨r, hr⟩ := hp
  rw [← hr, AffineMap.lineMap_apply, vadd_vsub, inner_smul_left, RCLike.conj_to_real, hn, mul_zero]

private lemma inner_mul_nonpos_of_sOppSide {P Q x y n : ℝ²}
    (h : (affineSpan ℝ ({P, Q} : Set ℝ²)).SOppSide x y)
    (hn : inner ℝ (Q -ᵥ P) n = 0) :
    inner ℝ (x -ᵥ P) n * inner ℝ (y -ᵥ P) n ≤ 0 := by
  rcases h.1 with ⟨p₁, hp₁, p₂, hp₂, hray⟩
  have hx : inner ℝ (x -ᵥ p₁) n = inner ℝ (x -ᵥ P) n := by
    have : x -ᵥ p₁ = (x -ᵥ P) - (p₁ -ᵥ P) := by simp [vsub_eq_sub]
    rw [this, inner_sub_left, inner_vsub_eq_of_mem_affineSpan_pair hp₁ hn, sub_zero]
  have hy : inner ℝ (p₂ -ᵥ y) n = -inner ℝ (y -ᵥ P) n := by
    have : p₂ -ᵥ y = (p₂ -ᵥ P) - (y -ᵥ P) := by simp [vsub_eq_sub]
    rw [this, inner_sub_left, inner_vsub_eq_of_mem_affineSpan_pair hp₂ hn, zero_sub]
  rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
  · rw [h0, inner_zero_left] at hx; rw [← hx, zero_mul]
  · rw [h0, inner_zero_left] at hy
    have : inner ℝ (y -ᵥ P) n = 0 := by linarith only [hy]
    rw [this, mul_zero]
  · have hinner := congr_arg (fun w : ℝ² => inner ℝ w n) hr
    simp only [inner_smul_left, RCLike.conj_to_real, hx, hy] at hinner
    have hmul : r₁ * (inner ℝ (x -ᵥ P) n * inner ℝ (y -ᵥ P) n) =
        -(r₂ * inner ℝ (y -ᵥ P) n ^ 2) := by
      linear_combination inner ℝ (y -ᵥ P) n * hinner
    have hnn : 0 ≤ r₂ * inner ℝ (y -ᵥ P) n ^ 2 := by positivity
    nlinarith only [hmul, hr₁, hnn]

private lemma para_tangent_foot_coords
    {A B C I B' : ℝ²} {ω : Sphere ℝ²}
    (tri : AffineIndependent ℝ ![A, B, C])
    (hI : I = incenter ⟨![A, B, C], tri⟩)
    (hω : ω = insphere ⟨![A, B, C], tri⟩)
    (hB' : IsParaTangentFoot A B C B' ω)
    {a b c x y z s : ℝ}
    (ha_d : dist B C = a) (hb_d : dist C A = b) (hc_d : dist A B = c)
    (hx_d : (b + c - a) / 2 = x) (hy_d : (a + c - b) / 2 = y)
    (hz_d : (a + b - c) / 2 = z) (hs_d : x + y + z = s) :
    B' -ᵥ I = (b / s) • (B -ᵥ I) + (y / s) • (C -ᵥ I) := by
  let triS : Affine.Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
  have ⟨hx, hy, hz, hdetBC, _, _, _⟩ :=
    incenter_gram tri hI ha_d hb_d hc_d hx_d hy_d hz_d hs_d
  have ha_eq : a = y + z := by linarith only [hx_d, hy_d, hz_d]
  have hb_eq : b = z + x := by linarith only [hx_d, hy_d, hz_d]
  have hc_eq : c = x + y := by linarith only [hx_d, hy_d, hz_d]
  have ha_pos : 0 < a := by linarith only [ha_eq, hy, hz]
  have hs_pos : 0 < s := by linarith only [hs_d, hx, hy, hz]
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
  haveI : Fact (Module.finrank ℝ ℝ² = 2) := ⟨finrank_euclideanSpace_fin⟩
  set p := triS.touchpoint ∅ 1
  have hp_mem : p ∈ ω := by rw [hω]; exact triS.touchpoint_mem_insphere 1
  have hAC_orth : affineSpan ℝ ({A, C} : Set ℝ²) = ω.orthRadius p := by
    rw [hω]
    have h := triS.affineSpan_pair_eq_orthRadius_insphere (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide)
    simpa [triS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] using h
  rcases hB' with ⟨hB'_ne_C, hB'_col, t, ht_para, ht_tan, hB'_mem⟩
  rw [hAC_orth] at ht_para
  have ht_cases := ht_tan.eq_orthRadius_or_eq_orthRadius_pointReflection_of_parallel_orthRadius
    ht_para hp_mem
  have hdet_para : det2 ((B' -ᵥ I) + (C -ᵥ I)) (A -ᵥ C) = 0 := by
    rcases ht_cases with rfl | rfl
    · exfalso
      rw [← hAC_orth] at hB'_mem
      have hdet1 : det2 (B' -ᵥ C) (A -ᵥ C) = 0 := by
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hB'_mem
        obtain ⟨r, hr⟩ := hB'_mem
        have : B' -ᵥ C = (1 - r) • (A -ᵥ C) := by
          rw [← hr, AffineMap.lineMap_apply]
          ext i; simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]; simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
      have hdet2 : det2 (B' -ᵥ C) (B -ᵥ C) = 0 := by
        have hd := det2_eq_zero_of_collinear hB'_col
        have h1 : B' -ᵥ B = (B' -ᵥ C) - (B -ᵥ C) := by simp [vsub_eq_sub]
        have h2 : C -ᵥ B = -(B -ᵥ C) := by simp [vsub_eq_sub]
        rw [h1, h2] at hd
        simp only [det2, PiLp.sub_apply, PiLp.neg_apply] at hd ⊢
        linarith only [hd]
      have hB'C_ne : B' -ᵥ C ≠ 0 := vsub_ne_zero.mpr hB'_ne_C
      have hdetABC : det2 (A -ᵥ C) (B -ᵥ C) = 0 := by
        have hnorm : (B' -ᵥ C) 0 ^ 2 + (B' -ᵥ C) 1 ^ 2 ≠ 0 := by
          rw [← euclid_norm_sq]; positivity
        have h1 : det2 (A -ᵥ C) (B -ᵥ C) * (B' -ᵥ C) 0 = 0 := by
          simp only [det2] at hdet1 hdet2 ⊢
          linear_combination -(B -ᵥ C) 0 * hdet1 + (A -ᵥ C) 0 * hdet2
        have h2 : det2 (A -ᵥ C) (B -ᵥ C) * (B' -ᵥ C) 1 = 0 := by
          simp only [det2] at hdet1 hdet2 ⊢
          linear_combination -(B -ᵥ C) 1 * hdet1 + (A -ᵥ C) 1 * hdet2
        have hsq : det2 (A -ᵥ C) (B -ᵥ C) ^ 2 * ((B' -ᵥ C) 0 ^ 2 + (B' -ᵥ C) 1 ^ 2) = 0 := by
          linear_combination (det2 (A -ᵥ C) (B -ᵥ C) * (B' -ᵥ C) 0) * h1 +
            (det2 (A -ᵥ C) (B -ᵥ C) * (B' -ᵥ C) 1) * h2
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hnorm)
      have hdet_eq : det2 (A -ᵥ C) (B -ᵥ C) = det2 (B -ᵥ A) (C -ᵥ A) := by
        simp only [det2, vsub_eq_sub, PiLp.sub_apply]; ring
      rw [hdet_eq] at hdetABC
      exact det2_ne_zero_of_affineIndependent tri hdetABC
    · have hcenter : ω.center = I := by rw [hω, hI, insphere_center]
      set q := Equiv.pointReflection ω.center p
      have hq_vsub : q -ᵥ I = -(p -ᵥ I) := by
        simp only [q, hcenter, Equiv.pointReflection_apply, vsub_eq_sub]
        ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]; ring
      have hB'_in : inner ℝ (B' -ᵥ q) (q -ᵥ ω.center) = 0 :=
        Sphere.mem_orthRadius_iff_inner_left.mp hB'_mem
      have hC_in : inner ℝ (C -ᵥ p) (p -ᵥ ω.center) = 0 := by
        apply Sphere.mem_orthRadius_iff_inner_left.mp
        rw [← hAC_orth]
        exact right_mem_affineSpan_pair ℝ A C
      have hA_in : inner ℝ (A -ᵥ p) (p -ᵥ ω.center) = 0 := by
        apply Sphere.mem_orthRadius_iff_inner_left.mp
        rw [← hAC_orth]
        exact left_mem_affineSpan_pair ℝ A C
      rw [hcenter] at hB'_in hC_in hA_in
      rw [hq_vsub] at hB'_in
      have h1 : inner ℝ ((B' -ᵥ I) + (p -ᵥ I)) (p -ᵥ I) = 0 := by
        have hsub : B' -ᵥ q = (B' -ᵥ I) + (p -ᵥ I) := by
          have : B' -ᵥ q = (B' -ᵥ I) - (q -ᵥ I) := by simp [vsub_eq_sub]
          rw [this, hq_vsub, sub_neg_eq_add]
        rw [hsub, inner_neg_right, neg_eq_zero] at hB'_in
        exact hB'_in
      have h2 : inner ℝ ((C -ᵥ I) - (p -ᵥ I)) (p -ᵥ I) = 0 := by
        have : C -ᵥ p = (C -ᵥ I) - (p -ᵥ I) := by simp [vsub_eq_sub]
        rwa [← this]
      have hsum_orth : inner ℝ ((B' -ᵥ I) + (C -ᵥ I)) (p -ᵥ I) = 0 := by
        have : (B' -ᵥ I) + (C -ᵥ I) = ((B' -ᵥ I) + (p -ᵥ I)) + ((C -ᵥ I) - (p -ᵥ I)) := by
          ext i; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
        rw [this, inner_add_left, h1, h2, add_zero]
      have hAC_orth_in : inner ℝ (A -ᵥ C) (p -ᵥ I) = 0 := by
        have : A -ᵥ C = (A -ᵥ p) - (C -ᵥ p) := by simp [vsub_eq_sub]
        rw [this, inner_sub_left, hA_in, hC_in, sub_self]
      have hpI_ne : p -ᵥ I ≠ 0 := by
        intro h0
        have hdist : dist p I = 0 := by rw [dist_eq_norm_vsub, h0, norm_zero]
        have hr : dist p I = triS.inradius := by
          rw [dist_comm, hI]; exact triS.dist_incenter 1
        linarith only [hdist, hr, triS.inradius_pos]
      exact det2_eq_zero_of_ortho_ne_zero hpI_ne hsum_orth hAC_orth_in
  obtain ⟨u, v, hB'_coords⟩ := exists_coords_of_det2_ne_zero hdetBC (B' -ᵥ I)
  have huv : u + v = 1 := by
    have hd := det2_eq_zero_of_collinear hB'_col
    have h1 : B' -ᵥ B = (u - 1) • vB + v • vC := by
      have : B' -ᵥ B = (B' -ᵥ I) - vB := by simp [vB, vsub_eq_sub]
      rw [this, hB'_coords]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : C -ᵥ B = (-1 : ℝ) • vB + (1 : ℝ) • vC := by
      ext i; simp only [vB, vC, vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1, h2, det2_linear_comb] at hd
    have := (mul_eq_zero.mp hd).resolve_right hdetBC
    linarith only [this]
  have hsum_vec : (B' -ᵥ I) + (C -ᵥ I) = u • vB + (v + 1) • vC := by
    rw [hB'_coords]
    ext i; simp only [vC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hAC_vec : A -ᵥ C = (-(b / a)) • vB + (-(c / a) - 1) • vC := by
    have : A -ᵥ C = (A -ᵥ I) - vC := by simp [vC, vsub_eq_sub]
    rw [this, hAI]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsum_vec, hAC_vec, det2_linear_comb] at hdet_para
  have hu_eq : u * (-(c / a) - 1) - (v + 1) * (-(b / a)) = 0 :=
    (mul_eq_zero.mp hdet_para).resolve_right hdetBC
  have hu : u = b / s := by
    have h1 : u * (-(c / a) - 1) - (2 - u) * (-(b / a)) = 0 := by
      rw [show 2 - u = v + 1 by linarith only [huv]]; exact hu_eq
    field_simp [ha_pos.ne'] at h1
    rw [eq_div_iff hs_pos.ne']
    have h2 : 2 * (u * s - b) = 0 := by
      rw [← hs_d, hb_eq]
      rw [ha_eq, hb_eq, hc_eq] at h1
      linarith only [h1]
    linarith only [h2]
  have hv : v = y / s := by
    rw [show v = 1 - u by linarith only [huv], hu]
    field_simp [hs_pos.ne']
    rw [← hs_d, hb_eq]; ring
  rw [hB'_coords, hu, hv]

private lemma arc_midpoint_coords
    {A B C I K : ℝ²} {Ω : Sphere ℝ²}
    (tri : AffineIndependent ℝ ![A, B, C])
    (hI : I = incenter ⟨![A, B, C], tri⟩)
    (hΩ : Ω = circumsphere ⟨![A, B, C], tri⟩)
    (hK : K ∈ Ω ∧ dist K B = dist K C ∧ (affineSpan ℝ {B, C}).SOppSide A K)
    {a b c x y z s : ℝ}
    (ha_d : dist B C = a) (hb_d : dist C A = b) (hc_d : dist A B = c)
    (hx_d : (b + c - a) / 2 = x) (hy_d : (a + c - b) / 2 = y)
    (hz_d : (a + b - c) / 2 = z) (hs_d : x + y + z = s) :
    K -ᵥ I = (b / (2 * x)) • (B -ᵥ I) + (c / (2 * x)) • (C -ᵥ I) := by
  let triS : Affine.Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
  have ⟨hx, hy, hz, hdetBC, hgBB, hgCC, hgBC⟩ :=
    incenter_gram tri hI ha_d hb_d hc_d hx_d hy_d hz_d hs_d
  have ha_eq : a = y + z := by linarith only [hx_d, hy_d, hz_d]
  have hb_eq : b = z + x := by linarith only [hx_d, hy_d, hz_d]
  have hc_eq : c = x + y := by linarith only [hx_d, hy_d, hz_d]
  have ha_pos : 0 < a := by linarith only [ha_eq, hy, hz]
  have hs_pos : 0 < s := by linarith only [hs_d, hx, hy, hz]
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
  set nBC := z • vB + y • vC
  set MBC := midpoint ℝ B C
  have hMBC_I : MBC -ᵥ I = (1 / 2 : ℝ) • vB + (1 / 2 : ℝ) • vC := by
    ext i; simp only [MBC, vB, vC, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
  have hnBC_orth : inner ℝ (C -ᵥ B) nBC = 0 := by
    have hCB : C -ᵥ B = (-1 : ℝ) • vB + (1 : ℝ) • vC := by
      ext i; simp only [vB, vC, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    rw [hCB, inner_linear_comb, hgBB, hgCC, hgBC]
    field_simp [hs_pos.ne']
    rw [ha_eq, hb_eq, hc_eq]; ring
  have hnBC_norm : ‖nBC‖ ^ 2 = a ^ 2 * x * y * z / s := by
    rw [norm_sq_linear_comb, hgBB, hgCC, hgBC]
    field_simp [hs_pos.ne']
    rw [ha_eq, hb_eq, hc_eq]; ring
  have hperp_bisector : ∀ Q : ℝ², dist Q B = dist Q C → ∃ t : ℝ, Q -ᵥ MBC = t • nBC := by
    intro Q hQ
    obtain ⟨uQ, vQ, hQ_eq⟩ := exists_coords_of_det2_ne_zero hdetBC (Q -ᵥ MBC)
    have horth : inner ℝ (Q -ᵥ MBC) (C -ᵥ B) = 0 := by
      have hsq : ‖Q -ᵥ B‖ ^ 2 = ‖Q -ᵥ C‖ ^ 2 := by
        rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hQ]
      have hB_eq : Q -ᵥ B = (Q -ᵥ MBC) + (1 / 2 : ℝ) • (C -ᵥ B) := by
        ext i; simp only [MBC, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
      have hC_eq : Q -ᵥ C = (Q -ᵥ MBC) - (1 / 2 : ℝ) • (C -ᵥ B) := by
        ext i; simp only [MBC, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
      rw [hB_eq, hC_eq, norm_add_sq_real, norm_sub_sq_real, inner_smul_right] at hsq
      linarith only [hsq]
    have hCB : C -ᵥ B = (-1 : ℝ) • vB + (1 : ℝ) • vC := by
      ext i; simp only [vB, vC, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    rw [hQ_eq, hCB, inner_linear_comb, hgBB, hgCC, hgBC] at horth
    have hrel : y * uQ = z * vQ := by
      field_simp [hs_pos.ne'] at horth
      have h1 : a * s * (y * uQ - z * vQ) = 0 := by
        rw [ha_eq, hb_eq, hc_eq] at horth
        rw [← hs_d, ha_eq]
        linear_combination -horth
      have := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ha_pos.ne' hs_pos.ne')
      linarith only [this]
    refine ⟨uQ / z, ?_⟩
    rw [hQ_eq]
    ext i
    simp only [nBC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hvQ : vQ = uQ / z * y := by
      rw [div_mul_eq_mul_div, eq_div_iff hz.ne']; linarith only [hrel]
    rw [hvQ]
    field_simp [hz.ne']
  set O := Ω.center
  have hA_mem_Ω : A ∈ Ω := by
    rw [hΩ]; simpa [triS] using triS.mem_circumsphere 0
  have hB_mem_Ω : B ∈ Ω := by
    rw [hΩ]; simpa [triS] using triS.mem_circumsphere 1
  have hC_mem_Ω : C ∈ Ω := by
    rw [hΩ]; simpa [triS] using triS.mem_circumsphere 2
  have hO_eq_BC : dist O B = dist O C := by
    rw [dist_comm O B, dist_comm O C, mem_sphere.mp hB_mem_Ω, mem_sphere.mp hC_mem_Ω]
  obtain ⟨tO, htO_vec⟩ := hperp_bisector O hO_eq_BC
  have hinner_BM : inner ℝ (B -ᵥ MBC) nBC = 0 := by
    have : B -ᵥ MBC = (-(1 / 2 : ℝ)) • (C -ᵥ B) := by
      ext i; simp only [MBC, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
    rw [this, inner_smul_left, RCLike.conj_to_real, hnBC_orth, mul_zero]
  have hnorm_BM : ‖B -ᵥ MBC‖ ^ 2 = a ^ 2 / 4 := by
    have hB_M : B -ᵥ MBC = (1 / 2 : ℝ) • vB + (-(1 / 2 : ℝ)) • vC := by
      have : B -ᵥ MBC = vB - (MBC -ᵥ I) := by simp [vB, vsub_eq_sub]
      rw [this, hMBC_I]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hB_M, norm_sq_linear_comb, hgBB, hgCC, hgBC]
    field_simp [hs_pos.ne']
    rw [← hs_d, ha_eq, hb_eq, hc_eq]; ring
  have htO : tO = (y * z - x * s) / (4 * x * y * z) := by
    have hAB_sq : ‖A -ᵥ O‖ ^ 2 = ‖B -ᵥ O‖ ^ 2 := by
      rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, mem_sphere.mp hA_mem_Ω,
        mem_sphere.mp hB_mem_Ω]
    have hA_M : A -ᵥ MBC = (-(b / a) - 1 / 2) • vB + (-(c / a) - 1 / 2) • vC := by
      have : A -ᵥ MBC = (A -ᵥ I) - (MBC -ᵥ I) := by simp [vsub_eq_sub]
      rw [this, hAI, hMBC_I]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hAO : A -ᵥ O = (A -ᵥ MBC) - tO • nBC := by
      rw [← htO_vec]; simp [vsub_eq_sub]
    have hBO : B -ᵥ O = (B -ᵥ MBC) - tO • nBC := by
      rw [← htO_vec]; simp [vsub_eq_sub]
    rw [hAO, hBO, norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, inner_smul_right] at hAB_sq
    have hnorm_AM : ‖A -ᵥ MBC‖ ^ 2 = (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) / 4 := by
      rw [hA_M, norm_sq_linear_comb, hgBB, hgCC, hgBC]
      field_simp [ha_pos.ne', hs_pos.ne']
      rw [← hs_d, ha_eq, hb_eq, hc_eq]; ring
    have hinner_AM : inner ℝ (A -ᵥ MBC) nBC = -(2 * x * y * z) := by
      rw [hA_M, inner_linear_comb, hgBB, hgCC, hgBC]
      field_simp [ha_pos.ne', hs_pos.ne']
      rw [← hs_d, ha_eq, hb_eq, hc_eq]; ring
    rw [hinner_BM, hnorm_BM, hnorm_AM, hinner_AM] at hAB_sq
    have hlin : 4 * x * y * z * tO = y * z - x * s := by
      have h1 : (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) / 4 + 4 * x * y * z * tO = a ^ 2 / 4 := by
        linarith only [hAB_sq]
      have h2 : 2 * b ^ 2 + 2 * c ^ 2 - 2 * a ^ 2 = 4 * (x * s - y * z) := by
        rw [← hs_d, ha_eq, hb_eq, hc_eq]; ring
      linarith only [h1, h2]
    rw [eq_div_iff (by positivity)]
    linarith only [hlin]
  obtain ⟨tK, htK_vec⟩ := hperp_bisector K hK.2.1
  have htK_quad : (2 * x * tK - 1) * (2 * y * z * tK + s) = 0 := by
    have hKB_sq : ‖K -ᵥ O‖ ^ 2 = ‖B -ᵥ O‖ ^ 2 := by
      rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, mem_sphere.mp hK.1,
        mem_sphere.mp hB_mem_Ω]
    have hKO : K -ᵥ O = (tK - tO) • nBC := by
      have : K -ᵥ O = (K -ᵥ MBC) - (O -ᵥ MBC) := by simp [vsub_eq_sub]
      rw [this, htK_vec, htO_vec, sub_smul]
    have hBO : B -ᵥ O = (B -ᵥ MBC) - tO • nBC := by
      rw [← htO_vec]; simp [vsub_eq_sub]
    rw [hKO, hBO, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, hinner_BM, hnorm_BM] at hKB_sq
    rw [hnBC_norm, htO] at hKB_sq
    have h4xyz : 4 * x * y * z ≠ 0 := by positivity
    field_simp [hs_pos.ne', h4xyz] at hKB_sq
    have h1 : 4 * x * y * z * a ^ 2 * ((2 * x * tK - 1) * (2 * y * z * tK + s)) = 0 := by
      linear_combination hKB_sq
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  have htK_pos : 0 < tK := by
    have hopp := inner_mul_nonpos_of_sOppSide hK.2.2 hnBC_orth
    have hAB_n : inner ℝ (A -ᵥ B) nBC = -(2 * x * y * z) := by
      have hAB_eq : A -ᵥ B = (-(b / a) - 1) • vB + (-(c / a)) • vC := by
        have : A -ᵥ B = (A -ᵥ I) - vB := by simp [vB, vsub_eq_sub]
        rw [this, hAI]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hAB_eq, inner_linear_comb, hgBB, hgCC, hgBC]
      field_simp [ha_pos.ne', hs_pos.ne']
      rw [← hs_d, ha_eq, hb_eq, hc_eq]; ring
    have hKB_n : inner ℝ (K -ᵥ B) nBC = tK * (a ^ 2 * x * y * z / s) := by
      have h1 : K -ᵥ B = (K -ᵥ MBC) + (1 / 2 : ℝ) • (C -ᵥ B) := by
        ext i; simp only [MBC, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
      rw [h1, inner_add_left, inner_smul_left, RCLike.conj_to_real, hnBC_orth, mul_zero, add_zero,
        htK_vec, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnBC_norm]
    rw [hAB_n, hKB_n] at hopp
    have hcoef_pos : 0 < 2 * x * y * z * (a ^ 2 * x * y * z / s) := by positivity
    have htK_nn : 0 ≤ tK := by nlinarith only [hopp, hcoef_pos]
    have htK_ne : tK ≠ 0 := by
      intro h0; rw [h0] at htK_quad
      have : -s = 0 := by linarith only [htK_quad]
      linarith only [this, hs_pos]
    exact lt_of_le_of_ne htK_nn htK_ne.symm
  have htK : tK = 1 / (2 * x) := by
    have hpos2 : 0 < 2 * y * z * tK + s := by positivity
    have h1 := (mul_eq_zero.mp htK_quad).resolve_right hpos2.ne'
    rw [eq_div_iff (by positivity)]
    linarith only [h1]
  have hKI : K -ᵥ I = (K -ᵥ MBC) + (MBC -ᵥ I) := by simp [vsub_eq_sub]
  rw [hKI, htK_vec, htK, hMBC_I]
  ext i; simp only [nBC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hx.ne']
  rw [hb_eq, hc_eq]; ring

theorem PBAdvanced022
    -- a triangle ABC
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    -- ABC satisfies the given side inequalities
    (h_side_len : dist A B < dist A C ∧ dist A C < dist B C)
    (I : ℝ²) (hI : I = incenter ⟨![A, B, C], tri⟩) -- I is the incenter
    -- M and N are the midpoints of sides CA and AB
    (M : ℝ²) (hM : M = midpoint ℝ C A)
    (N : ℝ²) (hN : N = midpoint ℝ A B)
    -- We will denote the incircle ω, and circumcircle Ω
    (ω : Sphere ℝ²) (hω : ω = insphere ⟨![A, B, C], tri⟩)
    (Ω : Sphere ℝ²) (hΩ : Ω = circumsphere ⟨![A, B, C], tri⟩)
    -- K is the midpoint of the arc BC of the circumcircle of triangle ABC which does not contain A
    (K : ℝ²) (hK : K ∈ Ω ∧ dist K B = dist K C ∧ (affineSpan ℝ {B, C}).SOppSide A K)
    -- B' ≠ B is the point where the line parallel to AC and tangent to the incircle of triangle ABC intersects side BC
    (B' : ℝ²) (hB : IsParaTangentFoot A B C B' ω)
    -- C' ≠ C be the point where the line parallel to AB and tangent to the incircle of triangle ABC intersects side BC
    (C' : ℝ²) (hC : IsParaTangentFoot A C B C' ω) :
    --  The value of $\angle NIM+\angle B'KC'$ in terms of degree is 180
    ∠ N I M + ∠ B' K C' = 180ᵒ := by
  let triS : Affine.Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
  generalize ha_d : dist B C = a
  generalize hb_d : dist C A = b
  generalize hc_d : dist A B = c
  generalize hx_d : (b + c - a) / 2 = x
  generalize hy_d : (a + c - b) / 2 = y
  generalize hz_d : (a + b - c) / 2 = z
  generalize hs_d : x + y + z = s
  have ⟨hx, hy, hz, hdetBC, hgBB, hgCC, hgBC⟩ :=
    incenter_gram tri hI ha_d hb_d hc_d hx_d hy_d hz_d hs_d
  have ha_eq : a = y + z := by linarith only [hx_d, hy_d, hz_d]
  have hb_eq : b = z + x := by linarith only [hx_d, hy_d, hz_d]
  have hc_eq : c = x + y := by linarith only [hx_d, hy_d, hz_d]
  have ha_pos : 0 < a := by linarith only [ha_eq, hy, hz]
  have hb_pos : 0 < b := by linarith only [hb_eq, hz, hx]
  have hc_pos : 0 < c := by linarith only [hc_eq, hx, hy]
  have hs_pos : 0 < s := by linarith only [hs_d, hx, hy, hz]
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
  -- Step 1: Coordinates of B' and C'
  have hB'I : B' -ᵥ I = (b / s) • vB + (y / s) • vC :=
    para_tangent_foot_coords tri hI hω hB ha_d hb_d hc_d hx_d hy_d hz_d hs_d
  have hC'I : C' -ᵥ I = (z / s) • vB + (c / s) • vC := by
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
    have hpts_swap : ![A, C, B] = ![A, B, C] ∘ e := by
      ext i; fin_cases i <;> rfl
    have tri' : AffineIndependent ℝ ![A, C, B] := by
      rw [hpts_swap]; exact tri.comp_embedding e.toEmbedding
    have hre : triS.reindex e.symm = ⟨![A, C, B], tri'⟩ := by
      ext i; fin_cases i <;> rfl
    have hI' : I = incenter ⟨![A, C, B], tri'⟩ := by
      rw [← hre, incenter_reindex, hI]
    have hω' : ω = insphere ⟨![A, C, B], tri'⟩ := by
      rw [← hre, insphere_reindex, hω]
    have hraw := para_tangent_foot_coords tri' hI' hω' hC
      (a := a) (b := c) (c := b) (x := x) (y := z) (z := y) (s := s)
      (by rw [dist_comm C B]; exact ha_d)
      (by rw [dist_comm B A]; exact hc_d)
      (by rw [dist_comm A C]; exact hb_d)
      (by linarith only [hx_d])
      (by linarith only [hz_d])
      (by linarith only [hy_d])
      (by linarith only [hs_d])
    rw [add_comm] at hraw
    exact hraw
  -- Step 2: Coordinates of M and N
  have hMI : M -ᵥ I = (-(b / (2 * a))) • vB + ((a - c) / (2 * a)) • vC := by
    have : M -ᵥ I = (1 / 2 : ℝ) • vC + (1 / 2 : ℝ) • (A -ᵥ I) := by
      rw [hM]
      ext i; simp only [vC, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
    rw [this, hAI]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [ha_pos.ne']; ring
  have hNI : N -ᵥ I = ((a - b) / (2 * a)) • vB + (-(c / (2 * a))) • vC := by
    have : N -ᵥ I = (1 / 2 : ℝ) • (A -ᵥ I) + (1 / 2 : ℝ) • vB := by
      rw [hN]
      ext i; simp only [vB, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
    rw [this, hAI]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [ha_pos.ne']; ring
  -- Step 3: Coordinates of K
  have hKI : K -ᵥ I = (b / (2 * x)) • vB + (c / (2 * x)) • vC :=
    arc_midpoint_coords tri hI hΩ hK ha_d hb_d hc_d hx_d hy_d hz_d hs_d
  -- Step 4: Express B' -ᵥ K and C' -ᵥ K and verify the two core inner product / norm identities
  have hB'K : B' -ᵥ K = ((2 * x * b - s * b) / (2 * x * s)) • vB +
      ((2 * x * y - s * c) / (2 * x * s)) • vC := by
    have : B' -ᵥ K = (B' -ᵥ I) - (K -ᵥ I) := by simp [vsub_eq_sub]
    rw [this, hB'I, hKI]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hx.ne', hs_pos.ne']; ring
  have hC'K : C' -ᵥ K = ((2 * x * z - s * b) / (2 * x * s)) • vB +
      ((2 * x * c - s * c) / (2 * x * s)) • vC := by
    have : C' -ᵥ K = (C' -ᵥ I) - (K -ᵥ I) := by simp [vsub_eq_sub]
    rw [this, hC'I, hKI]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hx.ne', hs_pos.ne']; ring
  have hid1 : inner ℝ (B' -ᵥ K) (C' -ᵥ K) = -(a ^ 2 / (x * s)) * inner ℝ (N -ᵥ I) (M -ᵥ I) := by
    rw [hB'K, hC'K, hNI, hMI, inner_linear_comb, inner_linear_comb, hgBB, hgCC, hgBC]
    field_simp [ha_pos.ne', hx.ne', hs_pos.ne']
    rw [← hs_d, ha_eq, hb_eq, hc_eq]; ring
  have hid2 : ‖B' -ᵥ K‖ ^ 2 * ‖C' -ᵥ K‖ ^ 2 =
      (a ^ 2 / (x * s)) ^ 2 * (‖N -ᵥ I‖ ^ 2 * ‖M -ᵥ I‖ ^ 2) := by
    have hN2 : ‖N -ᵥ I‖ ^ 2 = ((a - b) ^ 2 * (a * c * y) + 2 * (a - b) * (-c) * (-(a * y * z)) +
        (-c) ^ 2 * (a * b * z)) / (4 * a ^ 2 * s) := by
      rw [hNI, norm_sq_linear_comb, hgBB, hgCC, hgBC]
      field_simp [ha_pos.ne', hs_pos.ne']; ring
    have hM2 : ‖M -ᵥ I‖ ^ 2 = ((-b) ^ 2 * (a * c * y) + 2 * (-b) * (a - c) * (-(a * y * z)) +
        (a - c) ^ 2 * (a * b * z)) / (4 * a ^ 2 * s) := by
      rw [hMI, norm_sq_linear_comb, hgBB, hgCC, hgBC]
      field_simp [ha_pos.ne', hs_pos.ne']; ring
    have hBK2 : ‖B' -ᵥ K‖ ^ 2 = ((2 * x * b - s * b) ^ 2 * (a * c * y) +
        2 * (2 * x * b - s * b) * (2 * x * y - s * c) * (-(a * y * z)) +
        (2 * x * y - s * c) ^ 2 * (a * b * z)) / (4 * x ^ 2 * s ^ 3) := by
      rw [hB'K, norm_sq_linear_comb, hgBB, hgCC, hgBC]
      field_simp [hx.ne', hs_pos.ne']; ring
    have hCK2 : ‖C' -ᵥ K‖ ^ 2 = ((2 * x * z - s * b) ^ 2 * (a * c * y) +
        2 * (2 * x * z - s * b) * (2 * x * c - s * c) * (-(a * y * z)) +
        (2 * x * c - s * c) ^ 2 * (a * b * z)) / (4 * x ^ 2 * s ^ 3) := by
      rw [hC'K, norm_sq_linear_comb, hgBB, hgCC, hgBC]
      field_simp [hx.ne', hs_pos.ne']; ring
    rw [hBK2, hCK2, hN2, hM2]
    field_simp [ha_pos.ne', hx.ne', hs_pos.ne']
    rw [← hs_d, ha_eq, hb_eq, hc_eq]
    ring
  have hNI_pos : 0 < ‖N -ᵥ I‖ := by
    have hne : N -ᵥ I ≠ 0 := by
      intro h0
      have hNI' := hNI
      rw [h0] at hNI'
      have hd : det2 (0 : ℝ²) vB = 0 := by simp [det2]
      rw [hNI'] at hd
      have hd2 := det2_linear_comb vB vC ((a - b) / (2 * a)) (-(c / (2 * a))) 1 0
      simp only [one_smul, zero_smul, add_zero, mul_zero, mul_one, zero_sub] at hd2
      rw [hd2] at hd
      have hcz : -(c / (2 * a)) = 0 := by
        have := (mul_eq_zero.mp hd).resolve_right hdetBC
        linarith only [this]
      have hpos : 0 < c / (2 * a) := by positivity
      linarith only [hcz, hpos]
    exact norm_pos_iff.mpr hne
  have hMI_pos : 0 < ‖M -ᵥ I‖ := by
    have hne : M -ᵥ I ≠ 0 := by
      intro h0
      have hMI' := hMI
      rw [h0] at hMI'
      have hd : det2 (0 : ℝ²) vC = 0 := by simp [det2]
      rw [hMI'] at hd
      have hd2 := det2_linear_comb vB vC (-(b / (2 * a))) ((a - c) / (2 * a)) 0 1
      simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, sub_zero] at hd2
      rw [hd2] at hd
      have hbz : -(b / (2 * a)) = 0 := (mul_eq_zero.mp hd).resolve_right hdetBC
      have hpos : 0 < b / (2 * a) := by positivity
      linarith only [hbz, hpos]
    exact norm_pos_iff.mpr hne
  have hnorm_prod_eq : ‖B' -ᵥ K‖ * ‖C' -ᵥ K‖ = (a ^ 2 / (x * s)) * (‖N -ᵥ I‖ * ‖M -ᵥ I‖) := by
    have hsq : (‖B' -ᵥ K‖ * ‖C' -ᵥ K‖) ^ 2 = ((a ^ 2 / (x * s)) * (‖N -ᵥ I‖ * ‖M -ᵥ I‖)) ^ 2 := by
      linear_combination hid2
    have hnn1 : 0 ≤ ‖B' -ᵥ K‖ * ‖C' -ᵥ K‖ := by positivity
    have hnn2 : 0 ≤ (a ^ 2 / (x * s)) * (‖N -ᵥ I‖ * ‖M -ᵥ I‖) := by positivity
    nlinarith only [hsq, hnn1, hnn2]
  have hcos_eq : Real.cos (∠ B' K C') = Real.cos (π - ∠ N I M) := by
    rw [Real.cos_pi_sub]
    change Real.cos (InnerProductGeometry.angle (B' -ᵥ K) (C' -ᵥ K)) =
      -Real.cos (InnerProductGeometry.angle (N -ᵥ I) (M -ᵥ I))
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, hid1, hnorm_prod_eq]
    have hfac_ne : a ^ 2 / (x * s) ≠ 0 := by positivity
    have hnm_ne : ‖N -ᵥ I‖ * ‖M -ᵥ I‖ ≠ 0 := by positivity
    field_simp [hfac_ne, hnm_ne]
  have hangle_eq : ∠ B' K C' = π - ∠ N I M := by
    apply Real.injOn_cos
    · exact ⟨angle_nonneg B' K C', angle_le_pi B' K C'⟩
    · exact ⟨by linarith [angle_le_pi N I M], by linarith [angle_nonneg N I M]⟩
    · exact hcos_eq
  linarith only [hangle_eq]
