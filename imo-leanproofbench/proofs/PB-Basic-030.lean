import Mathlib

open Real Affine Simplex EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

-- A predicate that ABCD is a trapezoid with legs AB, CD
structure IsTrapezoid (A B C D : ℝ²) : Prop where
  nodup : [A,B,C,D].Nodup
  ncoll : ¬ Collinear ℝ {A,B,C,D}
  para : (affineSpan ℝ {B, C}) ∥ (affineSpan ℝ {D, A})
  order : (affineSpan ℝ {A, B}).WSameSide C D

-- A predicate that two sphere are tangent somehow (externally or internally)
def SphereTangent (s1 s2 : Sphere ℝ²) :=
  s1.IsExtTangent s2 ∨ s1.IsIntTangent s2 ∨ s2.IsIntTangent s1

private def det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private def rot90 (u : ℝ²) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(u 1), u 0]

private lemma rot90_apply_zero (u : ℝ²) : rot90 u 0 = -(u 1) := rfl
private lemma rot90_apply_one (u : ℝ²) : rot90 u 1 = u 0 := rfl

private lemma euclid_norm_sq (u : ℝ²) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclid_inner_eq (u v : ℝ²) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma lagrange_id (u v : ℝ²) :
    det2 u v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [det2, euclid_inner_eq, euclid_norm_sq, euclid_norm_sq]
  ring

private lemma inner_rot90 (v u : ℝ²) : inner ℝ v (rot90 u) = det2 u v := by
  rw [euclid_inner_eq, det2, rot90_apply_zero, rot90_apply_one]
  ring

private lemma inner_self_rot90 (u : ℝ²) : inner ℝ u (rot90 u) = 0 := by
  rw [inner_rot90, det2]; ring

private lemma norm_sq_rot90 (u : ℝ²) : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [euclid_norm_sq, euclid_norm_sq, rot90_apply_zero, rot90_apply_one]; ring

private lemma rot90_add (u v : ℝ²) : rot90 (u + v) = rot90 u + rot90 v := by
  ext i
  match i with
  | 0 => simp [rot90_apply_zero]; ring
  | 1 => simp [rot90_apply_one]

private lemma rot90_smul (r : ℝ) (u : ℝ²) : rot90 (r • u) = r • rot90 u := by
  ext i
  match i with
  | 0 => simp [rot90_apply_zero]
  | 1 => simp [rot90_apply_one]

private lemma inner_vsub_eq_of_mem_affineSpan_pair {A B p n : ℝ²}
    (hp : p ∈ affineSpan ℝ ({A, B} : Set ℝ²)) (hn : inner ℝ (B -ᵥ A) n = 0) :
    inner ℝ (p -ᵥ A) n = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
  obtain ⟨r, hr⟩ := hp
  rw [← hr, AffineMap.lineMap_apply, vadd_vsub, inner_smul_left, RCLike.conj_to_real, hn, mul_zero]

private lemma inner_mul_nonneg_of_wSameSide {A B x y n : ℝ²}
    (h : (affineSpan ℝ ({A, B} : Set ℝ²)).WSameSide x y)
    (hn : inner ℝ (B -ᵥ A) n = 0) :
    0 ≤ inner ℝ (x -ᵥ A) n * inner ℝ (y -ᵥ A) n := by
  rcases h with ⟨p₁, hp₁, p₂, hp₂, hray⟩
  have hx : inner ℝ (x -ᵥ p₁) n = inner ℝ (x -ᵥ A) n := by
    have : x -ᵥ p₁ = (x -ᵥ A) - (p₁ -ᵥ A) := by simp [vsub_eq_sub]
    rw [this, inner_sub_left, inner_vsub_eq_of_mem_affineSpan_pair hp₁ hn, sub_zero]
  have hy : inner ℝ (y -ᵥ p₂) n = inner ℝ (y -ᵥ A) n := by
    have : y -ᵥ p₂ = (y -ᵥ A) - (p₂ -ᵥ A) := by simp [vsub_eq_sub]
    rw [this, inner_sub_left, inner_vsub_eq_of_mem_affineSpan_pair hp₂ hn, sub_zero]
  rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
  · rw [h0, inner_zero_left] at hx; rw [← hx, zero_mul]
  · rw [h0, inner_zero_left] at hy; rw [← hy, mul_zero]
  · have hinner := congr_arg (fun w : ℝ² => inner ℝ w n) hr
    simp only [inner_smul_left, RCLike.conj_to_real, hx, hy] at hinner
    have hmul : r₁ * (inner ℝ (x -ᵥ A) n * inner ℝ (y -ᵥ A) n) = r₂ * inner ℝ (y -ᵥ A) n ^ 2 := by
      linear_combination inner ℝ (y -ᵥ A) n * hinner
    have hnn : 0 ≤ r₂ * inner ℝ (y -ᵥ A) n ^ 2 := by positivity
    nlinarith only [hmul, hr₁, hnn]

private lemma inner_pos_of_sSameSide {A B x y n : ℝ²}
    (hAB : A ≠ B) (h : (affineSpan ℝ ({A, B} : Set ℝ²)).SSameSide x y)
    (hn_orth : inner ℝ (B -ᵥ A) n = 0) (hn_norm : ‖n‖ ^ 2 = ‖B -ᵥ A‖ ^ 2)
    (hy_pos : 0 < inner ℝ (y -ᵥ A) n) :
    0 < inner ℝ (x -ᵥ A) n := by
  have hnn := inner_mul_nonneg_of_wSameSide h.1 hn_orth
  have hx_nonneg : 0 ≤ inner ℝ (x -ᵥ A) n := by nlinarith only [hnn, hy_pos]
  have hx_ne : inner ℝ (x -ᵥ A) n ≠ 0 := by
    intro h0
    have hAB_pos : 0 < ‖B -ᵥ A‖ ^ 2 := by
      have : B -ᵥ A ≠ 0 := vsub_ne_zero.mpr hAB.symm
      positivity
    have hdet0 : det2 (B -ᵥ A) (x -ᵥ A) = 0 := by
      have hi0 : (B -ᵥ A) 0 * n 0 + (B -ᵥ A) 1 * n 1 = 0 := by rwa [← euclid_inner_eq]
      have hx0 : (x -ᵥ A) 0 * n 0 + (x -ᵥ A) 1 * n 1 = 0 := by rwa [← euclid_inner_eq]
      have hnn_eq : n 0 ^ 2 + n 1 ^ 2 = ‖B -ᵥ A‖ ^ 2 := by rw [← euclid_norm_sq, hn_norm]
      have h1 : det2 (B -ᵥ A) (x -ᵥ A) * n 0 = 0 := by
        simp only [det2]; linear_combination (x -ᵥ A) 1 * hi0 - (B -ᵥ A) 1 * hx0
      have h2 : det2 (B -ᵥ A) (x -ᵥ A) * n 1 = 0 := by
        simp only [det2]; linear_combination -(x -ᵥ A) 0 * hi0 + (B -ᵥ A) 0 * hx0
      have hsq : det2 (B -ᵥ A) (x -ᵥ A) ^ 2 * ‖B -ᵥ A‖ ^ 2 = 0 := by
        rw [← hnn_eq]
        linear_combination (det2 (B -ᵥ A) (x -ᵥ A) * n 0) * h1 +
          (det2 (B -ᵥ A) (x -ᵥ A) * n 1) * h2
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hAB_pos.ne')
    apply h.2.1
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨inner ℝ (x -ᵥ A) (B -ᵥ A) / ‖B -ᵥ A‖ ^ 2, ?_⟩
    rw [AffineMap.lineMap_apply]
    ext i
    have hba : (B -ᵥ A) 0 ^ 2 + (B -ᵥ A) 1 ^ 2 = ‖B -ᵥ A‖ ^ 2 := (euclid_norm_sq _).symm
    have hAB_ne : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)
    simp only [det2, vsub_eq_sub, PiLp.sub_apply] at hdet0 hba
    match i with
    | 0 =>
      simp only [euclid_inner_eq, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hAB_ne]
      linear_combination (B 1 - A 1) * hdet0 + (x 0 - A 0) * hba
    | 1 =>
      simp only [euclid_inner_eq, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hAB_ne]
      linear_combination -(B 0 - A 0) * hdet0 + (x 1 - A 1) * hba
  exact lt_of_le_of_ne hx_nonneg hx_ne.symm

private lemma circle_center_radius_of_inscribed_angle
    {A B X n : ℝ²} {W : Sphere ℝ²} {θ : Real.Angle}
    (hAB : A ≠ B) (hAW : A ∈ W) (hBW : B ∈ W) (hXW : X ∈ W)
    (hn_orth : inner ℝ (B -ᵥ A) n = 0) (hn_norm : ‖n‖ ^ 2 = ‖B -ᵥ A‖ ^ 2)
    (hX_side : 0 < inner ℝ (X -ᵥ A) n)
    (hθ : (∠ A X B : Real.Angle) = θ) :
    let c := Real.Angle.cos θ / Real.Angle.sin θ
    W.center -ᵥ midpoint ℝ A B = (c / 2) • n ∧
    W.radius ^ 2 = (1 + c ^ 2) / 4 * ‖B -ᵥ A‖ ^ 2 ∧
    0 ≤ W.radius := by
  intro c
  set M := midpoint ℝ A B
  set d := B -ᵥ A
  have hd_pos : 0 < ‖d‖ ^ 2 := by
    have : d ≠ 0 := vsub_ne_zero.mpr hAB.symm
    positivity
  have hAM : A -ᵥ M = (-(1 / 2 : ℝ)) • d := by
    ext i; simp only [M, d, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
  have hBM : B -ᵥ M = (1 / 2 : ℝ) • d := by
    ext i; simp only [M, d, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
  -- Orthogonal basis decomposition for any vector w in terms of d and n
  have hbasis : ∀ w : ℝ², w = (inner ℝ w d / ‖d‖ ^ 2) • d + (inner ℝ w n / ‖d‖ ^ 2) • n := by
    intro w
    have hdn : d 0 * n 0 + d 1 * n 1 = 0 := by rwa [← euclid_inner_eq]
    have hd2 : d 0 ^ 2 + d 1 ^ 2 = ‖d‖ ^ 2 := (euclid_norm_sq d).symm
    have hn2 : n 0 ^ 2 + n 1 ^ 2 = ‖d‖ ^ 2 := by rw [← euclid_norm_sq, hn_norm]
    have h1 : d 0 ^ 2 + n 0 ^ 2 = ‖d‖ ^ 2 := by
      have hsq : (d 0 ^ 2 + n 0 ^ 2 - ‖d‖ ^ 2) * ‖d‖ ^ 2 = 0 := by
        have hn2' : n 0 ^ 2 + n 1 ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by linarith only [hd2, hn2]
        rw [← hd2]
        linear_combination (d 0 * n 0 - d 1 * n 1) * hdn + d 1 ^ 2 * hn2'
      have h0 := (mul_eq_zero.mp hsq).resolve_right hd_pos.ne'
      linarith only [h0]
    have h2 : d 1 ^ 2 + n 1 ^ 2 = ‖d‖ ^ 2 := by
      linarith only [hd2, hn2, h1]
    have h12 : d 0 * d 1 + n 0 * n 1 = 0 := by
      have hsq : (d 0 * d 1 + n 0 * n 1) ^ 2 = 0 := by
        linear_combination (d 1 ^ 2 + n 1 ^ 2) * h1 + ‖d‖ ^ 2 * h2 -
          (n 0 ^ 2 + n 1 ^ 2) * hd2 - ‖d‖ ^ 2 * hn2 + (d 0 * n 0 + d 1 * n 1) * hdn
      exact sq_eq_zero_iff.mp hsq
    have hd_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hAB.symm)
    ext i
    match i with
    | 0 =>
      simp only [euclid_inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd_ne]
      linear_combination -w 0 * h1 - w 1 * h12
    | 1 =>
      simp only [euclid_inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd_ne]
      linear_combination -w 0 * h12 - w 1 * h2
  -- Step 1: O -ᵥ M is orthogonal to d, so O -ᵥ M = (c0 / 2) • n
  have hOM_orth : inner ℝ (W.center -ᵥ M) d = 0 := by
    have hA2 : ‖A -ᵥ W.center‖ ^ 2 = W.radius ^ 2 := by
      rw [← dist_eq_norm_vsub, mem_sphere.mp hAW]
    have hB2 : ‖B -ᵥ W.center‖ ^ 2 = W.radius ^ 2 := by
      rw [← dist_eq_norm_vsub, mem_sphere.mp hBW]
    have hA_eq : A -ᵥ W.center = (-(1 / 2 : ℝ)) • d - (W.center -ᵥ M) := by
      have : A -ᵥ W.center = (A -ᵥ M) - (W.center -ᵥ M) := by simp [vsub_eq_sub]
      rw [this, hAM]
    have hB_eq : B -ᵥ W.center = (1 / 2 : ℝ) • d - (W.center -ᵥ M) := by
      have : B -ᵥ W.center = (B -ᵥ M) - (W.center -ᵥ M) := by simp [vsub_eq_sub]
      rw [this, hBM]
    rw [hA_eq, norm_sub_sq_real, norm_smul, inner_smul_left] at hA2
    rw [hB_eq, norm_sub_sq_real, norm_smul, inner_smul_left] at hB2
    simp only [Real.norm_eq_abs, abs_neg, RCLike.conj_to_real] at hA2 hB2
    rw [real_inner_comm] at hA2 hB2
    linarith
  set c0 := 2 * inner ℝ (W.center -ᵥ M) n / ‖d‖ ^ 2
  have hOM : W.center -ᵥ M = (c0 / 2) • n := by
    have h := hbasis (W.center -ᵥ M)
    rw [hOM_orth, zero_div, zero_smul, zero_add] at h
    rw [h]; congr 1; simp only [c0]; ring
  have hR2 : W.radius ^ 2 = (1 + c0 ^ 2) / 4 * ‖d‖ ^ 2 := by
    have hA2 : ‖A -ᵥ W.center‖ ^ 2 = W.radius ^ 2 := by
      rw [← dist_eq_norm_vsub, mem_sphere.mp hAW]
    have hA_eq : A -ᵥ W.center = (-(1 / 2 : ℝ)) • d - (c0 / 2) • n := by
      have : A -ᵥ W.center = (A -ᵥ M) - (W.center -ᵥ M) := by simp [vsub_eq_sub]
      rw [this, hAM, hOM]
    rw [hA_eq, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hn_orth] at hA2
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, sub_zero] at hA2
    rw [hn_norm] at hA2
    linarith
  -- Step 2: Decompose X -ᵥ M = (p / 2) • d + (q / 2) • n with q > 0
  set p := 2 * inner ℝ (X -ᵥ M) d / ‖d‖ ^ 2
  set q := 2 * inner ℝ (X -ᵥ M) n / ‖d‖ ^ 2
  have hXM : X -ᵥ M = (p / 2) • d + (q / 2) • n := by
    have h := hbasis (X -ᵥ M)
    rw [h]; congr 1 <;> congr 1 <;> simp only [p, q] <;> ring
  have hq_pos : 0 < q := by
    have hXMn : inner ℝ (X -ᵥ M) n = inner ℝ (X -ᵥ A) n := by
      have : X -ᵥ M = (X -ᵥ A) + (A -ᵥ M) := by simp [vsub_eq_sub]
      rw [this, inner_add_left, hAM, inner_smul_left, RCLike.conj_to_real, hn_orth, mul_zero, add_zero]
    simp only [q, hXMn]
    positivity
  have hpq : p ^ 2 + q ^ 2 - 1 = 2 * c0 * q := by
    have hX2 : ‖X -ᵥ W.center‖ ^ 2 = W.radius ^ 2 := by
      rw [← dist_eq_norm_vsub, mem_sphere.mp hXW]
    have hXO : X -ᵥ W.center = (p / 2) • d + ((q - c0) / 2) • n := by
      have : X -ᵥ W.center = (X -ᵥ M) - (W.center -ᵥ M) := by simp [vsub_eq_sub]
      rw [this, hXM, hOM]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hXO, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hn_orth, hR2] at hX2
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, add_zero] at hX2
    rw [hn_norm] at hX2
    have : (p ^ 2 + (q - c0) ^ 2 - (1 + c0 ^ 2)) * ‖d‖ ^ 2 = 0 := by linarith
    have h0 := (mul_eq_zero.mp this).resolve_right hd_pos.ne'
    linarith
  -- Step 3: Compute inner (A -ᵥ X) (B -ᵥ X) and ‖A -ᵥ X‖ * ‖B -ᵥ X‖
  have hAX : A -ᵥ X = (-(1 + p) / 2) • d + (-(q / 2)) • n := by
    have : A -ᵥ X = (A -ᵥ M) - (X -ᵥ M) := by simp [vsub_eq_sub]
    rw [this, hAM, hXM]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hBX : B -ᵥ X = ((1 - p) / 2) • d + (-(q / 2)) • n := by
    have : B -ᵥ X = (B -ᵥ M) - (X -ᵥ M) := by simp [vsub_eq_sub]
    rw [this, hBM, hXM]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hinner_AX_BX : inner ℝ (A -ᵥ X) (B -ᵥ X) = c0 * q / 2 * ‖d‖ ^ 2 := by
    have hn_orth' : inner ℝ n d = 0 := by rw [real_inner_comm]; exact hn_orth
    rw [hAX, hBX]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn_orth, hn_orth', hn_norm]
    linear_combination (‖d‖ ^ 2 / 4) * hpq
  have hdet_AX_BX_sq : det2 (A -ᵥ X) (B -ᵥ X) ^ 2 = q ^ 2 / 4 * ‖d‖ ^ 4 := by
    have hdet_dn_sq : det2 d n ^ 2 = ‖d‖ ^ 4 := by
      have := lagrange_id d n
      rw [hn_orth, zero_pow two_ne_zero, add_zero, hn_norm] at this
      linarith only [this]
    have hdet_lin : det2 (A -ᵥ X) (B -ᵥ X) = (q / 2) * det2 d n := by
      rw [hAX, hBX]
      simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdet_lin, mul_pow, hdet_dn_sq]
    ring
  have hnorm_prod : ‖A -ᵥ X‖ * ‖B -ᵥ X‖ = q * Real.sqrt (1 + c0 ^ 2) / 2 * ‖d‖ ^ 2 := by
    have hsq : (‖A -ᵥ X‖ * ‖B -ᵥ X‖) ^ 2 = (q * Real.sqrt (1 + c0 ^ 2) / 2 * ‖d‖ ^ 2) ^ 2 := by
      have hlag := lagrange_id (A -ᵥ X) (B -ᵥ X)
      rw [hdet_AX_BX_sq, hinner_AX_BX] at hlag
      have hsq_rt : Real.sqrt (1 + c0 ^ 2) ^ 2 = 1 + c0 ^ 2 := Real.sq_sqrt (by positivity)
      linear_combination -hlag - (q ^ 2 * ‖d‖ ^ 4 / 4) * hsq_rt
    have hnn1 : 0 ≤ ‖A -ᵥ X‖ * ‖B -ᵥ X‖ := by positivity
    have hnn2 : 0 ≤ q * Real.sqrt (1 + c0 ^ 2) / 2 * ‖d‖ ^ 2 := by positivity
    nlinarith only [hsq, hnn1, hnn2]
  -- Step 4: Extract cos θ and sin θ, deduce c = c0!
  have hrt_pos : 0 < Real.sqrt (1 + c0 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos (∠ A X B) = c0 / Real.sqrt (1 + c0 ^ 2) := by
    have hca := InnerProductGeometry.cos_angle (A -ᵥ X) (B -ᵥ X)
    change Real.cos (InnerProductGeometry.angle (A -ᵥ X) (B -ᵥ X)) = _
    have hd_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hAB.symm)
    rw [hca, hinner_AX_BX, hnorm_prod]
    field_simp [hq_pos.ne', hrt_pos.ne', hd_ne]
  have hsin : Real.sin (∠ A X B) = 1 / Real.sqrt (1 + c0 ^ 2) := by
    have hsin_nn : 0 ≤ Real.sin (∠ A X B) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg A X B) (angle_le_pi A X B)
    have hsc := Real.sin_sq_add_cos_sq (∠ A X B)
    rw [hcos, div_pow, Real.sq_sqrt (by positivity)] at hsc
    have hsin_sq : Real.sin (∠ A X B) ^ 2 = (1 / Real.sqrt (1 + c0 ^ 2)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hpos : (1 : ℝ) + c0 ^ 2 ≠ 0 := by positivity
      field_simp [hpos] at hsc ⊢
      linarith
    have hrhs_nn : 0 ≤ 1 / Real.sqrt (1 + c0 ^ 2) := by positivity
    nlinarith only [hsin_sq, hsin_nn, hrhs_nn]
  have hc_eq : c = c0 := by
    have hcos_θ : Real.Angle.cos θ = Real.cos (∠ A X B) := by
      rw [← hθ, Real.Angle.cos_coe]
    have hsin_θ : Real.Angle.sin θ = Real.sin (∠ A X B) := by
      rw [← hθ, Real.Angle.sin_coe]
    simp only [c, hcos_θ, hsin_θ, hcos, hsin]
    field_simp [hrt_pos.ne']
  rw [hc_eq]
  exact ⟨hOM, hR2, Sphere.radius_nonneg_of_mem hAW⟩

theorem PBBasic030 (A B C D : ℝ²) (trapezoid : IsTrapezoid A B C D)
    (W₁ W₂ W₃ W₄ : Sphere ℝ²)
    (h_AW₁ : A ∈ W₁) (h_BW₁ : B ∈ W₁) (h_CW₂ : C ∈ W₂) (h_DW₂ : D ∈ W₂)
    (h_AW₃ : A ∈ W₃) (h_BW₃ : B ∈ W₃) (h_CW₄ : C ∈ W₄) (h_DW₄ : D ∈ W₄)
    (tangent_W : SphereTangent W₁ W₂) (α β : Angle)
    (X₁ X₂ X₃ X₄ : ℝ²) -- X₁ ... X₄ will be the points to measure the inscribed angles
    (h_XW₁ : X₁ ∈ W₁) (h_XW₂ : X₂ ∈ W₂) (h_XW₃ : X₃ ∈ W₃) (h_XW₄ : X₄ ∈ W₄)
    -- since a point measures inscribed angle of an arc opposite to the given point,
    -- X₁, X₃ should be on the same side as AB, and X₂, X₄ on the same side as CD
    (h_side_X₁ : (affineSpan ℝ {A, B}).SSameSide X₁ C)
    (h_side_X₂ : (affineSpan ℝ {C, D}).SSameSide X₂ A)
    (h_side_X₃ : (affineSpan ℝ {A, B}).SSameSide X₃ C)
    (h_side_X₄ : (affineSpan ℝ {C, D}).SSameSide X₄ A)
    (angle_X₁ : ∠ A X₁ B = α) (angle_X₂ : ∠ C X₂ D = β)
    (angle_X₃ : ∠ A X₃ B = β) (angle_X₄ : ∠ C X₄ D = α) :
    SphereTangent W₃ W₄ := by
  -- Extract pairwise distinctness from trapezoid.nodup
  have hnodup := trapezoid.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  have hAB : A ≠ B := hnodup.1.1
  have hBC : B ≠ C := hnodup.2.1.1
  have hCD : C ≠ D := hnodup.2.2.1
  have hDA : D ≠ A := Ne.symm hnodup.1.2.2
  -- Parallel bases: C -ᵥ B = lam • (D -ᵥ A)
  have hlam_ex : ∃ lam : ℝ, C -ᵥ B = lam • (D -ᵥ A) := by
    have hdir := trapezoid.para.direction_eq
    simp only [direction_affineSpan, vectorSpan_pair] at hdir
    have hmem : B -ᵥ C ∈ Submodule.span ℝ ({D -ᵥ A} : Set ℝ²) := by
      rw [← hdir]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    refine ⟨-t, ?_⟩
    rw [← neg_vsub_eq_vsub_rev, ← ht, neg_smul]
  obtain ⟨lam, hlam⟩ := hlam_ex
  have hlam_ne : lam ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hlam
    exact hBC (vsub_eq_zero_iff_eq.mp hlam).symm
  set Δ := det2 (B -ᵥ A) (D -ᵥ A)
  have hdet_C : det2 (B -ᵥ A) (C -ᵥ A) = lam * Δ := by
    have hCA : C -ᵥ A = lam • (D -ᵥ A) + (B -ᵥ A) := by
      have : C -ᵥ A = (C -ᵥ B) + (B -ᵥ A) := by simp [vsub_eq_sub]
      rw [this, hlam]
    rw [hCA]
    simp only [Δ, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_C_ne : det2 (B -ᵥ A) (C -ᵥ A) ≠ 0 := by
    intro h0
    apply h_side_X₁.2.2
    have hAB_pos : 0 < ‖B -ᵥ A‖ ^ 2 := by
      have : B -ᵥ A ≠ 0 := vsub_ne_zero.mpr hAB.symm
      positivity
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨inner ℝ (C -ᵥ A) (B -ᵥ A) / ‖B -ᵥ A‖ ^ 2, ?_⟩
    rw [AffineMap.lineMap_apply]
    ext i
    have hba : (B -ᵥ A) 0 ^ 2 + (B -ᵥ A) 1 ^ 2 = ‖B -ᵥ A‖ ^ 2 := (euclid_norm_sq _).symm
    have hAB_ne : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)
    simp only [det2, vsub_eq_sub, PiLp.sub_apply] at h0 hba
    match i with
    | 0 =>
      simp only [euclid_inner_eq, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hAB_ne]
      linear_combination (B 1 - A 1) * h0 + (C 0 - A 0) * hba
    | 1 =>
      simp only [euclid_inner_eq, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hAB_ne]
      linear_combination -(B 0 - A 0) * h0 + (C 1 - A 1) * hba
  have hΔ_ne : Δ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet_C; exact hdet_C_ne hdet_C
  -- Use trapezoid.order to prove lam > 0
  have hlam_pos : 0 < lam := by
    have hnn := inner_mul_nonneg_of_wSameSide trapezoid.order (inner_self_rot90 (B -ᵥ A))
    rw [inner_rot90, inner_rot90, hdet_C] at hnn
    have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ_ne
    have hmul : 0 ≤ lam * Δ ^ 2 := by linarith only [hnn]
    have hle : 0 ≤ lam := by nlinarith only [hmul, hΔ2]
    exact lt_of_le_of_ne hle hlam_ne.symm
  -- Choose sign σ so that nAB points toward C and nCD points toward A
  set σ : ℝ := if Δ < 0 then 1 else -1
  have hσΔ : 0 < -(σ * Δ) := by
    simp only [σ]
    split_ifs with h
    · linarith
    · have : 0 < Δ := lt_of_le_of_ne (not_lt.mp h) hΔ_ne.symm
      linarith
  have hσ2 : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  set nAB := σ • rot90 (A -ᵥ B)
  set nCD := σ • rot90 (C -ᵥ D)
  have hnAB_orth : inner ℝ (B -ᵥ A) nAB = 0 := by
    simp only [nAB, inner_smul_right]
    have : B -ᵥ A = -(A -ᵥ B) := (neg_vsub_eq_vsub_rev A B).symm
    rw [this, inner_neg_left, inner_self_rot90, neg_zero, mul_zero]
  have hnCD_orth : inner ℝ (D -ᵥ C) nCD = 0 := by
    simp only [nCD, inner_smul_right]
    have : D -ᵥ C = -(C -ᵥ D) := (neg_vsub_eq_vsub_rev C D).symm
    rw [this, inner_neg_left, inner_self_rot90, neg_zero, mul_zero]
  have hnAB_norm : ‖nAB‖ ^ 2 = ‖B -ᵥ A‖ ^ 2 := by
    simp only [nAB, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hσ2, one_mul, norm_sq_rot90]
    rw [← neg_vsub_eq_vsub_rev, norm_neg]
  have hnCD_norm : ‖nCD‖ ^ 2 = ‖D -ᵥ C‖ ^ 2 := by
    simp only [nCD, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hσ2, one_mul, norm_sq_rot90]
    rw [← neg_vsub_eq_vsub_rev, norm_neg]
  have hC_pos : 0 < inner ℝ (C -ᵥ A) nAB := by
    simp only [nAB, inner_smul_right, inner_rot90]
    have : det2 (A -ᵥ B) (C -ᵥ A) = -det2 (B -ᵥ A) (C -ᵥ A) := by
      simp only [det2, vsub_eq_sub, PiLp.sub_apply]; ring
    rw [this, hdet_C]
    nlinarith only [hlam_pos, hσΔ]
  have hA_pos : 0 < inner ℝ (A -ᵥ C) nCD := by
    have hAC_eq : inner ℝ (A -ᵥ C) nCD = inner ℝ (A -ᵥ D) nCD := by
      have : A -ᵥ C = (A -ᵥ D) + (D -ᵥ C) := by simp [vsub_eq_sub]
      rw [this, inner_add_left, hnCD_orth, add_zero]
    rw [hAC_eq]
    simp only [nCD, inner_smul_right, inner_rot90]
    have hCD_eq : C -ᵥ D = (1 - lam) • (A -ᵥ D) + (B -ᵥ A) := by
      have h1 : C -ᵥ D = (C -ᵥ B) + (B -ᵥ A) + (A -ᵥ D) := by simp [vsub_eq_sub]
      rw [h1, hlam]
      ext i; simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdet_AD : det2 (C -ᵥ D) (A -ᵥ D) = -Δ := by
      rw [hCD_eq]
      simp only [Δ, det2, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdet_AD]
    linarith
  -- Side positivity for X₁, X₂, X₃, X₄
  have hX₁_pos := inner_pos_of_sSameSide hAB h_side_X₁ hnAB_orth hnAB_norm hC_pos
  have hX₂_pos := inner_pos_of_sSameSide hCD h_side_X₂ hnCD_orth hnCD_norm hA_pos
  have hX₃_pos := inner_pos_of_sSameSide hAB h_side_X₃ hnAB_orth hnAB_norm hC_pos
  have hX₄_pos := inner_pos_of_sSameSide hCD h_side_X₄ hnCD_orth hnCD_norm hA_pos
  -- Extract centers and radii of W₁, W₂, W₃, W₄
  have ⟨hO₁, hR₁, hR₁_nn⟩ :=
    circle_center_radius_of_inscribed_angle hAB h_AW₁ h_BW₁ h_XW₁ hnAB_orth hnAB_norm hX₁_pos angle_X₁
  have ⟨hO₂, hR₂, hR₂_nn⟩ :=
    circle_center_radius_of_inscribed_angle hCD h_CW₂ h_DW₂ h_XW₂ hnCD_orth hnCD_norm hX₂_pos angle_X₂
  have ⟨hO₃, hR₃, hR₃_nn⟩ :=
    circle_center_radius_of_inscribed_angle hAB h_AW₃ h_BW₃ h_XW₃ hnAB_orth hnAB_norm hX₃_pos angle_X₃
  have ⟨hO₄, hR₄, hR₄_nn⟩ :=
    circle_center_radius_of_inscribed_angle hCD h_CW₄ h_DW₄ h_XW₄ hnCD_orth hnCD_norm hX₄_pos angle_X₄
  -- Key trapezoid symmetry identity: inner (MAB -ᵥ MCD) (nAB + nCD) = 0
  set MAB := midpoint ℝ A B
  set MCD := midpoint ℝ C D
  have hmid_orth : inner ℝ (MAB -ᵥ MCD) nCD = -inner ℝ (MAB -ᵥ MCD) nAB := by
    have hM : MAB -ᵥ MCD = ((1 + lam) / 2) • (A -ᵥ D) := by
      have hBC' : B -ᵥ C = lam • (A -ᵥ D) := by
        ext i
        have hi := congr_arg (fun w : ℝ² => w i) hlam
        simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith only [hi]
      ext i
      have hi := congr_arg (fun w : ℝ² => w i) hBC'
      simp only [MAB, MCD, midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv] at hi ⊢
      linarith
    have hN : nAB + nCD = (σ * (1 - lam)) • rot90 (A -ᵥ D) := by
      have hsum : (A -ᵥ B) + (C -ᵥ D) = (1 - lam) • (A -ᵥ D) := by
        have h1 : (A -ᵥ B) + (C -ᵥ D) = (A -ᵥ D) + (C -ᵥ B) := by
          ext i; simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply]; ring
        rw [h1, hlam]
        ext i; simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      simp only [nAB, nCD, ← smul_add, ← rot90_add, hsum, rot90_smul, smul_smul]
    have hzero : inner ℝ (MAB -ᵥ MCD) (nAB + nCD) = 0 := by
      rw [hM, hN, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_self_rot90]
      ring
    rw [inner_add_right] at hzero
    linarith
  -- Compute dist(O1, O2)^2 - R1^2 - R2^2 = dist(O3, O4)^2 - R3^2 - R4^2
  set c₁ := Real.Angle.cos α / Real.Angle.sin α
  set c₂ := Real.Angle.cos β / Real.Angle.sin β
  have hdiff_eq :
      dist W₁.center W₂.center ^ 2 - W₁.radius ^ 2 - W₂.radius ^ 2 =
      dist W₃.center W₄.center ^ 2 - W₃.radius ^ 2 - W₄.radius ^ 2 := by
    have h12 : W₁.center -ᵥ W₂.center = (MAB -ᵥ MCD) + (c₁ / 2) • nAB - (c₂ / 2) • nCD := by
      have : W₁.center -ᵥ W₂.center = (MAB -ᵥ MCD) + (W₁.center -ᵥ MAB) - (W₂.center -ᵥ MCD) := by
        simp [vsub_eq_sub]
      rw [this, hO₁, hO₂]
    have h34 : W₃.center -ᵥ W₄.center = (MAB -ᵥ MCD) + (c₂ / 2) • nAB - (c₁ / 2) • nCD := by
      have : W₃.center -ᵥ W₄.center = (MAB -ᵥ MCD) + (W₃.center -ᵥ MAB) - (W₄.center -ᵥ MCD) := by
        simp [vsub_eq_sub]
      rw [this, hO₃, hO₄]
    have hexp : ∀ (x y : ℝ),
        ‖(MAB -ᵥ MCD) + (x / 2) • nAB - (y / 2) • nCD‖ ^ 2 -
        (1 + x ^ 2) / 4 * ‖B -ᵥ A‖ ^ 2 - (1 + y ^ 2) / 4 * ‖D -ᵥ C‖ ^ 2 =
        ‖MAB -ᵥ MCD‖ ^ 2 - 1 / 4 * ‖B -ᵥ A‖ ^ 2 - 1 / 4 * ‖D -ᵥ C‖ ^ 2 +
        (x + y) * inner ℝ (MAB -ᵥ MCD) nAB - x * y / 2 * inner ℝ nAB nCD := by
      intro x y
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hnAB_norm, hnCD_norm, hmid_orth]
      ring
    rw [dist_eq_norm_vsub, dist_eq_norm_vsub, h12, h34, hR₁, hR₂, hR₃, hR₄, hexp c₁ c₂, hexp c₂ c₁]
    ring
  have hprod_eq : 4 * W₁.radius ^ 2 * W₂.radius ^ 2 = 4 * W₃.radius ^ 2 * W₄.radius ^ 2 := by
    rw [hR₁, hR₂, hR₃, hR₄]; ring
  -- Use tangency of W₁, W₂ to get (d12^2 - R1^2 - R2^2)^2 = 4 R1^2 R2^2
  have htan12 : (dist W₁.center W₂.center ^ 2 - W₁.radius ^ 2 - W₂.radius ^ 2) ^ 2 =
      4 * W₁.radius ^ 2 * W₂.radius ^ 2 := by
    rcases tangent_W with h | h | h
    · have hd := h.dist_center
      rw [hd]; ring
    · have hd := h.dist_center
      rw [hd]; ring
    · have hd := h.dist_center
      rw [dist_comm, hd]; ring
  have htan34 : (dist W₃.center W₄.center ^ 2 - W₃.radius ^ 2 - W₄.radius ^ 2) ^ 2 =
      4 * W₃.radius ^ 2 * W₄.radius ^ 2 := by
    rw [← hdiff_eq, ← hprod_eq, htan12]
  have hfac : (dist W₃.center W₄.center ^ 2 - (W₃.radius + W₄.radius) ^ 2) *
      (dist W₃.center W₄.center ^ 2 - (W₃.radius - W₄.radius) ^ 2) = 0 := by
    linarith [htan34]
  have hd_nn : 0 ≤ dist W₃.center W₄.center := dist_nonneg
  rcases mul_eq_zero.mp hfac with h_ext | h_int
  · left
    rw [Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, hR₃_nn, hR₄_nn⟩
    nlinarith only [h_ext, hd_nn, hR₃_nn, hR₄_nn]
  · rcases le_total W₃.radius W₄.radius with hle | hle
    · right; left
      rw [Sphere.isIntTangent_iff_dist_center]
      refine ⟨?_, hR₃_nn, hR₄_nn⟩
      nlinarith only [h_int, hd_nn, hle]
    · right; right
      rw [Sphere.isIntTangent_iff_dist_center]
      refine ⟨?_, hR₄_nn, hR₃_nn⟩
      rw [dist_comm]
      nlinarith only [h_int, hd_nn, hle]
