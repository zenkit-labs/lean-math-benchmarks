import Mathlib

/-
Given a triangle $XYZ$ with circumcenter $O$, the incircle of triangle
$XYZ$ has center $I$. Let $M,N$ on the sides $XY,XZ$
respectively such that $YM=ZN=YZ$. If $\gamma$ is the angle created
by two lines $MN,OI$, what is $\frac{\gamma}{2}$ in terms of degree?
-/
open Real Affine Simplex EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation degrees "ᵒ" => (degrees * π / 180)

private lemma inner_r2'' (u v : ℝ²) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma mem_line_iff_exists_smul'' {P Q R : ℝ²} :
    R ∈ affineSpan ℝ {P, Q} ↔ ∃ t : ℝ, R - Q = t • (P - Q) := by
  have h : R = (R - Q) +ᵥ Q := by simp [vadd_eq_add]
  conv_lhs => rw [h]
  rw [vadd_right_mem_affineSpan_pair]
  simp [vsub_eq_sub, eq_comm]

private lemma inner_eq_zero_of_mem_altitude'' (T : Triangle ℝ ℝ²) {p : ℝ²} {i j k : Fin 3}
    (hp : p ∈ T.altitude i) (hj : j ≠ i) (hk : k ≠ i) :
    inner ℝ (T.points j - T.points k) (p - T.points i) = 0 := by
  rw [Simplex.altitude_def, AffineSubspace.mem_inf_iff] at hp
  have hmk : p -ᵥ T.points i ∈ (affineSpan ℝ (T.points '' {i}ᶜ)).directionᗮ :=
    AffineSubspace.mem_mk'.mp hp.1
  have hdir : T.points j - T.points k ∈ (affineSpan ℝ (T.points '' {i}ᶜ)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ
      (Set.mem_image_of_mem T.points hj) (Set.mem_image_of_mem T.points hk)
  have h1 := Submodule.inner_right_of_mem_orthogonal hdir hmk
  simpa [vsub_eq_sub] using h1

private lemma dist_mul_height_eq_abs_cross
    (P Q R : ℝ²) (tri : AffineIndependent ℝ ![P, Q, R]) :
    dist Q R * (⟨![P, Q, R], tri⟩ : Triangle ℝ ℝ²).height 0 =
      |(Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0| := by
  set T : Triangle ℝ ℝ² := ⟨![P, Q, R], tri⟩
  set F := T.altitudeFoot 0
  have hface0 : Set.range (T.faceOpposite 0).points = {Q, R} := by
    rw [Simplex.range_faceOpposite_points]
    ext q
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · exact absurd rfl hi
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  have hF_mem : F ∈ affineSpan ℝ {Q, R} := by
    rw [show F = T.altitudeFoot 0 from rfl, ← hface0]
    exact Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 0
  obtain ⟨t, ht⟩ := mem_line_iff_exists_smul''.mp hF_mem
  have hF_orth : inner ℝ (P - F) (Q - R) = 0 := by
    have hmem : F ∈ T.altitude 0 := Simplex.altitudeFoot_mem_altitude T 0
    have h0 := inner_eq_zero_of_mem_altitude'' T hmem (j := 1) (k := 2) (by decide) (by decide)
    have h1 : inner ℝ (Q - R) (F - P) = 0 := by simpa [T] using h0
    rw [show F - P = -(P - F) by abel, inner_neg_right, real_inner_comm] at h1
    linarith only [h1]
  have hcross_eq : (Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0 =
      (P - F) 0 * (Q - R) 1 - (P - F) 1 * (Q - R) 0 := by
    have hF0 : F 0 - R 0 = t * (Q 0 - R 0) := by
      have := congr_arg (fun w : ℝ² => w 0) ht
      simpa using this
    have hF1 : F 1 - R 1 = t * (Q 1 - R 1) := by
      have := congr_arg (fun w : ℝ² => w 1) ht
      simpa using this
    simp only [PiLp.sub_apply]
    linear_combination (Q 1 - R 1) * hF0 - (Q 0 - R 0) * hF1
  have hsq : (dist Q R * T.height 0) ^ 2 =
      ((Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0) ^ 2 := by
    rw [hcross_eq]
    have h1 : dist Q R ^ 2 = (Q - R) 0 ^ 2 + (Q - R) 1 ^ 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_r2'']; ring
    have h2 : T.height 0 ^ 2 = (P - F) 0 ^ 2 + (P - F) 1 ^ 2 := by
      have : T.height 0 = dist P F := rfl
      rw [this, dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_r2'']; ring
    have h3 : (P - F) 0 * (Q - R) 0 + (P - F) 1 * (Q - R) 1 = 0 := by
      simpa [inner_r2''] using hF_orth
    calc (dist Q R * T.height 0) ^ 2 = dist Q R ^ 2 * T.height 0 ^ 2 := by ring
      _ = ((Q - R) 0 ^ 2 + (Q - R) 1 ^ 2) * ((P - F) 0 ^ 2 + (P - F) 1 ^ 2) := by rw [h1, h2]
      _ = ((P - F) 0 * (Q - R) 1 - (P - F) 1 * (Q - R) 0) ^ 2 := by
          linear_combination ((P - F) 0 * (Q - R) 0 + (P - F) 1 * (Q - R) 1) * h3
  have hnn : 0 ≤ dist Q R * T.height 0 := mul_nonneg dist_nonneg (T.height_pos 0).le
  set y := |(Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0|
  have hy : 0 ≤ y := abs_nonneg _
  have hy2 : y ^ 2 = ((Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0) ^ 2 := sq_abs _
  have hfac : (dist Q R * T.height 0 - y) * (dist Q R * T.height 0 + y) = 0 := by
    linear_combination hsq - hy2
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · linarith only [hsub]
  · linarith only [hadd, hnn, hy]

private lemma triangle_incenter_formula
    (X Y Z : ℝ²) (tri : AffineIndependent ℝ ![X, Y, Z]) :
    let T : Triangle ℝ ℝ² := ⟨![X, Y, Z], tri⟩
    let a := dist Y Z
    let b := dist Z X
    let c := dist X Y
    (a + b + c) • T.incenter = a • X + b • Y + c • Z := by
  intro T a b c
  have hX_ne_Y : X ≠ Y := tri.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hY_ne_Z : Y ≠ Z := tri.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hZ_ne_X : Z ≠ X := tri.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have ha_pos : 0 < a := dist_pos.mpr hY_ne_Z
  have hb_pos : 0 < b := dist_pos.mpr hZ_ne_X
  have hc_pos : 0 < c := dist_pos.mpr hX_ne_Y
  set K : ℝ := |(Y - X) 0 * (Z - X) 1 - (Y - X) 1 * (Z - X) 0|
  have h0 : a * T.height 0 = K := dist_mul_height_eq_abs_cross X Y Z tri
  let e1 : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  have tri1 : AffineIndependent ℝ ![Y, Z, X] := by
    have : (![Y, Z, X] : Fin 3 → ℝ²) = T.points ∘ e1 := by
      ext i; fin_cases i <;> rfl
    rw [this]; exact tri.comp_embedding e1.toEmbedding
  have h1 : b * T.height 1 = K := by
    have h := dist_mul_height_eq_abs_cross Y Z X tri1
    have hh : (⟨![Y, Z, X], tri1⟩ : Triangle ℝ ℝ²).height 0 = T.height 1 := by
      have hre : (⟨![Y, Z, X], tri1⟩ : Triangle ℝ ℝ²) = T.reindex e1.symm := by
        ext i; fin_cases i <;> rfl
      rw [hre, Simplex.height_reindex]
      rfl
    rw [hh] at h
    have hK : |(Z - Y) 0 * (X - Y) 1 - (Z - Y) 1 * (X - Y) 0| = K := by
      congr 1; simp only [PiLp.sub_apply]; ring
    rw [hK] at h
    exact h
  let e2 : Fin 3 ≃ Fin 3 :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by decide
      right_inv := by decide }
  have tri2 : AffineIndependent ℝ ![Z, X, Y] := by
    have : (![Z, X, Y] : Fin 3 → ℝ²) = T.points ∘ e2 := by
      ext i; fin_cases i <;> rfl
    rw [this]; exact tri.comp_embedding e2.toEmbedding
  have h2 : c * T.height 2 = K := by
    have h := dist_mul_height_eq_abs_cross Z X Y tri2
    have hh : (⟨![Z, X, Y], tri2⟩ : Triangle ℝ ℝ²).height 0 = T.height 2 := by
      have hre : (⟨![Z, X, Y], tri2⟩ : Triangle ℝ ℝ²) = T.reindex e2.symm := by
        ext i; fin_cases i <;> rfl
      rw [hre, Simplex.height_reindex]
      rfl
    rw [hh] at h
    have hK : |(X - Z) 0 * (Y - Z) 1 - (X - Z) 1 * (Y - Z) 0| = K := by
      congr 1; simp only [PiLp.sub_apply]; ring
    rw [hK] at h
    exact h
  have hK_pos : 0 < K := by
    rw [← h0]; exact mul_pos ha_pos (T.height_pos 0)
  have hw0 : (T.height 0)⁻¹ = a / K := by
    rw [eq_div_iff (ne_of_gt hK_pos), ← h0, inv_mul_eq_iff_eq_mul₀ (T.height_pos 0).ne']; ring
  have hw1 : (T.height 1)⁻¹ = b / K := by
    rw [eq_div_iff (ne_of_gt hK_pos), ← h1, inv_mul_eq_iff_eq_mul₀ (T.height_pos 1).ne']; ring
  have hw2 : (T.height 2)⁻¹ = c / K := by
    rw [eq_div_iff (ne_of_gt hK_pos), ← h2, inv_mul_eq_iff_eq_mul₀ (T.height_pos 2).ne']; ring
  have hsum_unnorm : ∑ i : Fin 3, T.excenterWeightsUnnorm ∅ i = (a + b + c) / K := by
    rw [Fin.sum_univ_three]
    simp only [Simplex.excenterWeightsUnnorm_empty_apply, hw0, hw1, hw2]
    ring
  have habc_ne : a + b + c ≠ 0 := by linarith only [ha_pos, hb_pos, hc_pos]
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  have hw_eq0 : T.excenterWeights ∅ 0 = a / (a + b + c) := by
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_unnorm,
      Simplex.excenterWeightsUnnorm_empty_apply, hw0]
    field_simp
  have hw_eq1 : T.excenterWeights ∅ 1 = b / (a + b + c) := by
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_unnorm,
      Simplex.excenterWeightsUnnorm_empty_apply, hw1]
    field_simp
  have hw_eq2 : T.excenterWeights ∅ 2 = c / (a + b + c) := by
    rw [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_unnorm,
      Simplex.excenterWeightsUnnorm_empty_apply, hw2]
    field_simp
  have hinc := T.incenter_eq_affineCombination
  rw [Finset.affineCombination_eq_linear_combination _ _ _ T.excenterExists_empty.sum_excenterWeights_eq_one,
    Fin.sum_univ_three, hw_eq0, hw_eq1, hw_eq2] at hinc
  have hp0 : T.points 0 = X := rfl
  have hp1 : T.points 1 = Y := rfl
  have hp2 : T.points 2 = Z := rfl
  rw [hp0, hp1, hp2] at hinc
  rw [hinc, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ habc_ne, mul_div_cancel₀ _ habc_ne, mul_div_cancel₀ _ habc_ne]

private lemma sbtw_dist_formula {P Q R : ℝ²} (h : Sbtw ℝ P Q R) :
    dist P R • Q = dist R Q • P + dist P Q • R := by
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hQ⟩, hne⟩ := h
  have hQ_eq : Q = (1 - t) • P + t • R := by
    rw [← hQ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  have hRQ : dist R Q = (1 - t) * dist P R := by
    rw [dist_eq_norm, dist_eq_norm]
    have : R - Q = (1 - t) • (R - P) := by
      rw [hQ_eq]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith only [ht1]), norm_sub_rev]
  have hPQ : dist P Q = t * dist P R := by
    rw [dist_eq_norm, dist_eq_norm]
    have : P - Q = t • (P - R) := by
      rw [hQ_eq]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, norm_smul, Real.norm_of_nonneg ht0]
  rw [hRQ, hPQ, hQ_eq]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem PBBasic025
    -- Given a triangle $XYZ$
    (X Y Z : ℝ²) (tri : AffineIndependent ℝ ![X, Y, Z]) :
    -- with circumcenter $O$,
    let O := circumcenter ⟨![X, Y, Z], tri⟩
    -- the incircle of triangle $XYZ$ has center $I$.
    let I := incenter ⟨![X, Y, Z], tri⟩
    -- Let $M,N$ on the sides $XY,XZ$ respectively such that $YM=ZN=YZ$.
    ∀ M N : ℝ², Sbtw ℝ X M Y → Sbtw ℝ X N Z →
    dist Y M = dist Y Z → dist Z N = dist Y Z →
    -- take an auxiliary point `p` at the intersection of `MN` and `OI`
    -- and two helper points `p₁ p₂` on the lines to define the angle `gamma`
    ∀ (p p₁ p₂ : ℝ²), p ∈ affineSpan ℝ {M, N} → p ∈ affineSpan ℝ {O, I} →
    p₁ ∈ affineSpan ℝ {M, N} → p₂ ∈ affineSpan ℝ {O, I} →
    let γ := ∠ p₁ p p₂
    -- it is true that once we know `γ / 2` is supposed to equal `45ᵒ`, we don't
    -- need the condition γ ≤ 90ᵒ but in general, we probably mean to take
    -- the non-obtuse angle when measuring an angle between lines
    γ ≤ 90ᵒ → γ / 2 = 45ᵒ := by
  intro O I M N hM hN hYM hZN p p₁ p₂ hpMN hpOI hp₁MN hp₂OI γ _
  set T : Triangle ℝ ℝ² := ⟨![X, Y, Z], tri⟩
  set a : ℝ := dist Y Z
  set b : ℝ := dist Z X
  set c : ℝ := dist X Y
  have ha_pos : 0 < a := dist_pos.mpr (tri.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hb_pos : 0 < b := dist_pos.mpr (tri.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have hc_pos : 0 < c := dist_pos.mpr (tri.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  set x : ℝ² := X - O
  set y : ℝ² := Y - O
  set z : ℝ² := Z - O
  set R : ℝ := T.circumradius
  have hxx : inner ℝ x x = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
    simpa [T, O, R] using congr_arg (· ^ 2) (T.dist_circumcenter_eq_circumradius 0)
  have hyy : inner ℝ y y = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
    simpa [T, O, R] using congr_arg (· ^ 2) (T.dist_circumcenter_eq_circumradius 1)
  have hzz : inner ℝ z z = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
    simpa [T, O, R] using congr_arg (· ^ 2) (T.dist_circumcenter_eq_circumradius 2)
  have hx2 : ‖x‖ ^ 2 = R ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact hxx
  have hy2 : ‖y‖ ^ 2 = R ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact hyy
  have hz2 : ‖z‖ ^ 2 = R ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact hzz
  have hyz : 2 * inner ℝ y z = 2 * R ^ 2 - a ^ 2 := by
    have h1 : ‖y - z‖ ^ 2 = a ^ 2 := by
      have : y - z = Y - Z := by simp [y, z]
      rw [this, ← dist_eq_norm]
    rw [norm_sub_sq_real, hy2, hz2] at h1
    linarith only [h1]
  have hzx : 2 * inner ℝ z x = 2 * R ^ 2 - b ^ 2 := by
    have h1 : ‖z - x‖ ^ 2 = b ^ 2 := by
      have : z - x = Z - X := by simp [z, x]
      rw [this, ← dist_eq_norm]
    rw [norm_sub_sq_real, hz2, hx2] at h1
    linarith only [h1]
  have hxy : 2 * inner ℝ x y = 2 * R ^ 2 - c ^ 2 := by
    have h1 : ‖x - y‖ ^ 2 = c ^ 2 := by
      have : x - y = X - Y := by simp [x, y]
      rw [this, ← dist_eq_norm]
    rw [norm_sub_sq_real, hx2, hy2] at h1
    linarith only [h1]
  have hIO : (a + b + c) • (I - O) = a • x + b • y + c • z := by
    have hI' : (a + b + c) • I = a • X + b • Y + c • Z := triangle_incenter_formula X Y Z tri
    rw [smul_sub, hI', add_smul, add_smul]
    simp only [x, y, z, smul_sub]
    abel
  have hM_dist : dist X M = c - a := by
    have hsum := hM.wbtw.dist_add_dist
    rw [dist_comm M Y, hYM] at hsum
    linarith only [hsum]
  have hN_dist : dist X N = b - a := by
    have hsum := hN.wbtw.dist_add_dist
    rw [dist_comm N Z, hZN, dist_comm X Z] at hsum
    linarith only [hsum]
  have hM_vec : c • (M - O) = a • x + (c - a) • y := by
    have h1 := sbtw_dist_formula hM
    rw [hYM, hM_dist] at h1
    calc c • (M - O) = c • M - c • O := smul_sub c M O
      _ = (a • X + (c - a) • Y) - (a • O + (c - a) • O) := by
          rw [h1, ← add_smul]; congr 1; congr 1; ring
      _ = a • x + (c - a) • y := by simp only [x, y, smul_sub]; abel
  have hN_vec : b • (N - O) = a • x + (b - a) • z := by
    have h1 := sbtw_dist_formula hN
    rw [dist_comm X Z, hZN, hN_dist] at h1
    calc b • (N - O) = b • N - b • O := smul_sub b N O
      _ = (a • X + (b - a) • Z) - (a • O + (b - a) • O) := by
          rw [h1, ← add_smul]; congr 1; congr 1; ring
      _ = a • x + (b - a) • z := by simp only [x, z, smul_sub]; abel
  have hMN_vec : (b * c) • (M - N) = (a * b - a * c) • x + (b * c - a * b) • y + (a * c - b * c) • z := by
    have h1 : (b * c) • (M - N) = b • (c • (M - O)) - c • (b • (N - O)) := by
      have hMN : M - N = (M - O) - (N - O) := by abel
      rw [hMN, smul_sub, mul_smul, mul_comm b c, mul_smul]
    rw [h1, hM_vec, hN_vec, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have horth_IO_MN : inner ℝ (I - O) (M - N) = 0 := by
    have exy : inner ℝ x y = R ^ 2 - c ^ 2 / 2 := by linarith only [hxy]
    have eyx : inner ℝ y x = R ^ 2 - c ^ 2 / 2 := by rw [real_inner_comm]; exact exy
    have eyz : inner ℝ y z = R ^ 2 - a ^ 2 / 2 := by linarith only [hyz]
    have ezy : inner ℝ z y = R ^ 2 - a ^ 2 / 2 := by rw [real_inner_comm]; exact eyz
    have ezx : inner ℝ z x = R ^ 2 - b ^ 2 / 2 := by linarith only [hzx]
    have exz : inner ℝ x z = R ^ 2 - b ^ 2 / 2 := by rw [real_inner_comm]; exact ezx
    have hprod : 2 * inner ℝ ((a + b + c) • (I - O)) ((b * c) • (M - N)) = 0 := by
      rw [hIO, hMN_vec]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      rw [hxx, hyy, hzz, exy, eyx, eyz, ezy, ezx, exz]
      ring
    have hscalar : (2 * (a + b + c) * (b * c)) * inner ℝ (I - O) (M - N) = 0 := by
      rw [← hprod]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hpos : 2 * (a + b + c) * (b * c) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hscalar).resolve_left hpos
  obtain ⟨t1, ht1⟩ := mem_line_iff_exists_smul''.mp hpMN
  obtain ⟨t1', ht1'⟩ := mem_line_iff_exists_smul''.mp hp₁MN
  obtain ⟨t2, ht2⟩ := mem_line_iff_exists_smul''.mp hpOI
  obtain ⟨t2', ht2'⟩ := mem_line_iff_exists_smul''.mp hp₂OI
  have hp1_sub : p₁ - p = (t1' - t1) • (M - N) := by
    have : p₁ - p = (p₁ - N) - (p - N) := by abel
    rw [this, ht1', ht1, ← sub_smul]
  have hp2_sub : p₂ - p = (t2' - t2) • (O - I) := by
    have : p₂ - p = (p₂ - I) - (p - I) := by abel
    rw [this, ht2', ht2, ← sub_smul]
  have hp_orth : inner ℝ (p₁ -ᵥ p) (p₂ -ᵥ p) = 0 := by
    rw [vsub_eq_sub, vsub_eq_sub, hp1_sub, hp2_sub, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have h2 : inner ℝ (M - N) (O - I) = 0 := by
      rw [show O - I = -(I - O) by abel, inner_neg_right]
      have h3 : inner ℝ (M - N) (I - O) = 0 := by
        rw [real_inner_comm]; exact horth_IO_MN
      rw [h3, neg_zero]
    rw [h2]
    ring
  have hγ : γ = π / 2 := by
    show InnerProductGeometry.angle (p₁ -ᵥ p) (p₂ -ᵥ p) = π / 2
    rw [InnerProductGeometry.angle, hp_orth, zero_div, Real.arccos_zero]
  rw [hγ]
  ring
