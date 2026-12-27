import Mathlib

/-
Let $H$ be the orthocenter of acute triangle $ABC$, let $F$ be
the foot of the altitude from $C$ to $AB$, and let $P$ be the reflection
of $H$ across $BC$. Suppose that the circumcircle of triangle $AFP$
intersects line $BC$ at two distinct points $X$ and $Y$. Prove
that $C$ is the midpoint of $XY$.
-/
open Affine Simplex EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma inner_r2 (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private def rot90 (u : ℝ²) : ℝ² := WithLp.toLp 2 ![-u 1, u 0]

private lemma inner_rot90_self (u : ℝ²) (hu : inner ℝ u u = 1) :
    inner ℝ (rot90 u) (rot90 u) = 1 := by
  rw [inner_r2] at hu ⊢
  simp only [rot90, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

private lemma inner_u_rot90 (u : ℝ²) : inner ℝ u (rot90 u) = 0 := by
  rw [inner_r2]
  simp only [rot90, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma decomp_onb (u w : ℝ²) (hu : inner ℝ u u = 1) :
    w = (inner ℝ w u) • u + (inner ℝ w (rot90 u)) • rot90 u := by
  rw [inner_r2] at hu
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2, rot90,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -(w 0) * hu
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2, rot90,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -(w 1) * hu

private lemma inner_onb (u w₁ w₂ : ℝ²) (hu : inner ℝ u u = 1) :
    inner ℝ w₁ w₂ =
      (inner ℝ w₁ u) * (inner ℝ w₂ u) +
      (inner ℝ w₁ (rot90 u)) * (inner ℝ w₂ (rot90 u)) := by
  rw [inner_r2] at hu ⊢
  simp only [inner_r2, rot90, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination -(w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) * hu

private lemma inner_lincomb {u : ℝ²} (hu : inner ℝ u u = 1) (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (x₁ • u + y₁ • rot90 u) (x₂ • u + y₂ • rot90 u) = x₁ * x₂ + y₁ * y₂ := by
  have hvv := inner_rot90_self u hu
  have huv := inner_u_rot90 u
  have hvu : inner ℝ (rot90 u) u = 0 := by rw [real_inner_comm]; exact huv
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hu, hvv, huv, hvu]
  ring

private lemma inner_lincomb_u {u : ℝ²} (hu : inner ℝ u u = 1) (x y : ℝ) :
    inner ℝ (x • u + y • rot90 u) u = x := by
  have h := inner_lincomb hu x y 1 0
  simpa using h

private lemma inner_lincomb_v {u : ℝ²} (hu : inner ℝ u u = 1) (x y : ℝ) :
    inner ℝ (x • u + y • rot90 u) (rot90 u) = y := by
  have h := inner_lincomb hu x y 0 1
  simpa using h

private lemma dist_sq_onb (u P Q : ℝ²) (hu : inner ℝ u u = 1) :
    dist P Q ^ 2 = (inner ℝ (P - Q) u) ^ 2 + (inner ℝ (P - Q) (rot90 u)) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_onb u (P - Q) (P - Q) hu]
  ring

private lemma mem_line_iff_exists_smul {P Q R : ℝ²} :
    R ∈ affineSpan ℝ {P, Q} ↔ ∃ t : ℝ, R - Q = t • (P - Q) := by
  have h : R = (R - Q) +ᵥ Q := by simp [vadd_eq_add]
  conv_lhs => rw [h]
  rw [vadd_right_mem_affineSpan_pair]
  simp [vsub_eq_sub, eq_comm]

private lemma mem_direction_pair_orth_iff {P Q w : ℝ²} :
    w ∈ (affineSpan ℝ {P, Q}).directionᗮ ↔ inner ℝ (P - Q) w = 0 := by
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal]
  constructor
  · intro h
    have hmem : P - Q ∈ Submodule.span ℝ {P -ᵥ Q} := by
      rw [vsub_eq_sub]
      exact Submodule.subset_span (Set.mem_singleton _)
    exact h (P - Q) hmem
  · intro h z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨t, rfl⟩ := hz
    rw [vsub_eq_sub, inner_smul_left, RCLike.conj_to_real, h, mul_zero]

private lemma inner_pos_of_angle_lt_pi_div_two {P Q R : ℝ²}
    (hP : P ≠ Q) (hR : R ≠ Q) (h : ∠ P Q R < Real.pi / 2) :
    0 < inner ℝ (P - Q) (R - Q) := by
  have h1 : InnerProductGeometry.angle (P - Q) (R - Q) < Real.pi / 2 := by
    simpa [EuclideanGeometry.angle, vsub_eq_sub] using h
  have h0 : 0 ≤ InnerProductGeometry.angle (P - Q) (R - Q) :=
    InnerProductGeometry.angle_nonneg _ _
  have hcos : 0 < Real.cos (InnerProductGeometry.angle (P - Q) (R - Q)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hn1 : 0 < ‖P - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hP)
  have hn2 : 0 < ‖R - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hR)
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  positivity

private lemma inner_eq_zero_of_mem_altitude (T : Triangle ℝ ℝ²) {p : ℝ²} {i j k : Fin 3}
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

private lemma core_pb28_reflection
    (F u : ℝ²) (hu : inner ℝ u u = 1)
    (a b c : ℝ) (hb_ne : b ≠ 0) (hc_ne : c ≠ 0)
    (hab_neg : a * b < 0) (h_angC : 0 < a * b + c ^ 2)
    (B C H P : ℝ²)
    (hBF : B - F = b • u) (hCF : C - F = c • rot90 u)
    (hHF : H - F = (-(a * b) / c) • rot90 u)
    (hP : P = reflection (affineSpan ℝ {B, C}) H) :
    inner ℝ (P - F) (rot90 u) ≠ 0 := by
  have hbc2_ne : b ^ 2 + c ^ 2 ≠ 0 := (by positivity : 0 < b ^ 2 + c ^ 2).ne'
  have hBC_eq : B - C = b • u + (-c) • rot90 u := by
    have h1 : B - C = (B - F) - (C - F) := by abel
    rw [h1, hBF, hCF]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  let s := affineSpan ℝ ({B, C} : Set ℝ²)
  let n : ℝ² := c • u + b • rot90 u
  have hn_orth : n ∈ s.directionᗮ := by
    rw [mem_direction_pair_orth_iff, hBC_eq, inner_lincomb hu]
    ring
  let α : ℝ := -(b * (a * b + c ^ 2)) / (c * (b ^ 2 + c ^ 2))
  let β : ℝ := (a * b + c ^ 2) / (b ^ 2 + c ^ 2)
  let Q : ℝ² := C + β • (B - C)
  have hQ_mem : Q ∈ s := by
    rw [mem_line_iff_exists_smul]
    exact ⟨β, by simp [Q]⟩
  have hH_decomp : H = (α • n) +ᵥ Q := by
    rw [vadd_eq_add]
    have hdiff : H - Q = α • n := by
      have h1 : H - Q = (H - F) - (C - F) - β • (B - C) := by simp [Q]; abel
      rw [h1, hHF, hCF, hBC_eq]
      have hu_c : -(β * b) = α * c := by simp only [α, β]; field_simp
      have hv_c : -(a * b) / c - c - β * (-c) = α * b := by simp only [α, β]; field_simp; ring
      ext i
      simp only [n, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (u i) * hu_c + (rot90 u i) * hv_c
    calc H = (H - Q) + Q := by abel
      _ = α • n + Q := by rw [hdiff]
  have hP_eq : P = H - (2 * α) • n := by
    have hrefl := EuclideanGeometry.reflection_orthogonal_vadd hQ_mem (Submodule.smul_mem _ α hn_orth)
    rw [← hH_decomp, ← hP] at hrefl
    rw [hrefl, vadd_eq_add]
    have hQ_eq : Q = H - α • n := by rw [hH_decomp, vadd_eq_add]; abel
    rw [hQ_eq]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hPF : P - F = (-(2 * α * c)) • u + (-(a * b) / c - 2 * α * b) • rot90 u := by
    have h1 : P - F = (H - F) - (2 * α) • n := by rw [hP_eq]; abel
    rw [h1, hHF]
    ext i; simp only [n, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hPF, inner_lincomb_v hu]
  have hval : -(a * b) / c - 2 * α * b =
      (b ^ 2 * (a * b + c ^ 2) + c ^ 2 * (b ^ 2 - a * b)) / (c * (b ^ 2 + c ^ 2)) := by
    simp only [α]; field_simp; ring
  rw [hval]
  have hnum_pos : 0 < b ^ 2 * (a * b + c ^ 2) + c ^ 2 * (b ^ 2 - a * b) := by
    have h1 : 0 < b ^ 2 := sq_pos_of_ne_zero hb_ne
    have h2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
    have h3 : 0 < b ^ 2 - a * b := by linarith only [h1, hab_neg]
    exact add_pos (mul_pos h1 h_angC) (mul_pos h2 h3)
  exact div_ne_zero hnum_pos.ne' (mul_ne_zero hc_ne hbc2_ne)

private lemma core_pb28
    (F u : ℝ²) (hu : inner ℝ u u = 1)
    (a b c : ℝ) (hab_ne : a ≠ b) (hc_ne : c ≠ 0)
    (h_angA : 0 < a * (a - b)) (h_angB : 0 < b * (b - a)) (h_angC : 0 < a * b + c ^ 2)
    (A B C H P X Y : ℝ²)
    (hAF : A - F = a • u) (hBF : B - F = b • u) (hCF : C - F = c • rot90 u)
    (hHF : H - F = (-(a * b) / c) • rot90 u)
    (hP : P = reflection (affineSpan ℝ {B, C}) H)
    (hBC : B ≠ C)
    (hXY : X ≠ Y ∧ Collinear ℝ {X, Y, B, C} ∧ Cospherical {X, Y, A, F, P}) :
    C = midpoint ℝ X Y := by
  have hab_neg : a * b < 0 := by
    have hmul : 0 < (a * (a - b)) * (b * (b - a)) := mul_pos h_angA h_angB
    have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab_ne)
    have heq : (a * (a - b)) * (b * (b - a)) = -(a * b) * (a - b) ^ 2 := by ring
    rw [heq] at hmul
    have hpos : 0 < -(a * b) := pos_of_mul_pos_left hmul hsq.le
    linarith only [hpos]
  have ha_ne : a ≠ 0 := by intro h; rw [h, zero_mul] at hab_neg; exact lt_irrefl 0 hab_neg
  have hb_ne : b ≠ 0 := by intro h; rw [h, mul_zero] at hab_neg; exact lt_irrefl 0 hab_neg
  have hPF_v_ne : inner ℝ (P - F) (rot90 u) ≠ 0 :=
    core_pb28_reflection F u hu a b c hb_ne hc_ne hab_neg h_angC B C H P hBF hCF hHF hP
  have hBC_eq : B - C = b • u + (-c) • rot90 u := by
    have h1 : B - C = (B - F) - (C - F) := by abel
    rw [h1, hBF, hCF]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  let s := affineSpan ℝ ({B, C} : Set ℝ²)
  let y' : ℝ := c + a * b / (2 * c)
  let O' : ℝ² := F + (a / 2) • u + y' • rot90 u
  have hO'F : O' - F = (a / 2) • u + y' • rot90 u := by
    ext i; simp only [O', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hO'C_orth : O' - C ∈ s.directionᗮ := by
    rw [mem_direction_pair_orth_iff, hBC_eq]
    have h1 : O' - C = (a / 2) • u + (y' - c) • rot90 u := by
      have : O' - C = (O' - F) - (C - F) := by abel
      rw [this, hO'F, hCF]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1, inner_lincomb hu]
    simp only [y']; field_simp; ring
  have hC_mem_s : C ∈ s := subset_affineSpan ℝ _ (by simp)
  have hrefl_O' : reflection s O' = -(O' - C) +ᵥ C := by
    have h1 : O' = (O' - C) +ᵥ C := by simp [vadd_eq_add]
    conv_lhs => rw [h1]
    exact EuclideanGeometry.reflection_orthogonal_vadd hC_mem_s hO'C_orth
  have hdist_O'P_eq_O'F : dist P O' ^ 2 = dist F O' ^ 2 := by
    have hdist : dist P O' = dist H (-(O' - C) +ᵥ C) := by
      rw [hP, ← hrefl_O']
      calc dist (reflection s H) O'
          = dist (reflection s (reflection s H)) (reflection s O') :=
            ((reflection s).dist_map (reflection s H) O').symm
        _ = dist H (reflection s O') := by rw [EuclideanGeometry.reflection_reflection]
    rw [hdist, dist_sq_onb u H (-(O' - C) +ᵥ C) hu, dist_sq_onb u F O' hu]
    have hsub1 : H - (-(O' - C) +ᵥ C) = (a / 2) • u + (-y') • rot90 u := by
      have h1 : H - (-(O' - C) +ᵥ C) = (H - F) + (O' - F) - (2 : ℝ) • (C - F) := by
        simp only [vadd_eq_add]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1, hHF, hCF, hO'F]
      have hv_eq : -(a * b) / c + y' - 2 * c = -y' := by simp only [y']; field_simp; ring
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (rot90 u i) * hv_eq
    have hsub2 : F - O' = (-(a / 2)) • u + (-y') • rot90 u := by
      rw [show F - O' = -(O' - F) by abel, hO'F]
      ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsub1, hsub2, inner_lincomb_u hu, inner_lincomb_v hu, inner_lincomb_u hu, inner_lincomb_v hu]
    ring
  obtain ⟨O₀, r, hr⟩ := hXY.2.2
  have hrX : dist X O₀ = r := hr X (by simp)
  have hrY : dist Y O₀ = r := hr Y (by simp)
  have hrA : dist A O₀ = r := hr A (by simp)
  have hrF : dist F O₀ = r := hr F (by simp)
  have hrP : dist P O₀ = r := hr P (by simp)
  let x₀ : ℝ := inner ℝ (O₀ - F) u
  let y₀ : ℝ := inner ℝ (O₀ - F) (rot90 u)
  have hAF_u : inner ℝ (A - F) u = a := by
    rw [hAF, show a • u = a • u + (0 : ℝ) • rot90 u by simp, inner_lincomb_u hu]
  have hAF_v : inner ℝ (A - F) (rot90 u) = 0 := by
    rw [hAF, show a • u = a • u + (0 : ℝ) • rot90 u by simp, inner_lincomb_v hu]
  have hx₀ : x₀ = a / 2 := by
    have hsq : dist A O₀ ^ 2 = dist F O₀ ^ 2 := by rw [hrA, hrF]
    rw [dist_sq_onb u A O₀ hu, dist_sq_onb u F O₀ hu] at hsq
    have h1 : inner ℝ (A - O₀) u = a - x₀ := by
      rw [show A - O₀ = (A - F) - (O₀ - F) by abel, inner_sub_left, hAF_u]
    have h2 : inner ℝ (A - O₀) (rot90 u) = -y₀ := by
      rw [show A - O₀ = (A - F) - (O₀ - F) by abel, inner_sub_left, hAF_v, zero_sub]
    have h3 : inner ℝ (F - O₀) u = -x₀ := by
      rw [show F - O₀ = -(O₀ - F) by abel, inner_neg_left]
    have h4 : inner ℝ (F - O₀) (rot90 u) = -y₀ := by
      rw [show F - O₀ = -(O₀ - F) by abel, inner_neg_left]
    rw [h1, h2, h3, h4] at hsq
    have h5 : a * (a - 2 * x₀) = 0 := by linear_combination hsq
    have h6 : a - 2 * x₀ = 0 := (mul_eq_zero.mp h5).resolve_left ha_ne
    linarith only [h6]
  have hy₀ : y₀ = y' := by
    let px : ℝ := inner ℝ (P - F) u
    let py : ℝ := inner ℝ (P - F) (rot90 u)
    have hO'F_u : inner ℝ (O' - F) u = a / 2 := by rw [hO'F, inner_lincomb_u hu]
    have hO'F_v : inner ℝ (O' - F) (rot90 u) = y' := by rw [hO'F, inner_lincomb_v hu]
    have hsq0 : dist P O₀ ^ 2 = dist F O₀ ^ 2 := by rw [hrP, hrF]
    rw [dist_sq_onb u P O₀ hu, dist_sq_onb u F O₀ hu] at hsq0
    rw [dist_sq_onb u P O' hu, dist_sq_onb u F O' hu] at hdist_O'P_eq_O'F
    have hp0u : inner ℝ (P - O₀) u = px - x₀ := by
      rw [show P - O₀ = (P - F) - (O₀ - F) by abel, inner_sub_left]
    have hp0v : inner ℝ (P - O₀) (rot90 u) = py - y₀ := by
      rw [show P - O₀ = (P - F) - (O₀ - F) by abel, inner_sub_left]
    have hf0u : inner ℝ (F - O₀) u = -x₀ := by
      rw [show F - O₀ = -(O₀ - F) by abel, inner_neg_left]
    have hf0v : inner ℝ (F - O₀) (rot90 u) = -y₀ := by
      rw [show F - O₀ = -(O₀ - F) by abel, inner_neg_left]
    have hp'u : inner ℝ (P - O') u = px - a / 2 := by
      rw [show P - O' = (P - F) - (O' - F) by abel, inner_sub_left, hO'F_u]
    have hp'v : inner ℝ (P - O') (rot90 u) = py - y' := by
      rw [show P - O' = (P - F) - (O' - F) by abel, inner_sub_left, hO'F_v]
    have hf'u : inner ℝ (F - O') u = -(a / 2) := by
      rw [show F - O' = -(O' - F) by abel, inner_neg_left, hO'F_u]
    have hf'v : inner ℝ (F - O') (rot90 u) = -y' := by
      rw [show F - O' = -(O' - F) by abel, inner_neg_left, hO'F_v]
    rw [hp0u, hp0v, hf0u, hf0v, hx₀] at hsq0
    rw [hp'u, hp'v, hf'u, hf'v] at hdist_O'P_eq_O'F
    have hmul : 2 * py * (y₀ - y') = 0 := by linear_combination hdist_O'P_eq_O'F - hsq0
    have hsub : y₀ - y' = 0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hPF_v_ne)
    linarith only [hsub]
  have hO₀_eq : O₀ = O' := by
    have h1 : O₀ - F = O' - F := by
      rw [decomp_onb u (O₀ - F) hu,
        show inner ℝ (O₀ - F) u = x₀ from rfl,
        show inner ℝ (O₀ - F) (rot90 u) = y₀ from rfl,
        hx₀, hy₀, hO'F]
    exact sub_left_inj.mp h1
  have hO₀C_orth : inner ℝ (B - C) (O₀ - C) = 0 := by
    rw [hO₀_eq]
    exact mem_direction_pair_orth_iff.mp hO'C_orth
  have hX_mem : X ∈ affineSpan ℝ {B, C} :=
    hXY.2.1.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBC
  have hY_mem : Y ∈ affineSpan ℝ {B, C} :=
    hXY.2.1.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBC
  obtain ⟨tx, htx⟩ := mem_line_iff_exists_smul.mp hX_mem
  obtain ⟨ty, hty⟩ := mem_line_iff_exists_smul.mp hY_mem
  have hXY_sq : dist X O₀ ^ 2 = dist Y O₀ ^ 2 := by rw [hrX, hrY]
  have hX_exp : dist X O₀ ^ 2 = tx ^ 2 * ‖B - C‖ ^ 2 + ‖O₀ - C‖ ^ 2 := by
    rw [dist_eq_norm, show X - O₀ = tx • (B - C) - (O₀ - C) by rw [← htx]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, RCLike.conj_to_real, hO₀C_orth]
    ring
  have hY_exp : dist Y O₀ ^ 2 = ty ^ 2 * ‖B - C‖ ^ 2 + ‖O₀ - C‖ ^ 2 := by
    rw [dist_eq_norm, show Y - O₀ = ty • (B - C) - (O₀ - C) by rw [← hty]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, RCLike.conj_to_real, hO₀C_orth]
    ring
  rw [hX_exp, hY_exp] at hXY_sq
  have hBC_sq_pos : 0 < ‖B - C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBC))
  have htx_ne_ty : tx ≠ ty := by
    intro h
    apply hXY.1
    have : X - C = Y - C := by rw [htx, hty, h]
    exact sub_left_inj.mp this
  have hsum_t : tx + ty = 0 := by
    have h1 : (tx - ty) * (tx + ty) * ‖B - C‖ ^ 2 = 0 := by linear_combination hXY_sq
    have h2 : (tx - ty) * (tx + ty) = 0 := (mul_eq_zero.mp h1).resolve_right hBC_sq_pos.ne'
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr htx_ne_ty)
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  have hadd : X + Y = (2 : ℝ) • C := by
    have h1 : (X - C) + (Y - C) = 0 := by
      rw [htx, hty, ← add_smul, hsum_t, zero_smul]
    ext i
    have hi := congr_arg (fun w : ℝ² => w i) h1
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith only [hi]
  rw [hadd, smul_smul]
  norm_num

theorem PBAdvanced028
    -- an acute-angled triangle ABC
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (h_acute : AcuteAngled ⟨![A, B, C], tri⟩)
    (H : ℝ²) (hH : H = Triangle.orthocenter ⟨![A, B, C], tri⟩) -- H is the orthocenter
    (F : ℝ²) (hF : F = altitudeFoot ⟨![A, B, C], tri⟩ 2) -- F is the foot from C
    -- P be the reflection of H across BC
    (P : ℝ²) (hP : P = reflection (affineSpan ℝ {B, C}) H)
    -- the circumcircle of triangle AFP intersects line BC at two distinct points X and Y
    (X Y : ℝ²) (hXY : X ≠ Y ∧ Collinear ℝ {X, Y, B, C} ∧ Cospherical {X, Y, A, F, P}) :
    C = midpoint ℝ X Y := by
  set T : Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
  have hAB : A ≠ B := tri.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hBC : B ≠ C := tri.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hCA : C ≠ A := tri.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hBA : B ≠ A := hAB.symm
  have hCB : C ≠ B := hBC.symm
  have hAC : A ≠ C := hCA.symm
  have hface2 : Set.range (T.faceOpposite 2).points = {A, B} := by
    rw [Simplex.range_faceOpposite_points]
    ext q
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
      · exact absurd rfl hi
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  have hF_mem_AB : F ∈ affineSpan ℝ {A, B} := by
    rw [hF, ← hface2]
    exact Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 2
  have hCF_orth_AB : inner ℝ (C - F) (B - A) = 0 := by
    have hmem : F ∈ T.altitude 2 := by rw [hF]; exact Simplex.altitudeFoot_mem_altitude T 2
    have h0 := inner_eq_zero_of_mem_altitude T hmem (j := 1) (k := 0) (by decide) (by decide)
    have h1 : inner ℝ (B - A) (F - C) = 0 := by simpa [T] using h0
    rw [show F - C = -(C - F) by abel, inner_neg_right, real_inner_comm] at h1
    linarith only [h1]
  have hC_notMem_AB : C ∉ affineSpan ℝ {A, B} := by
    have hnd := tri.notMem_affineSpan_diff 2 Set.univ
    have hset : (![A, B, C] : Fin 3 → ℝ²) '' (Set.univ \ {2}) = {A, B} := by
      ext q
      simp only [Set.mem_image, Set.mem_diff, Set.mem_univ, true_and, Set.mem_singleton_iff,
        Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · left; rfl
        · right; rfl
        · exact absurd rfl hi
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
    rw [hset] at hnd
    exact hnd
  have hCF_ne : C ≠ F := fun h => hC_notMem_AB (h ▸ hF_mem_AB)
  let u : ℝ² := (‖B - A‖)⁻¹ • (B - A)
  have hBA_norm_pos : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBA)
  have hu : inner ℝ u u = 1 := by
    simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hne : ‖B - A‖ ≠ 0 := hBA_norm_pos.ne'
    field_simp
  have hBA_u : B - A = ‖B - A‖ • u := by
    simp only [u, smul_smul]
    have hne : ‖B - A‖ ≠ 0 := hBA_norm_pos.ne'
    rw [mul_inv_cancel₀ hne, one_smul]
  have hAF_v : inner ℝ (A - F) (rot90 u) = 0 := by
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp hF_mem_AB
    have h1 : A - F = ((t - 1) * ‖B - A‖) • u := by
      have h2 : A - F = (t - 1) • (B - A) := by
        have h3 : A - F = (A - B) - (F - B) := by abel
        rw [h3, ht]
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      calc A - F = (t - 1) • (B - A) := h2
        _ = (t - 1) • (‖B - A‖ • u) := congr_arg ((t - 1) • ·) hBA_u
        _ = ((t - 1) * ‖B - A‖) • u := smul_smul _ _ _
    rw [h1, inner_smul_left, RCLike.conj_to_real, inner_u_rot90, mul_zero]
  have hBF_v : inner ℝ (B - F) (rot90 u) = 0 := by
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp hF_mem_AB
    have h1 : B - F = (t * ‖B - A‖) • u := by
      have h2 : B - F = t • (B - A) := by
        have h3 : B - F = -(F - B) := by abel
        rw [h3, ht]
        ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
      calc B - F = t • (B - A) := h2
        _ = t • (‖B - A‖ • u) := congr_arg (t • ·) hBA_u
        _ = (t * ‖B - A‖) • u := smul_smul _ _ _
    rw [h1, inner_smul_left, RCLike.conj_to_real, inner_u_rot90, mul_zero]
  have hCF_u : inner ℝ (C - F) u = 0 := by
    have h1 : inner ℝ (C - F) (‖B - A‖ • u) = 0 := by rw [← hBA_u]; exact hCF_orth_AB
    rw [inner_smul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left hBA_norm_pos.ne'
  set a : ℝ := inner ℝ (A - F) u
  set b : ℝ := inner ℝ (B - F) u
  set c : ℝ := inner ℝ (C - F) (rot90 u)
  have hAF : A - F = a • u := by
    have h := decomp_onb u (A - F) hu
    rw [hAF_v, zero_smul, add_zero] at h; exact h
  have hBF : B - F = b • u := by
    have h := decomp_onb u (B - F) hu
    rw [hBF_v, zero_smul, add_zero] at h; exact h
  have hCF : C - F = c • rot90 u := by
    have h := decomp_onb u (C - F) hu
    rw [hCF_u, zero_smul, zero_add] at h; exact h
  have hab_ne : a ≠ b := by
    intro h; apply hAB
    exact sub_left_inj.mp (by rw [hAF, hBF, h])
  have hc_ne : c ≠ 0 := by
    intro h; apply hCF_ne
    exact sub_eq_zero.mp (by rw [hCF, h, zero_smul])
  have h_angA : 0 < a * (a - b) := by
    have hlt := h_acute 1 0 2 (by decide) (by decide) (by decide)
    have hpos := inner_pos_of_angle_lt_pi_div_two hBA hCA (by simpa [T] using hlt)
    have h1 : B - A = (b - a) • u + (0 : ℝ) • rot90 u := by
      rw [show B - A = (B - F) - (A - F) by abel, hBF, hAF]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : C - A = (-a) • u + c • rot90 u := by
      rw [show C - A = (C - F) - (A - F) by abel, hCF, hAF]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1, h2, inner_lincomb hu] at hpos
    have heq : (b - a) * (-a) + 0 * c = a * (a - b) := by ring
    linarith only [hpos, heq]
  have h_angB : 0 < b * (b - a) := by
    have hlt := h_acute 0 1 2 (by decide) (by decide) (by decide)
    have hpos := inner_pos_of_angle_lt_pi_div_two hAB hCB (by simpa [T] using hlt)
    have h1 : A - B = (a - b) • u + (0 : ℝ) • rot90 u := by
      rw [show A - B = (A - F) - (B - F) by abel, hAF, hBF]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : C - B = (-b) • u + c • rot90 u := by
      rw [show C - B = (C - F) - (B - F) by abel, hCF, hBF]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1, h2, inner_lincomb hu] at hpos
    have heq : (a - b) * (-b) + 0 * c = b * (b - a) := by ring
    linarith only [hpos, heq]
  have h_angC : 0 < a * b + c ^ 2 := by
    have hlt := h_acute 0 2 1 (by decide) (by decide) (by decide)
    have hpos := inner_pos_of_angle_lt_pi_div_two hAC hBC (by simpa [T] using hlt)
    have h1 : A - C = a • u + (-c) • rot90 u := by
      rw [show A - C = (A - F) - (C - F) by abel, hAF, hCF]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : B - C = b • u + (-c) • rot90 u := by
      rw [show B - C = (B - F) - (C - F) by abel, hBF, hCF]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1, h2, inner_lincomb hu] at hpos
    have heq : a * b + (-c) * (-c) = a * b + c ^ 2 := by ring
    linarith only [hpos, heq]
  have hHF_u : inner ℝ (H - F) u = 0 := by
    have hmem : H ∈ T.altitude 2 := by rw [hH]; exact Triangle.orthocenter_mem_altitude T
    have h0 := inner_eq_zero_of_mem_altitude T hmem (j := 1) (k := 0) (by decide) (by decide)
    have h1 : inner ℝ (B - A) (H - C) = 0 := by simpa [T] using h0
    have h2 : inner ℝ (H - F) (B - A) = 0 := by
      have hCF' : inner ℝ (B - A) (C - F) = 0 := by rw [real_inner_comm]; exact hCF_orth_AB
      rw [show H - C = (H - F) - (C - F) by abel, inner_sub_right, hCF', sub_zero,
        real_inner_comm] at h1
      exact h1
    rw [hBA_u, inner_smul_right] at h2
    exact (mul_eq_zero.mp h2).resolve_left hBA_norm_pos.ne'
  have hHF : H - F = (-(a * b) / c) • rot90 u := by
    set hh : ℝ := inner ℝ (H - F) (rot90 u)
    have hHF0 : H - F = hh • rot90 u := by
      have h := decomp_onb u (H - F) hu
      rw [hHF_u, zero_smul, zero_add] at h; exact h
    have hmem : H ∈ T.altitude 0 := by rw [hH]; exact Triangle.orthocenter_mem_altitude T
    have h0 := inner_eq_zero_of_mem_altitude T hmem (j := 1) (k := 2) (by decide) (by decide)
    have h1 : inner ℝ (B - C) (H - A) = 0 := by simpa [T] using h0
    have hBC' : B - C = b • u + (-c) • rot90 u := by
      rw [show B - C = (B - F) - (C - F) by abel, hBF, hCF]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hHA' : H - A = (-a) • u + hh • rot90 u := by
      rw [show H - A = (H - F) - (A - F) by abel, hHF0, hAF]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hBC', hHA', inner_lincomb hu] at h1
    have hhh : hh = -(a * b) / c := by rw [eq_div_iff hc_ne]; linear_combination -h1
    rw [hHF0, hhh]
  exact core_pb28 F u hu a b c hab_ne hc_ne h_angA h_angB h_angC A B C H P X Y
    hAF hBF hCF hHF hP hBC hXY
