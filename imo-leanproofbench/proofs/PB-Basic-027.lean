import Mathlib

/-
Given an acute triangle $ABC$, let $D$ and $E$ be the feet of
the altitudes from $B$ to $AC$ and $C$ to $AB$, respectively.
Let $E_{1}$ and $E_{2}$ be the reflections of $E$ with respect
to $AC$ and $BC$, respectively. If $X$ (not equal to $C$) is an
intersection point of the circumcircle of $\triangle CE_{1}E_{2}$
and $AC$, and $O$ is the circumcenter of $\triangle CE_{1}E_{2}$,
prove that $XO$ is perpendicular to $DE$.
-/
open Real Affine Simplex EuclideanGeometry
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

private lemma inner_lincomb {u : ℝ²} (hu : inner ℝ u u = 1) (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (x₁ • u + y₁ • rot90 u) (x₂ • u + y₂ • rot90 u) = x₁ * x₂ + y₁ * y₂ := by
  have hvv := inner_rot90_self u hu
  have huv := inner_u_rot90 u
  have hvu : inner ℝ (rot90 u) u = 0 := by rw [real_inner_comm]; exact huv
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hu, hvv, huv, hvu]
  ring

private lemma dist_sq_lincomb {u : ℝ²} (hu : inner ℝ u u = 1) {P Q : ℝ²} {x y : ℝ}
    (h : P - Q = x • u + y • rot90 u) : dist P Q ^ 2 = x ^ 2 + y ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, h, inner_lincomb hu]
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

private lemma isOrtho_affineSpan_pair_of_inner_eq_zero {P Q R S : ℝ²}
    (h : inner ℝ (P - Q) (R - S) = 0) :
    (affineSpan ℝ {P, Q}).direction ⟂ (affineSpan ℝ {R, S}).direction := by
  rw [Submodule.isOrtho_iff_le, direction_affineSpan, direction_affineSpan,
    vectorSpan_pair, vectorSpan_pair, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_orthogonal]
  intro z hz
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨t, rfl⟩ := hz
  rw [vsub_eq_sub, vsub_eq_sub, inner_smul_left, RCLike.conj_to_real, real_inner_comm, h, mul_zero]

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

private lemma eq_of_sq_eq_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  have hfac : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith only [h1]
  · linarith only [h2, hx, hy]

private lemma eq_of_equidistant_triangle {P Q R O₁ O₂ : ℝ²}
    (tri : AffineIndependent ℝ ![P, Q, R])
    (hQ₁ : dist Q O₁ = dist P O₁) (hR₁ : dist R O₁ = dist P O₁)
    (hQ₂ : dist Q O₂ = dist P O₂) (hR₂ : dist R O₂ = dist P O₂) :
    O₁ = O₂ := by
  by_contra hne
  set w : ℝ² := O₁ - O₂
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set uw : ℝ² := ‖w‖⁻¹ • w
  have huw : inner ℝ uw uw = 1 := by
    simp only [uw, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    have h := hw_pos.ne'
    field_simp
  have horth : ∀ Z : ℝ², dist Z O₁ = dist P O₁ → dist Z O₂ = dist P O₂ →
      inner ℝ (Z - P) w = 0 := by
    intro Z h1 h2
    have hs1 : dist Z O₁ ^ 2 = dist P O₁ ^ 2 := by rw [h1]
    have hs2 : dist Z O₂ ^ 2 = dist P O₂ ^ 2 := by rw [h2]
    rw [dist_eq_norm, dist_eq_norm,
      show Z - O₁ = (Z - P) - (O₁ - P) by abel, norm_sub_sq_real] at hs1
    rw [dist_eq_norm, dist_eq_norm,
      show Z - O₂ = (Z - P) - (O₂ - P) by abel, norm_sub_sq_real] at hs2
    have hP1 : ‖P - O₁‖ ^ 2 = ‖O₁ - P‖ ^ 2 := by rw [norm_sub_rev]
    have hP2 : ‖P - O₂‖ ^ 2 = ‖O₂ - P‖ ^ 2 := by rw [norm_sub_rev]
    rw [hP1] at hs1
    rw [hP2] at hs2
    have hsub : inner ℝ (Z - P) (O₁ - P) - inner ℝ (Z - P) (O₂ - P) = 0 := by
      linarith only [hs1, hs2]
    rw [← inner_sub_right, sub_sub_sub_cancel_right] at hsub
    exact hsub
  have hQw : inner ℝ (Q - P) uw = 0 := by
    simp only [uw, inner_smul_right, horth Q hQ₁ hQ₂, mul_zero]
  have hRw : inner ℝ (R - P) uw = 0 := by
    simp only [uw, inner_smul_right, horth R hR₁ hR₂, mul_zero]
  have hQ_eq : Q - P = (inner ℝ (Q - P) (rot90 uw)) • rot90 uw := by
    have h := decomp_onb uw (Q - P) huw
    rw [hQw, zero_smul, zero_add] at h; exact h
  have hR_eq : R - P = (inner ℝ (R - P) (rot90 uw)) • rot90 uw := by
    have h := decomp_onb uw (R - P) huw
    rw [hRw, zero_smul, zero_add] at h; exact h
  set s₁ : ℝ := inner ℝ (Q - P) (rot90 uw)
  set s₂ : ℝ := inner ℝ (R - P) (rot90 uw)
  have hs₁ : s₁ ≠ 0 := by
    intro h
    have hQP : Q = P := sub_eq_zero.mp (by rw [hQ_eq, h, zero_smul])
    exact tri.injective.ne (by decide : (1 : Fin 3) ≠ 0) hQP
  have hR_mem : R ∈ affineSpan ℝ {Q, P} := by
    rw [mem_line_iff_exists_smul]
    refine ⟨s₂ / s₁, ?_⟩
    rw [hR_eq, hQ_eq, smul_smul, div_mul_cancel₀ _ hs₁]
  have hnd := tri.notMem_affineSpan_diff 2 Set.univ
  have hset : (![P, Q, R] : Fin 3 → ℝ²) '' (Set.univ \ {2}) = {Q, P} := by
    ext z
    simp only [Set.mem_image, Set.mem_diff, Set.mem_univ, true_and, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · right; rfl
      · left; rfl
      · exact absurd rfl hi
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
  rw [hset] at hnd
  exact hnd hR_mem

private lemma reflection_foot_formula
    (E u : ℝ²) (hu : inner ℝ u u = 1) (k c : ℝ) (hc : c ≠ 0)
    (K C : ℝ²) (hKE : K - E = k • u) (hCE : C - E = c • rot90 u) :
    reflection (affineSpan ℝ {K, C}) E - C =
      (2 * k * c ^ 2 / (k ^ 2 + c ^ 2)) • u +
      (c * (k ^ 2 - c ^ 2) / (k ^ 2 + c ^ 2)) • rot90 u := by
  have hkc2 : k ^ 2 + c ^ 2 ≠ 0 := (by positivity : 0 < k ^ 2 + c ^ 2).ne'
  have hKC : K - C = k • u + (-c) • rot90 u := by
    have h1 : K - C = (K - E) - (C - E) := by abel
    rw [h1, hKE, hCE]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  let s := affineSpan ℝ ({K, C} : Set ℝ²)
  let n : ℝ² := c • u + k • rot90 u
  have hn_orth : n ∈ s.directionᗮ := by
    rw [mem_direction_pair_orth_iff, hKC, inner_lincomb hu]; ring
  let α : ℝ := -(k * c) / (k ^ 2 + c ^ 2)
  let β : ℝ := c ^ 2 / (k ^ 2 + c ^ 2)
  let Q : ℝ² := C + β • (K - C)
  have hQ_mem : Q ∈ s := by
    rw [mem_line_iff_exists_smul]; exact ⟨β, by simp [Q]⟩
  have hE_decomp : E = (α • n) +ᵥ Q := by
    rw [vadd_eq_add]
    have hdiff : E - Q = α • n := by
      have h1 : E - Q = -(C - E) - β • (K - C) := by simp [Q]; abel
      rw [h1, hCE, hKC]
      have hu_c : -(β * k) = α * c := by simp only [α, β]; field_simp
      have hv_c : -c - β * (-c) = α * k := by simp only [α, β]; field_simp; ring
      ext i
      simp only [n, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (u i) * hu_c + (rot90 u i) * hv_c
    calc E = (E - Q) + Q := by abel
      _ = α • n + Q := by rw [hdiff]
  have hrefl : reflection s E = E - (2 * α) • n := by
    have h := EuclideanGeometry.reflection_orthogonal_vadd hQ_mem (Submodule.smul_mem _ α hn_orth)
    rw [← hE_decomp] at h
    rw [h, vadd_eq_add]
    have hQ_eq : Q = E - α • n := by rw [hE_decomp, vadd_eq_add]; abel
    rw [hQ_eq]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsub : reflection s E - C = -(C - E) - (2 * α) • n := by rw [hrefl]; abel
  rw [hsub, hCE]
  have hu_c : -(2 * α * c) = 2 * k * c ^ 2 / (k ^ 2 + c ^ 2) := by simp only [α]; field_simp
  have hv_c : -c - 2 * α * k = c * (k ^ 2 - c ^ 2) / (k ^ 2 + c ^ 2) := by
    simp only [α]; field_simp; ring
  ext i
  simp only [n, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (u i) * hu_c + (rot90 u i) * hv_c

private lemma core_pb27_DE
    (E u : ℝ²) (hu : inner ℝ u u = 1)
    (a b c : ℝ) (hc_ne : c ≠ 0)
    (A B C D : ℝ²)
    (hAE : A - E = a • u) (hBE : B - E = b • u) (hCE : C - E = c • rot90 u)
    (hD_mem : D ∈ affineSpan ℝ {A, C}) (hD_orth : inner ℝ (A - C) (D - B) = 0) :
    D - E =
      (a * (a * b + c ^ 2) / (a ^ 2 + c ^ 2)) • u +
      (a * c * (a - b) / (a ^ 2 + c ^ 2)) • rot90 u := by
  have ha2c2_ne : a ^ 2 + c ^ 2 ≠ 0 := (by positivity : 0 < a ^ 2 + c ^ 2).ne'
  have hAC : A - C = a • u + (-c) • rot90 u := by
    have h1 : A - C = (A - E) - (C - E) := by abel
    rw [h1, hAE, hCE]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hBC : B - C = b • u + (-c) • rot90 u := by
    have h1 : B - C = (B - E) - (C - E) := by abel
    rw [h1, hBE, hCE]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨sD, hsD⟩ := mem_line_iff_exists_smul.mp hD_mem
  have hDB : D - B = (sD * a - b) • u + (-sD * c + c) • rot90 u := by
    have h1 : D - B = (D - C) - (B - C) := by abel
    rw [h1, hsD, hAC, hBC]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hAC, hDB, inner_lincomb hu] at hD_orth
  have hsD_val : sD = (a * b + c ^ 2) / (a ^ 2 + c ^ 2) := by
    rw [eq_div_iff ha2c2_ne]; linear_combination hD_orth
  have h1 : D - E = (C - E) + sD • (A - C) := by rw [← hsD]; abel
  rw [h1, hCE, hAC, hsD_val]
  have hu_c : (a * b + c ^ 2) / (a ^ 2 + c ^ 2) * a = a * (a * b + c ^ 2) / (a ^ 2 + c ^ 2) := by
    ring
  have hv_c : c + (a * b + c ^ 2) / (a ^ 2 + c ^ 2) * (-c) = a * c * (a - b) / (a ^ 2 + c ^ 2) := by
    field_simp; ring
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (u i) * hu_c + (rot90 u i) * hv_c

private lemma core_pb27_dist_O'
    (u : ℝ²) (hu : inner ℝ u u = 1) (k m c : ℝ)
    (hc_ne : c ≠ 0) (hkmc_ne : k * m + c ^ 2 ≠ 0)
    (C K' O' : ℝ²)
    (hK'C : K' - C =
      (2 * k * c ^ 2 / (k ^ 2 + c ^ 2)) • u +
      (c * (k ^ 2 - c ^ 2) / (k ^ 2 + c ^ 2)) • rot90 u)
    (hO'C : O' - C =
      (c ^ 2 * (k + m) / (2 * (k * m + c ^ 2))) • u +
      (c * (k * m - c ^ 2) / (2 * (k * m + c ^ 2))) • rot90 u) :
    dist K' O' = dist C O' := by
  have hk2c2_ne : k ^ 2 + c ^ 2 ≠ 0 := (by positivity : 0 < k ^ 2 + c ^ 2).ne'
  have hCO' : C - O' =
      (-(c ^ 2 * (k + m) / (2 * (k * m + c ^ 2)))) • u +
      (-(c * (k * m - c ^ 2) / (2 * (k * m + c ^ 2)))) • rot90 u := by
    rw [show C - O' = -(O' - C) by abel, hO'C]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hK'O' : K' - O' =
      (2 * k * c ^ 2 / (k ^ 2 + c ^ 2) - c ^ 2 * (k + m) / (2 * (k * m + c ^ 2))) • u +
      (c * (k ^ 2 - c ^ 2) / (k ^ 2 + c ^ 2) - c * (k * m - c ^ 2) / (2 * (k * m + c ^ 2))) • rot90 u := by
    rw [show K' - O' = (K' - C) - (O' - C) by abel, hK'C, hO'C]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsq : dist K' O' ^ 2 = dist C O' ^ 2 := by
    rw [dist_sq_lincomb hu hK'O', dist_sq_lincomb hu hCO']
    field_simp
    ring
  exact eq_of_sq_eq_sq_of_nonneg dist_nonneg dist_nonneg hsq

private lemma core_pb27
    (E u : ℝ²) (hu : inner ℝ u u = 1)
    (a b c : ℝ) (hc_ne : c ≠ 0) (habc_pos : 0 < a * b + c ^ 2)
    (A B C D E₁ E₂ X O : ℝ²)
    (hAC_ne : A ≠ C)
    (hAE : A - E = a • u) (hBE : B - E = b • u) (hCE : C - E = c • rot90 u)
    (hD_mem : D ∈ affineSpan ℝ {A, C}) (hD_orth : inner ℝ (A - C) (D - B) = 0)
    (hE₁ : E₁ = reflection (affineSpan ℝ {A, C}) E)
    (hE₂ : E₂ = reflection (affineSpan ℝ {B, C}) E)
    (hXC : X ≠ C) (hcos : Cospherical {X, C, E₁, E₂}) (hcol : Collinear ℝ {X, A, C})
    (tri2 : AffineIndependent ℝ ![C, E₁, E₂])
    (hO : O = circumcenter ⟨![C, E₁, E₂], tri2⟩) :
    (affineSpan ℝ {X, O}).direction ⟂ (affineSpan ℝ {D, E}).direction := by
  have ha2c2_ne : a ^ 2 + c ^ 2 ≠ 0 := (by positivity : 0 < a ^ 2 + c ^ 2).ne'
  have habc_ne : a * b + c ^ 2 ≠ 0 := habc_pos.ne'
  have hAC : A - C = a • u + (-c) • rot90 u := by
    have h1 : A - C = (A - E) - (C - E) := by abel
    rw [h1, hAE, hCE]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hDE := core_pb27_DE E u hu a b c hc_ne A B C D hAE hBE hCE hD_mem hD_orth
  have hE₁C : E₁ - C =
      (2 * a * c ^ 2 / (a ^ 2 + c ^ 2)) • u +
      (c * (a ^ 2 - c ^ 2) / (a ^ 2 + c ^ 2)) • rot90 u := by
    rw [hE₁]; exact reflection_foot_formula E u hu a c hc_ne A C hAE hCE
  have hE₂C : E₂ - C =
      (2 * b * c ^ 2 / (b ^ 2 + c ^ 2)) • u +
      (c * (b ^ 2 - c ^ 2) / (b ^ 2 + c ^ 2)) • rot90 u := by
    rw [hE₂]; exact reflection_foot_formula E u hu b c hc_ne B C hBE hCE
  let ox : ℝ := c ^ 2 * (a + b) / (2 * (a * b + c ^ 2))
  let oy : ℝ := c * (a * b - c ^ 2) / (2 * (a * b + c ^ 2))
  let O' : ℝ² := C + ox • u + oy • rot90 u
  have hO'C : O' - C = ox • u + oy • rot90 u := by
    ext i; simp only [O', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hCO' : C - O' = (-ox) • u + (-oy) • rot90 u := by
    rw [show C - O' = -(O' - C) by abel, hO'C]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdist_E₁_O' : dist E₁ O' = dist C O' :=
    core_pb27_dist_O' u hu a b c hc_ne habc_ne C E₁ O' hE₁C hO'C
  have hdist_E₂_O' : dist E₂ O' = dist C O' := by
    have hO'C' : O' - C =
        (c ^ 2 * (b + a) / (2 * (b * a + c ^ 2))) • u +
        (c * (b * a - c ^ 2) / (2 * (b * a + c ^ 2))) • rot90 u := by
      rw [hO'C]; simp only [ox, oy]; rw [add_comm a b, mul_comm a b]
    exact core_pb27_dist_O' u hu b a c hc_ne (by rw [mul_comm]; exact habc_ne) C E₂ O'
      hE₂C hO'C'
  have hO_eq : O = O' := by
    set T2 : Triangle ℝ ℝ² := ⟨![C, E₁, E₂], tri2⟩
    have hC0 : dist C O = T2.circumradius := by
      simpa [T2, hO] using T2.dist_circumcenter_eq_circumradius 0
    have hE10 : dist E₁ O = T2.circumradius := by
      simpa [T2, hO] using T2.dist_circumcenter_eq_circumradius 1
    have hE20 : dist E₂ O = T2.circumradius := by
      simpa [T2, hO] using T2.dist_circumcenter_eq_circumradius 2
    exact eq_of_equidistant_triangle tri2 (hE10.trans hC0.symm) (hE20.trans hC0.symm)
      hdist_E₁_O' hdist_E₂_O'
  have hdist_X_O' : dist X O' = dist C O' := by
    obtain ⟨O₁, r₁, hr₁⟩ := hcos
    have hX1 : dist X O₁ = r₁ := hr₁ X (by simp)
    have hC1 : dist C O₁ = r₁ := hr₁ C (by simp)
    have hE11 : dist E₁ O₁ = r₁ := hr₁ E₁ (by simp)
    have hE21 : dist E₂ O₁ = r₁ := hr₁ E₂ (by simp)
    have hO₁_eq : O₁ = O' :=
      eq_of_equidistant_triangle tri2 (hE11.trans hC1.symm) (hE21.trans hC1.symm)
        hdist_E₁_O' hdist_E₂_O'
    rw [← hO₁_eq, hX1, hC1]
  have hX_mem : X ∈ affineSpan ℝ {A, C} :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAC_ne
  obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp hX_mem
  have ht_ne : t ≠ 0 := by
    intro h; apply hXC
    exact sub_eq_zero.mp (by rw [ht, h, zero_smul])
  have ht_val : t = c ^ 2 / (a * b + c ^ 2) := by
    have hsq : dist X O' ^ 2 = dist C O' ^ 2 := by rw [hdist_X_O']
    have hXO' : X - O' = (t * a - ox) • u + (-t * c - oy) • rot90 u := by
      rw [show X - O' = (X - C) - (O' - C) by abel, ht, hAC, hO'C]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [dist_sq_lincomb hu hXO', dist_sq_lincomb hu hCO'] at hsq
    have hlin : t * (t * (a ^ 2 + c ^ 2) - 2 * (a * ox - c * oy)) = 0 := by
      linear_combination hsq
    have hzero : t * (a ^ 2 + c ^ 2) - 2 * (a * ox - c * oy) = 0 :=
      (mul_eq_zero.mp hlin).resolve_left ht_ne
    have hdot : 2 * (a * ox - c * oy) = c ^ 2 * (a ^ 2 + c ^ 2) / (a * b + c ^ 2) := by
      simp only [ox, oy]; field_simp; ring
    rw [hdot] at hzero
    have h1 : t * (a ^ 2 + c ^ 2) = c ^ 2 / (a * b + c ^ 2) * (a ^ 2 + c ^ 2) := by
      have h2 : c ^ 2 * (a ^ 2 + c ^ 2) / (a * b + c ^ 2) =
          c ^ 2 / (a * b + c ^ 2) * (a ^ 2 + c ^ 2) := by ring
      linarith only [hzero, h2]
    exact mul_right_cancel₀ ha2c2_ne h1
  have hXO : X - O =
      (c ^ 2 * (a - b) / (2 * (a * b + c ^ 2))) • u + (-c / 2) • rot90 u := by
    rw [hO_eq, show X - O' = (X - C) - (O' - C) by abel, ht, ht_val, hAC, hO'C]
    have hu_c : c ^ 2 / (a * b + c ^ 2) * a - ox = c ^ 2 * (a - b) / (2 * (a * b + c ^ 2)) := by
      simp only [ox]; field_simp; ring
    have hv_c : c ^ 2 / (a * b + c ^ 2) * (-c) - oy = -c / 2 := by
      simp only [oy]; field_simp; ring
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u i) * hu_c + (rot90 u i) * hv_c
  have horth : inner ℝ (X - O) (D - E) = 0 := by
    rw [hXO, hDE, inner_lincomb hu]
    field_simp
    ring
  exact isOrtho_affineSpan_pair_of_inner_eq_zero horth

theorem PBBasic027
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (acute : AcuteAngled ⟨![A, B, C], tri⟩) :
    let D := altitudeFoot ⟨![A, B, C], tri⟩ 1
    let E := altitudeFoot ⟨![A, B, C], tri⟩ 2
    let E₁ := reflection (affineSpan ℝ {A, C}) E
    let E₂ := reflection (affineSpan ℝ {B, C}) E
    ∀ X : ℝ², X ≠ C → Cospherical {X, C, E₁, E₂} → Collinear ℝ {X, A, C} →
    ∀ (tri2 : AffineIndependent ℝ ![C, E₁, E₂]),
    let O := circumcenter ⟨![C, E₁, E₂], tri2⟩
    (affineSpan ℝ {X, O}).direction ⟂ (affineSpan ℝ {D, E}).direction := by
  intro D E E₁ E₂ X hXC hcos hcol tri2 O
  set T : Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
  have hAB : A ≠ B := tri.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hBC : B ≠ C := tri.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hCA : C ≠ A := tri.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hBA : B ≠ A := hAB.symm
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
  have hface1 : Set.range (T.faceOpposite 1).points = {A, C} := by
    rw [Simplex.range_faceOpposite_points]
    ext q
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · left; rfl
      · exact absurd rfl hi
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  have hE_mem_AB : E ∈ affineSpan ℝ {A, B} := by
    rw [show E = T.altitudeFoot 2 from rfl, ← hface2]
    exact Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 2
  have hD_mem_AC : D ∈ affineSpan ℝ {A, C} := by
    rw [show D = T.altitudeFoot 1 from rfl, ← hface1]
    exact Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 1
  have hCE_orth_AB : inner ℝ (C - E) (B - A) = 0 := by
    have hmem : E ∈ T.altitude 2 := Simplex.altitudeFoot_mem_altitude T 2
    have h0 := inner_eq_zero_of_mem_altitude T hmem (j := 1) (k := 0) (by decide) (by decide)
    have h1 : inner ℝ (B - A) (E - C) = 0 := by simpa [T] using h0
    rw [show E - C = -(C - E) by abel, inner_neg_right, real_inner_comm] at h1
    linarith only [h1]
  have hD_orth : inner ℝ (A - C) (D - B) = 0 := by
    have hmem : D ∈ T.altitude 1 := Simplex.altitudeFoot_mem_altitude T 1
    have h0 := inner_eq_zero_of_mem_altitude T hmem (j := 0) (k := 2) (by decide) (by decide)
    simpa [T] using h0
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
  have hCE_ne : C ≠ E := fun h => hC_notMem_AB (h ▸ hE_mem_AB)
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
  have hAE_v : inner ℝ (A - E) (rot90 u) = 0 := by
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp hE_mem_AB
    have h1 : A - E = ((t - 1) * ‖B - A‖) • u := by
      have h2 : A - E = (t - 1) • (B - A) := by
        have h3 : A - E = (A - B) - (E - B) := by abel
        rw [h3, ht]
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      calc A - E = (t - 1) • (B - A) := h2
        _ = (t - 1) • (‖B - A‖ • u) := congr_arg ((t - 1) • ·) hBA_u
        _ = ((t - 1) * ‖B - A‖) • u := smul_smul _ _ _
    rw [h1, inner_smul_left, RCLike.conj_to_real, inner_u_rot90, mul_zero]
  have hBE_v : inner ℝ (B - E) (rot90 u) = 0 := by
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp hE_mem_AB
    have h1 : B - E = (t * ‖B - A‖) • u := by
      have h2 : B - E = t • (B - A) := by
        have h3 : B - E = -(E - B) := by abel
        rw [h3, ht]
        ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
      calc B - E = t • (B - A) := h2
        _ = t • (‖B - A‖ • u) := congr_arg (t • ·) hBA_u
        _ = (t * ‖B - A‖) • u := smul_smul _ _ _
    rw [h1, inner_smul_left, RCLike.conj_to_real, inner_u_rot90, mul_zero]
  have hCE_u : inner ℝ (C - E) u = 0 := by
    have h1 : inner ℝ (C - E) (‖B - A‖ • u) = 0 := by rw [← hBA_u]; exact hCE_orth_AB
    rw [inner_smul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left hBA_norm_pos.ne'
  set a : ℝ := inner ℝ (A - E) u
  set b : ℝ := inner ℝ (B - E) u
  set c : ℝ := inner ℝ (C - E) (rot90 u)
  have hAE : A - E = a • u := by
    have h := decomp_onb u (A - E) hu
    rw [hAE_v, zero_smul, add_zero] at h; exact h
  have hBE : B - E = b • u := by
    have h := decomp_onb u (B - E) hu
    rw [hBE_v, zero_smul, add_zero] at h; exact h
  have hCE : C - E = c • rot90 u := by
    have h := decomp_onb u (C - E) hu
    rw [hCE_u, zero_smul, zero_add] at h; exact h
  have hc_ne : c ≠ 0 := by
    intro h; apply hCE_ne
    exact sub_eq_zero.mp (by rw [hCE, h, zero_smul])
  have h_angC : 0 < a * b + c ^ 2 := by
    have hlt := acute 0 2 1 (by decide) (by decide) (by decide)
    have hpos := inner_pos_of_angle_lt_pi_div_two hAC hBC (by simpa [T] using hlt)
    have h1 : A - C = a • u + (-c) • rot90 u := by
      rw [show A - C = (A - E) - (C - E) by abel, hAE, hCE]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : B - C = b • u + (-c) • rot90 u := by
      rw [show B - C = (B - E) - (C - E) by abel, hBE, hCE]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1, h2, inner_lincomb hu] at hpos
    have heq : a * b + (-c) * (-c) = a * b + c ^ 2 := by ring
    linarith only [hpos, heq]
  exact core_pb27 E u hu a b c hc_ne h_angC A B C D E₁ E₂ X O
    hAC hAE hBE hCE hD_mem_AC hD_orth rfl rfl hXC hcos hcol tri2 rfl
