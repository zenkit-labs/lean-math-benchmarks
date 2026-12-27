import Mathlib

/-
Consider an acute triangle $ABC$ that is not isosceles. Let $H_0$, $E$, and $F$ be the feet of the perpendiculars dropped from vertices $A$, $B$, and $C$ to their opposite sides, respectively. Let $D$ be the point where the incircle of $\triangle ABC$ is tangent to side $ BC $. Denote the incenter and circumcenter of $\triangle ABC$ as $I$ and $O$, respectively. Let $K$ be the intersection of line $IO$ and line $BC$. Let $Q$ be the point where the ray $IH_0$ intersects the circumcircle of $\triangle ABC$ again. Let $X$ be the point where the line $ QD $ intersects the circumcircle of $\triangle ABC$ at a point other than $Q$.
Let $Y$ be the point where the circle that touches rays $AB$, $AC$, and is also externally tangent to the circumcircle of $\triangle ABC$, touches the circumcircle of $ \triangle ABC$. Prove that if segment $EF$ is tangent to the incircle of $ \triangle ABC$, then $X$, $Y$, and $K$ are collinear.
-/
open Affine.Simplex EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The set of points forming the ray $\overrightarrow{p₁ p₂}$. -/
def ray (p₁ p₂ : ℝ²) : Set ℝ² :=
  { AffineMap.lineMap p₁ p₂ t | (t : ℝ) (_ : t ≥ 0) }

private def rot90 (u : ℝ²) : ℝ² := WithLp.toLp 2 ![-u 1, u 0]

private lemma inner_r2 (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inner_u_rot90 (u : ℝ²) : inner ℝ u (rot90 u) = 0 := by
  rw [inner_r2]
  change u 0 * (-u 1) + u 1 * u 0 = 0
  ring

private lemma inner_onb_rot {u : ℝ²} (hu : inner ℝ u u = 1) (w₁ w₂ : ℝ²) :
    inner ℝ w₁ w₂ =
      inner ℝ w₁ u * inner ℝ w₂ u + inner ℝ w₁ (rot90 u) * inner ℝ w₂ (rot90 u) := by
  rw [inner_r2] at hu
  rw [inner_r2, inner_r2, inner_r2, inner_r2, inner_r2]
  change w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1 =
    (w₁ 0 * u 0 + w₁ 1 * u 1) * (w₂ 0 * u 0 + w₂ 1 * u 1) +
    (w₁ 0 * (-u 1) + w₁ 1 * u 0) * (w₂ 0 * (-u 1) + w₂ 1 * u 0)
  linear_combination -(w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) * hu

private lemma decomp_onb_rot {u : ℝ²} (hu : inner ℝ u u = 1) (w : ℝ²) :
    w = inner ℝ w u • u + inner ℝ w (rot90 u) • rot90 u := by
  rw [inner_r2] at hu
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2]
    change w 0 = (w 0 * u 0 + w 1 * u 1) * u 0 + (w 0 * (-u 1) + w 1 * u 0) * (-u 1)
    linear_combination -(w 0) * hu
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2]
    change w 1 = (w 0 * u 0 + w 1 * u 1) * u 1 + (w 0 * (-u 1) + w 1 * u 0) * u 0
    linear_combination -(w 1) * hu

private lemma inner_onb2 {u v : ℝ²} (hu : inner ℝ u u = 1)
    (hv : v = rot90 u ∨ v = -rot90 u) (w₁ w₂ : ℝ²) :
    inner ℝ w₁ w₂ = inner ℝ w₁ u * inner ℝ w₂ u + inner ℝ w₁ v * inner ℝ w₂ v := by
  rcases hv with rfl | rfl
  · exact inner_onb_rot hu w₁ w₂
  · rw [inner_onb_rot hu w₁ w₂, inner_neg_right, inner_neg_right]; ring

private lemma decomp_onb2 {u v : ℝ²} (hu : inner ℝ u u = 1)
    (hv : v = rot90 u ∨ v = -rot90 u) (w : ℝ²) :
    w = inner ℝ w u • u + inner ℝ w v • v := by
  rcases hv with rfl | rfl
  · exact decomp_onb_rot hu w
  · rw [inner_neg_right, neg_smul, smul_neg, neg_neg]
    exact decomp_onb_rot hu w

private lemma inner_sub_eq (O u P Q : ℝ²) :
    inner ℝ (P - Q) u = inner ℝ (P - O) u - inner ℝ (Q - O) u := by
  rw [← inner_sub_left]; congr 1; abel

private lemma inner_coords2 {u v : ℝ²} (hu : inner ℝ u u = 1)
    (hv : v = rot90 u ∨ v = -rot90 u) (O P Q R S : ℝ²) :
    inner ℝ (P - Q) (R - S) =
      (inner ℝ (P - O) u - inner ℝ (Q - O) u) * (inner ℝ (R - O) u - inner ℝ (S - O) u) +
      (inner ℝ (P - O) v - inner ℝ (Q - O) v) * (inner ℝ (R - O) v - inner ℝ (S - O) v) := by
  rw [inner_onb2 hu hv, inner_sub_eq O u P Q, inner_sub_eq O u R S,
      inner_sub_eq O v P Q, inner_sub_eq O v R S]

private lemma dist_sq_coords2 {u v : ℝ²} (hu : inner ℝ u u = 1)
    (hv : v = rot90 u ∨ v = -rot90 u) (O P Q : ℝ²) :
    dist P Q ^ 2 =
      (inner ℝ (P - O) u - inner ℝ (Q - O) u) ^ 2 +
      (inner ℝ (P - O) v - inner ℝ (Q - O) v) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_coords2 hu hv O P Q P Q]; ring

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
      rw [vsub_eq_sub]; exact Submodule.subset_span (Set.mem_singleton _)
    exact h (P - Q) hmem
  · intro h z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨t, rfl⟩ := hz
    rw [vsub_eq_sub, inner_smul_left, RCLike.conj_to_real, h, mul_zero]

private lemma collinear_det_zero2 {u v : ℝ²} (O P Q R : ℝ²) (h : Collinear ℝ ({P, Q, R} : Set ℝ²)) :
    (inner ℝ (P - O) u - inner ℝ (R - O) u) * (inner ℝ (Q - O) v - inner ℝ (R - O) v) =
    (inner ℝ (P - O) v - inner ℝ (R - O) v) * (inner ℝ (Q - O) u - inner ℝ (R - O) u) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, d, hd⟩ := h
  obtain ⟨r₁, hr₁⟩ := hd P (by simp)
  obtain ⟨r₂, hr₂⟩ := hd Q (by simp)
  obtain ⟨r₃, hr₃⟩ := hd R (by simp)
  have hPR : P - R = (r₁ - r₃) • d := by rw [hr₁, hr₃, vadd_eq_add, vadd_eq_add]; module
  have hQR : Q - R = (r₂ - r₃) • d := by rw [hr₂, hr₃, vadd_eq_add, vadd_eq_add]; module
  rw [← inner_sub_eq O u P R, ← inner_sub_eq O v Q R,
      ← inner_sub_eq O v P R, ← inner_sub_eq O u Q R,
      hPR, hQR, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]; ring

private lemma mem_line_det_zero2 {u v : ℝ²} (O P Q R : ℝ²) (h : R ∈ affineSpan ℝ {P, Q}) :
    (inner ℝ (R - O) u - inner ℝ (Q - O) u) * (inner ℝ (P - O) v - inner ℝ (Q - O) v) =
    (inner ℝ (R - O) v - inner ℝ (Q - O) v) * (inner ℝ (P - O) u - inner ℝ (Q - O) u) := by
  obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp h
  rw [← inner_sub_eq O u R Q, ← inner_sub_eq O v P Q,
      ← inner_sub_eq O v R Q, ← inner_sub_eq O u P Q,
      ht, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]; ring

private lemma collinear_of_smul {X Y K : ℝ²} {lam : ℝ} (h : Y - K = lam • (X - K)) :
    Collinear ℝ ({X, Y, K} : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨K, X - K, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact ⟨lam, by rw [vadd_eq_add, ← h]; abel⟩
  · exact ⟨0, by simp [vadd_eq_add]⟩

private lemma vec_eq_smul_of_coords {u v : ℝ²} (hu : inner ℝ u u = 1)
    (hv : v = rot90 u ∨ v = -rot90 u) (O X Y K : ℝ²) {lam : ℝ}
    (hx : inner ℝ (Y - O) u - inner ℝ (K - O) u = lam * (inner ℝ (X - O) u - inner ℝ (K - O) u))
    (hy : inner ℝ (Y - O) v - inner ℝ (K - O) v = lam * (inner ℝ (X - O) v - inner ℝ (K - O) v)) :
    Y - K = lam • (X - K) := by
  have h1 : Y - K = inner ℝ (Y - K) u • u + inner ℝ (Y - K) v • v := decomp_onb2 hu hv (Y - K)
  have h2 : X - K = inner ℝ (X - K) u • u + inner ℝ (X - K) v • v := decomp_onb2 hu hv (X - K)
  rw [h1, h2, inner_sub_eq O u Y K, inner_sub_eq O v Y K,
      inner_sub_eq O u X K, inner_sub_eq O v X K, hx, hy]
  module

private lemma inner_pos_of_angle_lt_pi_div_two {P Q R : ℝ²}
    (hPQ : P ≠ Q) (hRQ : R ≠ Q) (h : ∠ P Q R < Real.pi / 2) :
    0 < inner ℝ (P - Q) (R - Q) := by
  have h0 : 0 ≤ ∠ P Q R := angle_nonneg P Q R
  have hcos : 0 < Real.cos (∠ P Q R) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle] at hcos
  have h1 : 0 < ‖P -ᵥ Q‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hPQ)
  have h2 : 0 < ‖R -ᵥ Q‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hRQ)
  rw [div_pos_iff_of_pos_right (mul_pos h1 h2), vsub_eq_sub, vsub_eq_sub] at hcos
  exact hcos

private lemma isTangent_pair_eq {u v : ℝ²} (hu : inner ℝ u u = 1)
    (hv : v = rot90 u ∨ v = -rot90 u) (O P Q : ℝ²) {s : Sphere ℝ²}
    (ht : s.IsTangent (affineSpan ℝ ({P, Q} : Set ℝ²))) :
    0 ≤ s.radius ∧
    ((inner ℝ (s.center - O) u - inner ℝ (P - O) u) * (inner ℝ (Q - O) v - inner ℝ (P - O) v) -
     (inner ℝ (s.center - O) v - inner ℝ (P - O) v) * (inner ℝ (Q - O) u - inner ℝ (P - O) u)) ^ 2 =
    s.radius ^ 2 * ((inner ℝ (Q - O) u - inner ℝ (P - O) u) ^ 2 +
      (inner ℝ (Q - O) v - inner ℝ (P - O) v) ^ 2) := by
  have hne : Nonempty (affineSpan ℝ ({P, Q} : Set ℝ²)) := ⟨⟨P, subset_affineSpan ℝ _ (by simp)⟩⟩
  let T₀ : ℝ² := orthogonalProjection (affineSpan ℝ ({P, Q} : Set ℝ²)) s.center
  have hdist : dist s.center T₀ = s.radius := by
    have h := (Sphere.dist_orthogonalProjection_eq_radius_iff_isTangent (s := s)
      (as := affineSpan ℝ ({P, Q} : Set ℝ²))).mpr ht
    simpa [T₀, dist_comm] using h
  have hr_nonneg : 0 ≤ s.radius := hdist ▸ dist_nonneg
  have hT_mem : T₀ ∈ affineSpan ℝ ({P, Q} : Set ℝ²) := EuclideanGeometry.orthogonalProjection_mem s.center
  have hT_orth : s.center - T₀ ∈ (affineSpan ℝ ({P, Q} : Set ℝ²)).directionᗮ := by
    rw [← vsub_eq_sub]; exact EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ s.center
  rw [mem_direction_pair_orth_iff, inner_coords2 hu hv O] at hT_orth
  have hT_line := mem_line_det_zero2 (u := u) (v := v) O Q P T₀ (by rwa [Set.pair_comm])
  have hdist_sq : (inner ℝ (s.center - O) u - inner ℝ (T₀ - O) u) ^ 2 +
      (inner ℝ (s.center - O) v - inner ℝ (T₀ - O) v) ^ 2 = s.radius ^ 2 := by
    rw [← dist_sq_coords2 hu hv O s.center T₀, hdist]
  refine ⟨hr_nonneg, ?_⟩
  set sx := inner ℝ (s.center - O) u
  set sy := inner ℝ (s.center - O) v
  set tx := inner ℝ (T₀ - O) u
  set ty := inner ℝ (T₀ - O) v
  set px := inner ℝ (P - O) u
  set py := inner ℝ (P - O) v
  set qx := inner ℝ (Q - O) u
  set qy := inner ℝ (Q - O) v
  have hcross : (sx - px) * (qy - py) - (sy - py) * (qx - px) =
      (sx - tx) * (qy - py) - (sy - ty) * (qx - px) := by linear_combination hT_line
  rw [hcross]
  have hdot : (qx - px) * (sx - tx) + (qy - py) * (sy - ty) = 0 := by linear_combination -hT_orth
  linear_combination -((qx - px) * (sx - tx) + (qy - py) * (sy - ty)) * hdot +
    ((qx - px) ^ 2 + (qy - py) ^ 2) * hdist_sq

private lemma sOppSide_cross_neg {u v : ℝ²} (hu : inner ℝ u u = 1)
    (hv : v = rot90 u ∨ v = -rot90 u) (O A P B C : ℝ²)
    (hABC : ¬Collinear ℝ ({A, B, C} : Set ℝ²))
    (hs : (affineSpan ℝ ({A, P} : Set ℝ²)).SOppSide B C) :
    ((inner ℝ (P - O) u - inner ℝ (A - O) u) * (inner ℝ (B - O) v - inner ℝ (A - O) v) -
     (inner ℝ (P - O) v - inner ℝ (A - O) v) * (inner ℝ (B - O) u - inner ℝ (A - O) u)) *
    ((inner ℝ (P - O) u - inner ℝ (A - O) u) * (inner ℝ (C - O) v - inner ℝ (A - O) v) -
     (inner ℝ (P - O) v - inner ℝ (A - O) v) * (inner ℝ (C - O) u - inner ℝ (A - O) u)) < 0 := by
  obtain ⟨Z, hZ_mem, hZ_sbtw⟩ := hs.exists_sbtw
  obtain ⟨t, ⟨ht0, ht1⟩, hZ_eq⟩ := hZ_sbtw.mem_image_Ioo
  have hAP : A ≠ P := by
    intro hEq
    subst hEq
    have hZA : Z = A := by
      have : affineSpan ℝ ({A, A} : Set ℝ²) = affineSpan ℝ ({A} : Set ℝ²) := by simp
      rw [this, AffineSubspace.mem_affineSpan_singleton] at hZ_mem
      exact hZ_mem
    apply hABC
    rw [← hZA]
    have hc := hZ_sbtw.wbtw.collinear
    convert hc using 1; ext z; simp; tauto
  have hB_not : B ∉ affineSpan ℝ ({A, P} : Set ℝ²) := hs.left_notMem
  set dx := inner ℝ (P - O) u - inner ℝ (A - O) u
  set dy := inner ℝ (P - O) v - inner ℝ (A - O) v
  have hd_ne : dx ^ 2 + dy ^ 2 ≠ 0 := by
    have : dist P A ^ 2 = dx ^ 2 + dy ^ 2 := dist_sq_coords2 hu hv O P A
    rw [← this]; exact pow_ne_zero 2 (dist_ne_zero.mpr hAP.symm)
  set fB := dx * (inner ℝ (B - O) v - inner ℝ (A - O) v) - dy * (inner ℝ (B - O) u - inner ℝ (A - O) u)
  set fC := dx * (inner ℝ (C - O) v - inner ℝ (A - O) v) - dy * (inner ℝ (C - O) u - inner ℝ (A - O) u)
  have hfB_ne : fB ≠ 0 := by
    intro hfB0
    apply hB_not
    rw [mem_line_iff_exists_smul]
    set s := (dx * (inner ℝ (B - O) u - inner ℝ (A - O) u) +
      dy * (inner ℝ (B - O) v - inner ℝ (A - O) v)) / (dx ^ 2 + dy ^ 2)
    have hBx : inner ℝ (B - O) u - inner ℝ (A - O) u = s * dx := by
      dsimp only [s]; field_simp [hd_ne]; linear_combination -dy * hfB0
    have hBy : inner ℝ (B - O) v - inner ℝ (A - O) v = s * dy := by
      dsimp only [s]; field_simp [hd_ne]; linear_combination dx * hfB0
    have hvec := vec_eq_smul_of_coords hu hv O P B A hBx hBy
    refine ⟨1 - s, ?_⟩
    calc B - P = (B - A) - (P - A) := by abel
      _ = s • (P - A) - (P - A) := by rw [hvec]
      _ = (1 - s) • (A - P) := by module
  have hZ_det : dx * (inner ℝ (Z - O) v - inner ℝ (A - O) v) -
      dy * (inner ℝ (Z - O) u - inner ℝ (A - O) u) = 0 := by
    have h := mem_line_det_zero2 (u := u) (v := v) O P A Z (by rwa [Set.pair_comm])
    linear_combination -h
  have hZ_lin : Z - A = (1 - t) • (B - A) + t • (C - A) := by
    rw [← hZ_eq, AffineMap.lineMap_apply_module]; module
  have hZu : inner ℝ (Z - O) u - inner ℝ (A - O) u =
      (1 - t) * (inner ℝ (B - O) u - inner ℝ (A - O) u) +
      t * (inner ℝ (C - O) u - inner ℝ (A - O) u) := by
    rw [← inner_sub_eq O u Z A, hZ_lin, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, inner_sub_eq O u B A, inner_sub_eq O u C A]
  have hZv : inner ℝ (Z - O) v - inner ℝ (A - O) v =
      (1 - t) * (inner ℝ (B - O) v - inner ℝ (A - O) v) +
      t * (inner ℝ (C - O) v - inner ℝ (A - O) v) := by
    rw [← inner_sub_eq O v Z A, hZ_lin, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, inner_sub_eq O v B A, inner_sub_eq O v C A]
  have hcomb : (1 - t) * fB + t * fC = 0 := by
    dsimp only [fB, fC]; rw [hZu, hZv] at hZ_det; linear_combination hZ_det
  have hfB2 : 0 < fB ^ 2 := sq_pos_of_ne_zero hfB_ne
  have h1t : 0 < 1 - t := by linarith
  have hprod : t * (fB * fC) = -(1 - t) * fB ^ 2 := by linear_combination fB * hcomb
  nlinarith

-- Pure ℝ shared lemma: |I - A|^2 = x^2 + r^2 and Euler's formula |I - O|^2 = R^2 - 2*R*r
private lemma pb015_euler_and_IA
    {x y z r p h oy R : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : 0 < r)
    (hsr2 : (x + y + z) * r ^ 2 = x * y * z)
    (hh : h = 2 * (x + y + z) * r / (y + z))
    (hoy : oy = (y + z) * (x * (x + y + z) - y * z) / (4 * (x + y + z) * r))
    (hR_eq : R = (y + z) * (z + x) * (x + y) / (4 * (x + y + z) * r))
    (hAB_sq : p ^ 2 + h ^ 2 = (x + y) ^ 2)
    (hAC_sq : (p - (y + z)) ^ 2 + h ^ 2 = (z + x) ^ 2)
    (hOB_sq : ((y + z) / 2) ^ 2 + oy ^ 2 = R ^ 2) :
    (y - p) ^ 2 + (r - h) ^ 2 = x ^ 2 + r ^ 2 ∧
    (y - (y + z) / 2) ^ 2 + (r - oy) ^ 2 = R ^ 2 - 2 * R * r := by
  set a := y + z
  set b := z + x
  set c := x + y
  set s := x + y + z
  have ha : 0 < a := by dsimp only [a]; linarith only [hy, hz]
  have hs : 0 < s := by dsimp only [s]; linarith only [hx, hy, hz]
  have h2ap : 2 * a * p = a ^ 2 + c ^ 2 - b ^ 2 := by linear_combination hAB_sq - hAC_sq
  have hah : a * h = 2 * s * r := by
    rw [hh]; field_simp [ha.ne']
  have hIA : (y - p) ^ 2 + (r - h) ^ 2 = x ^ 2 + r ^ 2 := by
    have hmul : a * ((y - p) ^ 2 + (r - h) ^ 2 - (x ^ 2 + r ^ 2)) = 0 := by
      have h1 : a * ((y - p) ^ 2 + (r - h) ^ 2 - (x ^ 2 + r ^ 2)) =
          a * (p ^ 2 + h ^ 2 - c ^ 2) - y * (2 * a * p - (a ^ 2 + c ^ 2 - b ^ 2)) -
          2 * r * (a * h - 2 * s * r) - 4 * (s * r ^ 2 - x * y * z) := by
        dsimp only [a, b, c, s]; ring
      rw [h1]; linear_combination a * hAB_sq - y * h2ap - 2 * r * hah - 4 * hsr2
    linarith only [(mul_eq_zero.mp hmul).resolve_left ha.ne']
  have h4sroy : 4 * s * r * oy = a * (x * s - y * z) := by
    rw [hoy]; field_simp [hs.ne', hr.ne']
  have h4sRr : 4 * s * r * R = a * b * c := by
    rw [hR_eq]; field_simp [hs.ne', hr.ne']
  have hOI : (y - a / 2) ^ 2 + (r - oy) ^ 2 = R ^ 2 - 2 * R * r := by
    have hmul : 2 * s * ((y - a / 2) ^ 2 + (r - oy) ^ 2 - (R ^ 2 - 2 * R * r)) = 0 := by
      have h1 : 2 * s * ((y - a / 2) ^ 2 + (r - oy) ^ 2 - (R ^ 2 - 2 * R * r)) =
          2 * s * ((a / 2) ^ 2 + oy ^ 2 - R ^ 2) + 2 * (s * r ^ 2 - x * y * z) -
          (4 * s * r * oy - a * (x * s - y * z)) + (4 * s * r * R - a * b * c) := by
        dsimp only [a, b, c, s]; ring
      rw [h1]; linear_combination 2 * s * hOB_sq + 2 * hsr2 - h4sroy + h4sRr
    linarith only [(mul_eq_zero.mp hmul).resolve_left (by positivity)]
  exact ⟨hIA, hOI⟩

-- Pure ℝ core 1: From tangency of EF to incircle -> cond = 0, oy = r / 2, a - 2*x > 0
private lemma pb015_core1
    {x y z r p h oy R ex ey fx fy : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : 0 < r)
    (hyz_ne : y ≠ z)
    (hxs_gt : y * z < x * (x + y + z))
    (hsr2 : (x + y + z) * r ^ 2 = x * y * z)
    (hh : h = 2 * (x + y + z) * r / (y + z))
    (hoy : oy = (y + z) * (x * (x + y + z) - y * z) / (4 * (x + y + z) * r))
    (hR_eq : R = (y + z) * (z + x) * (x + y) / (4 * (x + y + z) * r))
    (hAB_sq : p ^ 2 + h ^ 2 = (x + y) ^ 2)
    (hAC_sq : (p - (y + z)) ^ 2 + h ^ 2 = (z + x) ^ 2)
    (hOB_sq : ((y + z) / 2) ^ 2 + oy ^ 2 = R ^ 2)
    (hOA_sq : (p - (y + z) / 2) ^ 2 + (h - oy) ^ 2 = R ^ 2)
    (hEx : ex = p + (x * (x + y + z) - y * z) / (z + x) ^ 2 * (y + z - p))
    (hEy : ey = h * (1 - (x * (x + y + z) - y * z) / (z + x) ^ 2))
    (hFx : fx = p * (1 - (x * (x + y + z) - y * z) / (x + y) ^ 2))
    (hFy : fy = h * (1 - (x * (x + y + z) - y * z) / (x + y) ^ 2))
    (htang : ((y - ex) * (fy - ey) - (r - ey) * (fx - ex)) ^ 2 =
      r ^ 2 * ((fx - ex) ^ 2 + (fy - ey) ^ 2)) :
    (y + z) * (x * (x + y + z) - y * z) - 2 * x * y * z = 0 ∧
    oy = r / 2 ∧
    0 < (y + z) - 2 * x := by
  set a := y + z
  set b := z + x
  set c := x + y
  set s := x + y + z
  set m := x * s - y * z
  have ha : 0 < a := by dsimp only [a]; linarith only [hy, hz]
  have hb : 0 < b := by dsimp only [b]; linarith only [hz, hx]
  have hc : 0 < c := by dsimp only [c]; linarith only [hx, hy]
  have hs : 0 < s := by dsimp only [s]; linarith only [hx, hy, hz]
  have hm : 0 < m := by dsimp only [m, s]; linarith only [hxs_gt]
  have hh_pos : 0 < h := by rw [hh]; positivity
  have hEF_ne : (fx - ex) ^ 2 + (fy - ey) ^ 2 ≠ 0 := by
    intro h0
    have hfy_eq : fy = ey := by nlinarith only [h0]
    rw [hFy, hEy] at hfy_eq
    have h1 : 1 - m / c ^ 2 = 1 - m / b ^ 2 := mul_left_cancel₀ hh_pos.ne' hfy_eq
    have h3 : m / c ^ 2 = m / b ^ 2 := by linarith only [h1]
    have h4 : m * b ^ 2 = m * c ^ 2 := by
      calc m * b ^ 2 = (m / c ^ 2) * (b ^ 2 * c ^ 2) := by field_simp [hc.ne']
        _ = (m / b ^ 2) * (b ^ 2 * c ^ 2) := by rw [h3]
        _ = m * c ^ 2 := by field_simp [hb.ne']
    have h5 : b ^ 2 = c ^ 2 := mul_left_cancel₀ hm.ne' h4
    have h6 : (b - c) * (b + c) = 0 := by linear_combination h5
    have hbc_ne : b - c ≠ 0 := by dsimp only [b, c]; intro h7; apply hyz_ne; linarith only [h7]
    exact mul_ne_zero hbc_ne (by linarith only [hb, hc]) h6
  -- OA ⊥ EF via degree-3 algebra in (a, b, c, p, h, m)
  have h2ap : 2 * a * p = a ^ 2 + c ^ 2 - b ^ 2 := by linear_combination hAB_sq - hAC_sq
  have hm_eq : m = c ^ 2 - a * p := by
    dsimp only [a, b, c, s, m] at h2ap ⊢; linear_combination h2ap / 2
  have h2hoy : 2 * h * oy = m := by
    rw [hh, hoy]; field_simp [ha.ne', hs.ne', hr.ne']; ring
  have hFEx_s : b ^ 2 * c ^ 2 * (fx - ex) = -m * (p * b ^ 2 + (a - p) * c ^ 2) := by
    rw [hFx, hEx]; field_simp [hb.ne', hc.ne']; ring
  have hFEy_s : b ^ 2 * c ^ 2 * (fy - ey) = h * m * (c ^ 2 - b ^ 2) := by
    rw [hFy, hEy]; field_simp [hb.ne', hc.ne']; ring
  have hOA_EF : (fx - ex) * (a / 2 - p) + (fy - ey) * (oy - h) = 0 := by
    have hcb : c ^ 2 - b ^ 2 = 2 * a * p - a ^ 2 := by linear_combination hAC_sq - hAB_sq
    have hh2 : h ^ 2 = c ^ 2 - p ^ 2 := by linear_combination hAB_sq
    have hb2 : b ^ 2 = a ^ 2 - 2 * a * p + c ^ 2 := by linear_combination -hcb
    have hmul : 2 * b ^ 2 * c ^ 2 * ((fx - ex) * (a / 2 - p) + (fy - ey) * (oy - h)) = 0 := by
      have h1 : 2 * b ^ 2 * c ^ 2 * ((fx - ex) * (a / 2 - p) + (fy - ey) * (oy - h)) =
          (a - 2 * p) * (b ^ 2 * c ^ 2 * (fx - ex) + m * (p * b ^ 2 + (a - p) * c ^ 2)) +
          2 * (oy - h) * (b ^ 2 * c ^ 2 * (fy - ey) - h * m * (c ^ 2 - b ^ 2)) +
          m * (c ^ 2 - b ^ 2) * (2 * h * oy - m) +
          m * (-(p * b ^ 2 + (a - p) * c ^ 2) * (a - 2 * p) + (c ^ 2 - b ^ 2) * (m - 2 * h ^ 2)) := by
        ring
      have hzero : -(p * b ^ 2 + (a - p) * c ^ 2) * (a - 2 * p) +
          (c ^ 2 - b ^ 2) * (m - 2 * h ^ 2) = 0 := by
        rw [hm_eq, hcb, hh2, hb2]; ring
      rw [h1, hzero, mul_zero, add_zero]
      linear_combination (a - 2 * p) * hFEx_s + 2 * (oy - h) * hFEy_s +
        m * (c ^ 2 - b ^ 2) * h2hoy
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  -- Hence <I - E, O - A>^2 = r^2 * R^2 via 2D identity
  have hOA_sq' : (a / 2 - p) ^ 2 + (oy - h) ^ 2 = R ^ 2 := by linear_combination hOA_sq
  have hdot_sq : ((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) ^ 2 = r ^ 2 * R ^ 2 := by
    set vx := y - ex
    set vy := r - ey
    set ux := fx - ex
    set uy := fy - ey
    set wx := a / 2 - p
    set wy := oy - h
    have hid : (vx * wx + vy * wy) ^ 2 * (ux ^ 2 + uy ^ 2) -
        (vx * uy - vy * ux) ^ 2 * (wx ^ 2 + wy ^ 2) =
        (ux * wx + uy * wy) * (vy * ((vx * wx + vy * wy) * uy + (vx * uy - vy * ux) * wx) +
          vx * ((vx * wx + vy * wy) * ux - (vx * uy - vy * ux) * wy)) := by ring
    have hmul0 : ((vx * wx + vy * wy) ^ 2 - r ^ 2 * R ^ 2) * (ux ^ 2 + uy ^ 2) = 0 := by
      rw [hOA_EF, zero_mul] at hid
      linear_combination hid + (wx ^ 2 + wy ^ 2) * htang + r ^ 2 * (ux ^ 2 + uy ^ 2) * hOA_sq'
    linarith only [(mul_eq_zero.mp hmul0).resolve_right hEF_ne]
  -- Evaluate <I - E, O - A> + r*R = y*z and <I - E, O - A> - r*R = -(a*m - 2*x*y*z)/(2*s)
  obtain ⟨hIA_sq, hOI_sq⟩ := pb015_euler_and_IA hx hy hz hr hsr2 hh hoy hR_eq hAB_sq hAC_sq hOB_sq
  have hCA_OA : 2 * ((a - p) * (a / 2 - p) + (0 - h) * (oy - h)) = b ^ 2 := by
    linear_combination hOA_sq - hOB_sq + hAC_sq
  have hEA_OA : (ex - p) * (a / 2 - p) + (ey - h) * (oy - h) = m / 2 := by
    have hmul : 2 * b ^ 2 * ((ex - p) * (a / 2 - p) + (ey - h) * (oy - h) - m / 2) = 0 := by
      have h1 : 2 * b ^ 2 * ((ex - p) * (a / 2 - p) + (ey - h) * (oy - h) - m / 2) =
          m * (2 * ((a - p) * (a / 2 - p) + (0 - h) * (oy - h)) - b ^ 2) := by
        rw [hEx, hEy]; field_simp [hb.ne']; ring
      rw [h1]; linear_combination m * hCA_OA
    linarith only [(mul_eq_zero.mp hmul).resolve_left (by positivity)]
  have hIA_OA : 2 * ((y - p) * (a / 2 - p) + (r - h) * (oy - h)) = x ^ 2 + r ^ 2 + 2 * R * r := by
    linear_combination hIA_sq + hOA_sq - hOI_sq
  have h4sRr : 4 * s * r * R = a * b * c := by
    rw [hR_eq]; field_simp [hs.ne', hr.ne']
  have hIE_OA_plus : ((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) + r * R = y * z := by
    have hstep1 : 2 * (((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) + r * R) =
        x ^ 2 + r ^ 2 + 4 * R * r - m := by
      linear_combination hIA_OA - 2 * hEA_OA
    have hmul : 2 * s * (((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) + r * R - y * z) = 0 := by
      have h1 : 2 * s * (((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) + r * R - y * z) =
          s * (2 * (((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) + r * R) -
            (x ^ 2 + r ^ 2 + 4 * R * r - m)) +
          (s * r ^ 2 - x * y * z) + (4 * s * r * R - a * b * c) := by
        dsimp only [a, b, c, s, m]; ring
      rw [h1]; linear_combination s * hstep1 + hsr2 + h4sRr
    linarith only [(mul_eq_zero.mp hmul).resolve_left (by positivity)]
  have hIE_OA_minus : ((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) - r * R =
      -(a * m - 2 * x * y * z) / (2 * s) := by
    have hmul : 2 * s * (((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) - r * R) +
        (a * m - 2 * x * y * z) = 0 := by
      have h1 : 2 * s * (((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) - r * R) +
          (a * m - 2 * x * y * z) =
          2 * s * (((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) + r * R - y * z) -
          (4 * s * r * R - a * b * c) := by
        dsimp only [a, b, c, s, m]; ring
      rw [h1]; linear_combination 2 * s * hIE_OA_plus - h4sRr
    field_simp [hs.ne']; linarith only [hmul]
  have hcond : a * m - 2 * x * y * z = 0 := by
    have hfac : (((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) - r * R) *
        (((y - ex) * (a / 2 - p) + (r - ey) * (oy - h)) + r * R) = 0 := by
      linear_combination hdot_sq
    rw [hIE_OA_minus, hIE_OA_plus] at hfac
    have h0 := (mul_eq_zero.mp hfac).resolve_right (mul_pos hy hz).ne'
    have h1 := (div_eq_zero_iff.mp h0).resolve_right (by positivity)
    linarith only [h1]
  have hoy_eq : oy = r / 2 := by
    rw [hoy]
    have h1 : a * m = 2 * x * y * z := by linarith only [hcond]
    rw [h1, show 2 * x * y * z = 2 * (x * y * z) by ring, ← hsr2]
    field_simp [hs.ne', hr.ne']; try ring
  have ha2x : 0 < a - 2 * x := by
    by_contra hle
    push_neg at hle
    have hge : a ≤ 2 * x := by linarith only [hle]
    have hcond_exp : a * x ^ 2 + (y ^ 2 + z ^ 2) * x - y * z * a = 0 := by
      dsimp only [a, s, m] at hcond ⊢; linear_combination hcond
    have hpos_c : 0 < 4 * (a * x ^ 2 + (y ^ 2 + z ^ 2) * x - y * z * a) := by
      have h1 : a ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [ha, hx, hge]
      have h2 : (y ^ 2 + z ^ 2) * a ≤ 2 * (y ^ 2 + z ^ 2) * x := by
        nlinarith only [hge, sq_nonneg y, sq_nonneg z]
      have h3 : 0 < a * (a ^ 2 + 2 * (y ^ 2 + z ^ 2) - 4 * y * z) := by
        have h4 : a ^ 2 + 2 * (y ^ 2 + z ^ 2) - 4 * y * z = 2 * (y - z) ^ 2 + (y + z) ^ 2 := by
          dsimp only [a]; ring
        rw [h4]; positivity
      nlinarith only [ha, h1, h2, h3]
    linarith only [hcond_exp, hpos_c]
  exact ⟨hcond, hoy_eq, ha2x⟩

-- Pure ℝ core 2: From cond = 0 and oy = r / 2 -> K = (z, 0), Q = Q0, X = (a - p, h)
private lemma pb015_core2
    {x y z r p h oy R kx qx qy xx xy : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : 0 < r)
    (hsr2 : (x + y + z) * r ^ 2 = x * y * z)
    (hcond : (y + z) * (x * (x + y + z) - y * z) - 2 * x * y * z = 0)
    (ha2x_pos : 0 < (y + z) - 2 * x)
    (hp : p = (y * (y + z) + x * (y - z)) / (y + z))
    (hh : h = 2 * (x + y + z) * r / (y + z))
    (hoy : oy = r / 2)
    (hR2 : R ^ 2 = ((y + z) / 2) ^ 2 + (r / 2) ^ 2)
    (hOA_sq : (p - (y + z) / 2) ^ 2 + (h - oy) ^ 2 = R ^ 2)
    (hK_col : (kx - (y + z) / 2) * (r - oy) = (0 - oy) * (y - (y + z) / 2))
    (hQ_ray : ∃ t : ℝ, 0 ≤ t ∧ qx = y + t * (p - y) ∧ qy = r * (1 - t))
    (hQ_circ : (qx - (y + z) / 2) ^ 2 + (qy - oy) ^ 2 = R ^ 2)
    (hX_ne : (xx - qx) ^ 2 + (xy - qy) ^ 2 ≠ 0)
    (hX_line : (xx - y) * (qy - 0) = (xy - 0) * (qx - y))
    (hX_circ : (xx - (y + z) / 2) ^ 2 + (xy - oy) ^ 2 = R ^ 2) :
    kx = z ∧ xx = (y + z) - p ∧ xy = h := by
  set a := y + z
  set s := x + y + z
  have ha : 0 < a := by dsimp only [a]; linarith only [hy, hz]
  have hs : 0 < s := by dsimp only [s]; linarith only [hx, hy, hz]
  have hkx : kx = z := by
    rw [hoy] at hK_col
    have h1 : (r / 2) * (kx - z) = 0 := by dsimp only [a] at hK_col; linear_combination hK_col
    linarith only [(mul_eq_zero.mp h1).resolve_left (by positivity)]
  obtain ⟨t, ht0, hqx_t, hqy_t⟩ := hQ_ray
  set t0 : ℝ := a / (a - 2 * x)
  have ht0_pos : 0 < t0 := div_pos ha ha2x_pos
  have hpy : p - y = x * (y - z) / a := by
    rw [hp]; field_simp [ha.ne']; dsimp only [a]; ring
  set A2 : ℝ := (p - y) ^ 2 + r ^ 2
  set B2 : ℝ := 2 * (y - a / 2) * (p - y) - r ^ 2
  set C2 : ℝ := -(y * z)
  have hA2_pos : 0 < A2 := by dsimp only [A2]; positivity
  have hqt : A2 * t ^ 2 + B2 * t + C2 = 0 := by
    rw [hqx_t, hqy_t, hoy, hR2] at hQ_circ
    dsimp only [A2, B2, C2, a] at hQ_circ ⊢
    linear_combination hQ_circ
  have hqt0 : A2 * t0 ^ 2 + B2 * t0 + C2 = 0 := by
    have hstep1 : (a - 2 * x) ^ 2 * (A2 * t0 ^ 2 + B2 * t0 + C2) =
        x * (a - x) * (y - z) ^ 2 + 2 * a * x * r ^ 2 - y * z * (a - 2 * x) ^ 2 := by
      dsimp only [A2, B2, C2, t0]
      rw [hpy]
      field_simp [ha.ne', ha2x_pos.ne']
      dsimp only [a]; ring
    have hmul : s * (a - 2 * x) ^ 2 * (A2 * t0 ^ 2 + B2 * t0 + C2) = 0 := by
      calc s * (a - 2 * x) ^ 2 * (A2 * t0 ^ 2 + B2 * t0 + C2)
          = s * ((a - 2 * x) ^ 2 * (A2 * t0 ^ 2 + B2 * t0 + C2)) := by ring
        _ = s * (x * (a - x) * (y - z) ^ 2 + 2 * a * x * r ^ 2 - y * z * (a - 2 * x) ^ 2) := by
              rw [hstep1]
        _ = s * (x * (a - x) * (y - z) ^ 2 - y * z * (a - 2 * x) ^ 2) + 2 * a * x * (s * r ^ 2) := by
              ring
        _ = s * (x * (a - x) * (y - z) ^ 2 - y * z * (a - 2 * x) ^ 2) + 2 * a * x * (x * y * z) := by
              rw [hsr2]
        _ = a * (a - x) * (a * (x * s - y * z) - 2 * x * y * z) := by dsimp only [a, s]; ring
        _ = 0 := by rw [show a * (x * s - y * z) - 2 * x * y * z = 0 from hcond, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have ht_eq : t = t0 := by
    have hdiff : (t - t0) * (A2 * t + (A2 * t0 + B2)) = 0 := by linear_combination hqt - hqt0
    have hpos : 0 < A2 * t0 + B2 := by
      have h1 : t0 * (A2 * t0 + B2) = -C2 := by linear_combination hqt0
      have hC2 : 0 < -C2 := by dsimp only [C2]; nlinarith only [hy, hz]
      nlinarith only [h1, ht0_pos, hC2]
    have hpos2 : 0 < A2 * t + (A2 * t0 + B2) := by nlinarith only [hA2_pos, ht0, hpos]
    linarith only [(mul_eq_zero.mp hdiff).resolve_right hpos2.ne']
  have hqx : qx = a * (y - x) / (a - 2 * x) := by
    rw [hqx_t, ht_eq, hpy]; dsimp only [t0]; field_simp [ha.ne', ha2x_pos.ne']; dsimp only [a]; ring
  have hqy : qy = -2 * x * r / (a - 2 * x) := by
    rw [hqy_t, ht_eq]; dsimp only [t0]; field_simp [ha2x_pos.ne']; ring
  set x0 : ℝ := a - p
  have hx0_y : x0 - y = (z - y) * s / a := by
    dsimp only [x0]; rw [hp]; field_simp [ha.ne']; dsimp only [a, s]; ring
  have hqx_y : qx - y = x * (y - z) / (a - 2 * x) := by
    rw [hqx, eq_div_iff ha2x_pos.ne', sub_mul, div_mul_cancel₀ _ ha2x_pos.ne']
    dsimp only [a]; ring
  have hX0_circ : (x0 - a / 2) ^ 2 + (h - oy) ^ 2 = R ^ 2 := by
    dsimp only [x0]; linear_combination hOA_sq
  set uQ : ℝ := -a * x / (s * (a - 2 * x))
  have hQ_uQ : qx - y = uQ * (x0 - y) ∧ qy = uQ * h := by
    rw [hqx_y, hqy, hx0_y, hh]
    dsimp only [uQ]
    constructor <;> (field_simp [ha.ne', hs.ne', ha2x_pos.ne']; try ring)
  have hh_pos : 0 < h := by rw [hh]; positivity
  set u : ℝ := xy / h
  have hXy : xy = u * h := by dsimp only [u]; field_simp [hh_pos.ne']
  have hXx : xx - y = u * (x0 - y) := by
    have h1 : (xx - y) * (uQ * h) = (u * h) * (uQ * (x0 - y)) := by
      rw [← hQ_uQ.1, ← hQ_uQ.2, ← hXy]; linear_combination hX_line
    have huQ_ne : uQ ≠ 0 := by
      dsimp only [uQ]; exact div_ne_zero (by nlinarith only [ha, hx]) (mul_pos hs ha2x_pos).ne'
    have h2 : (uQ * h) * ((xx - y) - u * (x0 - y)) = 0 := by linear_combination h1
    linarith only [(mul_eq_zero.mp h2).resolve_left (mul_ne_zero huQ_ne hh_pos.ne')]
  have hu_ne : u ≠ uQ := by
    intro heq
    apply hX_ne
    have hx_eq : xx = qx := by rw [heq] at hXx; linarith only [hXx, hQ_uQ.1]
    have hy_eq : xy = qy := by rw [heq] at hXy; linarith only [hXy, hQ_uQ.2]
    rw [hx_eq, hy_eq]; ring
  have hquad : ((x0 - y) ^ 2 + h ^ 2) * (u - 1) * (u - uQ) = 0 := by
    have h1 : (y + 1 * (x0 - y) - a / 2) ^ 2 + (1 * h - oy) ^ 2 - R ^ 2 = 0 := by
      linear_combination hX0_circ
    have h2 : (y + uQ * (x0 - y) - a / 2) ^ 2 + (uQ * h - oy) ^ 2 - R ^ 2 = 0 := by
      rw [← hQ_uQ.1, ← hQ_uQ.2]; linear_combination hQ_circ
    have h3 : (y + u * (x0 - y) - a / 2) ^ 2 + (u * h - oy) ^ 2 - R ^ 2 = 0 := by
      have : y + u * (x0 - y) = xx := by linarith only [hXx]
      rw [this, ← hXy]; linear_combination hX_circ
    have huQ_ne1 : 1 - uQ ≠ 0 := by
      have : uQ < 0 := div_neg_of_neg_of_pos (by nlinarith only [ha, hx]) (mul_pos hs ha2x_pos)
      linarith only [this]
    have hcomb : (1 - uQ) * (((x0 - y) ^ 2 + h ^ 2) * (u - 1) * (u - uQ)) = 0 := by
      linear_combination (1 - uQ) * h3 - (u - uQ) * h1 + (u - 1) * h2
    exact (mul_eq_zero.mp hcomb).resolve_left huQ_ne1
  have hu1 : u = 1 := by
    have hpos : 0 < (x0 - y) ^ 2 + h ^ 2 := by positivity
    have h1 := (mul_eq_zero.mp hquad).resolve_right (sub_ne_zero.mpr hu_ne)
    have h2 := (mul_eq_zero.mp h1).resolve_left hpos.ne'
    linarith only [h2]
  rw [hu1, one_mul] at hXx hXy
  exact ⟨hkx, by dsimp only [x0, a] at hXx; linarith only [hXx], hXy⟩

-- Pure ℝ core 3a: Mixtilinear excircle center P and radius rho
private lemma pb015_core3_P
    {x y z r p h oy R px py rho : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : 0 < r) (hrho : 0 ≤ rho)
    (hsr2 : (x + y + z) * r ^ 2 = x * y * z)
    (hp : p = (y * (y + z) + x * (y - z)) / (y + z))
    (hh : h = 2 * (x + y + z) * r / (y + z))
    (hoy : oy = (y + z) * (x * (x + y + z) - y * z) / (4 * (x + y + z) * r))
    (hR_eq : R = (y + z) * (z + x) * (x + y) / (4 * (x + y + z) * r))
    (hAB_sq : p ^ 2 + h ^ 2 = (x + y) ^ 2)
    (hAC_sq : (p - (y + z)) ^ 2 + h ^ 2 = (z + x) ^ 2)
    (hOB_sq : ((y + z) / 2) ^ 2 + oy ^ 2 = R ^ 2)
    (hOA_sq : (p - (y + z) / 2) ^ 2 + (h - oy) ^ 2 = R ^ 2)
    (htAB : (px * h - py * p) ^ 2 = rho ^ 2 * (x + y) ^ 2)
    (htAC : ((px - (y + z)) * h - py * (p - (y + z))) ^ 2 = rho ^ 2 * (z + x) ^ 2)
    (hopp : (p * py - h * px) * ((p - (y + z)) * py - h * (px - (y + z))) < 0)
    (hPO : (px - (y + z) / 2) ^ 2 + (py - oy) ^ 2 = (R + rho) ^ 2) :
    0 < rho ∧
    px = p + ((z + x) * (x + y) / x ^ 2) * (y - p) ∧
    py = h + ((z + x) * (x + y) / x ^ 2) * (r - h) ∧
    rho = ((z + x) * (x + y) / x ^ 2) * r := by
  set a := y + z
  set b := z + x
  set c := x + y
  set s := x + y + z
  have ha : 0 < a := by dsimp only [a]; linarith only [hy, hz]
  have hb : 0 < b := by dsimp only [b]; linarith only [hz, hx]
  have hc : 0 < c := by dsimp only [c]; linarith only [hx, hy]
  have hs : 0 < s := by dsimp only [s]; linarith only [hx, hy, hz]
  set dB := p * py - h * px
  set dC := (p - a) * py - h * (px - a)
  have hdB2 : dB ^ 2 = (rho * c) ^ 2 := by dsimp only [dB]; linear_combination htAB
  have hdC2 : dC ^ 2 = (rho * b) ^ 2 := by dsimp only [dC]; linear_combination htAC
  have hrho_pos : 0 < rho := by
    by_contra h0
    have hr0 : rho = 0 := by linarith only [hrho, h0]
    rw [hr0, zero_mul, zero_pow two_ne_zero] at hdB2
    have hdB0 : dB = 0 := sq_eq_zero_iff.mp hdB2
    rw [hdB0, zero_mul] at hopp
    linarith only [hopp]
  have hdB_cases : dB = rho * c ∨ dB = -(rho * c) := sq_eq_sq_iff_eq_or_eq_neg.mp hdB2
  have hdC_cases : dC = rho * b ∨ dC = -(rho * b) := sq_eq_sq_iff_eq_or_eq_neg.mp hdC2
  have hcases : (dB = -(rho * c) ∧ dC = rho * b) ∨ (dB = rho * c ∧ dC = -(rho * b)) := by
    rcases hdB_cases with h1 | h1 <;> rcases hdC_cases with h2 | h2
    · exfalso; rw [h1, h2] at hopp
      nlinarith only [hopp, mul_pos (mul_pos hrho_pos hc) (mul_pos hrho_pos hb)]
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exfalso; rw [h1, h2] at hopp
      nlinarith only [hopp, mul_pos (mul_pos hrho_pos hc) (mul_pos hrho_pos hb)]
  have hP_from_d : ∀ (sgn : ℝ), dB = -sgn * (rho * c) → dC = sgn * (rho * b) →
      px = p + (sgn * rho / r) * (y - p) ∧ py = h + (sgn * rho / r) * (r - h) := by
    intro sgn h1 h2
    have hpy_eq : a * (h - py) = sgn * rho * (b + c) := by
      have : dC - dB = a * (h - py) := by dsimp only [dB, dC]; ring
      linarith only [this, h1, h2]
    have hpx_eq : a * h * (px - p) = sgn * rho * (a * c - p * (b + c)) := by
      have : (p - a) * dB - p * dC = a * h * (px - p) := by dsimp only [dB, dC]; ring
      linear_combination -this + (p - a) * h1 - p * h2
    constructor
    · rw [hh] at hpx_eq
      rw [hp] at hpx_eq ⊢
      have h1' : (2 * s * r) * (px - (y * a + x * (y - z)) / a) =
          sgn * rho * (a * c - (y * a + x * (y - z)) / a * (b + c)) := by
        have ha_cancel : a * (2 * s * r / a) = 2 * s * r := by field_simp [ha.ne']
        rwa [ha_cancel] at hpx_eq
      have h2' : a * c - (y * a + x * (y - z)) / a * (b + c) =
          2 * s * (y - (y * a + x * (y - z)) / a) := by
        field_simp [ha.ne']; dsimp only [a, b, c, s]; ring
      rw [h2'] at h1'
      field_simp [hs.ne', hr.ne'] at h1' ⊢
      linear_combination h1'
    · rw [hh] at hpy_eq ⊢
      field_simp [ha.ne', hr.ne'] at hpy_eq ⊢
      dsimp only [a, b, c, s] at hpy_eq ⊢
      linear_combination -hpy_eq
  obtain ⟨hIA_sq, hOI_sq⟩ := pb015_euler_and_IA hx hy hz hr hsr2 hh hoy hR_eq hAB_sq hAC_sq hOB_sq
  have hdot : 2 * ((p - a / 2) * (y - p) + (h - oy) * (r - h)) = -(x ^ 2 + r ^ 2 + 2 * R * r) := by
    linear_combination hOI_sq - hOA_sq - hIA_sq
  have hquad_P : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
      px = p + (sgn * rho / r) * (y - p) → py = h + (sgn * rho / r) * (r - h) →
      (sgn * rho / r) * ((sgn * rho / r) * x ^ 2 - (x ^ 2 + r ^ 2 + 2 * (1 + sgn) * R * r)) = 0 := by
    intro sgn hsgn hpx hpy
    set t := sgn * rho / r
    have hrho_t : rho = sgn * t * r := by
      dsimp only [t]
      calc rho = 1 * rho := by ring
        _ = sgn ^ 2 * rho := by rw [hsgn]
        _ = sgn * (sgn * rho / r) * r := by field_simp [hr.ne']; try ring
    rw [hpx, hpy, hrho_t] at hPO
    have h1 : t ^ 2 * ((y - p) ^ 2 + (r - h) ^ 2 - sgn ^ 2 * r ^ 2) +
        t * (2 * ((p - a / 2) * (y - p) + (h - oy) * (r - h)) - 2 * sgn * R * r) +
        ((p - a / 2) ^ 2 + (h - oy) ^ 2 - R ^ 2) = 0 := by
      linear_combination hPO
    rw [hOA_sq, hIA_sq, hdot, hsgn] at h1
    linear_combination h1
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ⟨hpx, hpy⟩ := hP_from_d 1 (by linarith only [h1]) (by linarith only [h2])
    have hq := hquad_P 1 (by ring) hpx hpy
    have ht_pos : 0 < 1 * rho / r := by positivity
    have hlin := (mul_eq_zero.mp hq).resolve_left ht_pos.ne'
    have ht_val : rho / r = b * c / x ^ 2 := by
      have hnum : x ^ 2 + r ^ 2 + 2 * (1 + 1) * R * r = b * c := by
        have h4Rr : 2 * (1 + 1) * R * r = a * b * c / s := by
          rw [hR_eq]; field_simp [hs.ne', hr.ne']; ring
        rw [h4Rr]; field_simp [hs.ne']
        have hsr2' : s * r ^ 2 = x * y * z := hsr2
        dsimp only [a, b, c, s] at hsr2' ⊢
        linear_combination hsr2'
      rw [one_mul, hnum] at hlin
      field_simp [hx.ne', hr.ne'] at hlin ⊢
      linarith only [hlin]
    rw [one_mul, ht_val] at hpx hpy
    exact ⟨hrho_pos, hpx, hpy, by field_simp [hr.ne'] at ht_val ⊢; linarith only [ht_val]⟩
  · exfalso
    have ⟨hpx, hpy⟩ := hP_from_d (-1) (by linarith only [h1]) (by linarith only [h2])
    have hq := hquad_P (-1) (by ring) hpx hpy
    have ht_neg : (-1) * rho / r < 0 := by
      rw [neg_one_mul, neg_div]; exact neg_lt_zero.mpr (div_pos hrho_pos hr)
    have hlin := (mul_eq_zero.mp hq).resolve_left ht_neg.ne
    have hneg1 : (-1 * rho / r) * x ^ 2 < 0 := mul_neg_of_neg_of_pos ht_neg (sq_pos_of_pos hx)
    have hneg : (-1 * rho / r) * x ^ 2 - (x ^ 2 + r ^ 2 + 2 * (1 + -1) * R * r) < 0 := by
      have h0 : 2 * (1 + -1) * R * r = 0 := by ring
      rw [h0]; nlinarith only [hneg1, sq_pos_of_pos hx, sq_pos_of_pos hr]
    linarith only [hlin, hneg]

-- Pure ℝ core 3b: Mixtilinear excircle touchpoint Y and collinearity with X0, K = (z, 0)
private lemma pb015_core3_Y
    {x y z r p h oy R px py rho yx yy : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : 0 < r) (hrho_pos : 0 < rho)
    (hsr2 : (x + y + z) * r ^ 2 = x * y * z)
    (hp : p = (y * (y + z) + x * (y - z)) / (y + z))
    (hh : h = 2 * (x + y + z) * r / (y + z))
    (hoy : oy = (y + z) * (x * (x + y + z) - y * z) / (4 * (x + y + z) * r))
    (hR_eq : R = (y + z) * (z + x) * (x + y) / (4 * (x + y + z) * r))
    (hpx : px = p + ((z + x) * (x + y) / x ^ 2) * (y - p))
    (hpy : py = h + ((z + x) * (x + y) / x ^ 2) * (r - h))
    (hrho_eq : rho = ((z + x) * (x + y) / x ^ 2) * r)
    (hPO : (px - (y + z) / 2) ^ 2 + (py - oy) ^ 2 = (R + rho) ^ 2)
    (hYO : (yx - (y + z) / 2) ^ 2 + (yy - oy) ^ 2 = R ^ 2)
    (hYP : (yx - px) ^ 2 + (yy - py) ^ 2 = rho ^ 2) :
    let a := y + z
    let lam := -(a * y * z) / (x * (4 * y * z + a * x))
    yx - z = lam * ((a - p) - z) ∧ yy - 0 = lam * (h - 0) := by
  set a := y + z
  set b := z + x
  set c := x + y
  set s := x + y + z
  have ha : 0 < a := by dsimp only [a]; linarith only [hy, hz]
  have hs : 0 < s := by dsimp only [s]; linarith only [hx, hy, hz]
  have hY_comb : (R + rho) * (yx - a / 2) = R * (px - a / 2) ∧
      (R + rho) * (yy - oy) = R * (py - oy) := by
    have hdot : (yx - a / 2) * (px - a / 2) + (yy - oy) * (py - oy) = R * (R + rho) := by
      have : (yx - px) ^ 2 + (yy - py) ^ 2 =
          ((yx - a / 2) ^ 2 + (yy - oy) ^ 2) + ((px - a / 2) ^ 2 + (py - oy) ^ 2) -
          2 * ((yx - a / 2) * (px - a / 2) + (yy - oy) * (py - oy)) := by ring
      linarith only [this, hPO, hYO, hYP]
    have hsq0 : ((R + rho) * (yx - a / 2) - R * (px - a / 2)) ^ 2 +
        ((R + rho) * (yy - oy) - R * (py - oy)) ^ 2 = 0 := by
      linear_combination (R + rho) ^ 2 * hYO + R ^ 2 * hPO - 2 * R * (R + rho) * hdot
    constructor <;> nlinarith only [hsq0]
  have hratio : 4 * y * z * R = a * x * rho := by
    rw [hrho_eq, hR_eq]
    have h1 : (4 * s * r * x ^ 2) *
        (4 * y * z * (a * b * c / (4 * s * r)) - a * x * (b * c / x ^ 2 * r)) =
        4 * a * b * c * x * (x * y * z - s * r ^ 2) := by
      field_simp [hs.ne', hr.ne', hx.ne']; try ring
    rw [hsr2, sub_self, mul_zero] at h1
    linarith only [(mul_eq_zero.mp h1).resolve_left (by positivity)]
  have hY_w : (4 * y * z + a * x) * (yx - a / 2) = a * x * (px - a / 2) ∧
      (4 * y * z + a * x) * (yy - oy) = a * x * (py - oy) := by
    constructor
    · have h1 : rho * ((4 * y * z + a * x) * (yx - a / 2) - a * x * (px - a / 2)) = 0 := by
        linear_combination 4 * y * z * hY_comb.1 + ((px - a / 2) - (yx - a / 2)) * hratio
      linarith only [(mul_eq_zero.mp h1).resolve_left hrho_pos.ne']
    · have h1 : rho * ((4 * y * z + a * x) * (yy - oy) - a * x * (py - oy)) = 0 := by
        linear_combination 4 * y * z * hY_comb.2 + ((py - oy) - (yy - oy)) * hratio
      linarith only [(mul_eq_zero.mp h1).resolve_left hrho_pos.ne']
  have hden_pos : 0 < 4 * y * z + a * x := by positivity
  have hden_x : x * (4 * y * z + a * x) ≠ 0 := mul_ne_zero hx.ne' hden_pos.ne'
  dsimp only
  constructor
  · have hYx_z : (4 * y * z + a * x) * (yx - z) = y * z * (y - z) := by
      have h1 : (4 * y * z + a * x) * (yx - z) =
          4 * y * z * (a / 2 - z) + a * x * (px - z) := by linear_combination hY_w.1
      rw [h1, hpx, hp]
      field_simp [ha.ne', hx.ne']
      dsimp only [a, b, c]; ring
    have hX0_z : a - p - z = x * (z - y) / a := by
      rw [hp]; field_simp [ha.ne']; dsimp only [a]; ring
    have hmul : (x * (4 * y * z + a * x)) * (yx - z) = -(a * y * z) * (a - p - z) := by
      rw [hX0_z]
      calc (x * (4 * y * z + a * x)) * (yx - z)
          = x * ((4 * y * z + a * x) * (yx - z)) := by ring
        _ = x * (y * z * (y - z)) := by rw [hYx_z]
        _ = -(a * y * z) * (x * (z - y) / a) := by field_simp [ha.ne']; ring
    calc yx - z = (x * (4 * y * z + a * x)) * (yx - z) / (x * (4 * y * z + a * x)) := by
          field_simp [hden_x]
      _ = -(a * y * z) * (a - p - z) / (x * (4 * y * z + a * x)) := by rw [hmul]
      _ = -(a * y * z) / (x * (4 * y * z + a * x)) * (a - p - z) := by ring
  · have hYy_eq : (4 * y * z + a * x) * yy = -2 * y * z * s * r / x := by
      have h1 : (4 * y * z + a * x) * yy = 4 * y * z * oy + a * x * py := by
        linear_combination hY_w.2
      rw [h1, hpy, hoy, hh]
      have h2 : (a * s * r * x ^ 2) *
          (4 * y * z * (a * (x * s - y * z) / (4 * s * r)) +
           a * x * (2 * s * r / a + b * c / x ^ 2 * (r - 2 * s * r / a)) -
           (-2 * y * z * s * r / x)) =
          y * z * a ^ 2 * (x * s - y * z) * x ^ 2 +
            a * x * (s * r ^ 2) * (2 * s * x ^ 2 + b * c * (a - 2 * s)) +
            2 * y * z * s * (s * r ^ 2) * a * x := by
        field_simp [ha.ne', hs.ne', hr.ne', hx.ne']; try ring
      have h3 : y * z * a ^ 2 * (x * s - y * z) * x ^ 2 +
          a * x * (s * r ^ 2) * (2 * s * x ^ 2 + b * c * (a - 2 * s)) +
          2 * y * z * s * (s * r ^ 2) * a * x = 0 := by
        rw [hsr2]; dsimp only [a, b, c, s]; ring
      rw [h3] at h2
      linarith only [(mul_eq_zero.mp h2).resolve_left (by positivity)]
    have hmul : (x * (4 * y * z + a * x)) * (yy - 0) = -(a * y * z) * (h - 0) := by
      rw [hh]
      calc (x * (4 * y * z + a * x)) * (yy - 0)
          = x * ((4 * y * z + a * x) * yy) := by ring
        _ = x * (-2 * y * z * s * r / x) := by rw [hYy_eq]
        _ = -(a * y * z) * (2 * s * r / a - 0) := by field_simp [ha.ne', hx.ne']; ring
    calc yy - 0 = (x * (4 * y * z + a * x)) * (yy - 0) / (x * (4 * y * z + a * x)) := by
          field_simp [hden_x]
      _ = -(a * y * z) * (h - 0) / (x * (4 * y * z + a * x)) := by rw [hmul]
      _ = -(a * y * z) / (x * (4 * y * z + a * x)) * (h - 0) := by ring

-- Helper set identities for Fin 3 triangle faces (zero simp_all)
private lemma img_compl_fin3_0 (A B C : ℝ²) :
    (![A, B, C] : Fin 3 → ℝ²) '' ({0}ᶜ : Set (Fin 3)) = {B, C} := by
  ext q; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; fin_cases i
    · exact absurd rfl hi
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

private lemma img_compl_fin3_1 (A B C : ℝ²) :
    (![A, B, C] : Fin 3 → ℝ²) '' ({1}ᶜ : Set (Fin 3)) = {A, C} := by
  ext q; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; fin_cases i
    · exact Or.inl rfl
    · exact absurd rfl hi
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

private lemma img_compl_fin3_2 (A B C : ℝ²) :
    (![A, B, C] : Fin 3 → ℝ²) '' ({2}ᶜ : Set (Fin 3)) = {A, B} := by
  ext q; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hi
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

-- Triangle coordinate setup Part 1: Frame, Ravi variables, and altitude feet H₀, E, F
private lemma pb015_setup_frame_and_feet
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (h_acute : AcuteAngled ⟨![A, B, C], tri⟩)
    (n_isosceles : [dist A B, dist A C, dist B C].Nodup)
    (H₀ : ℝ²) (hH₀ : H₀ = altitudeFoot ⟨![A, B, C], tri⟩ 0)
    (E : ℝ²) (hE : E = altitudeFoot ⟨![A, B, C], tri⟩ 1)
    (F : ℝ²) (hF : F = altitudeFoot ⟨![A, B, C], tri⟩ 2) :
    ∃ (u v : ℝ²) (x y z p h : ℝ),
      inner ℝ u u = 1 ∧ (v = rot90 u ∨ v = -rot90 u) ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < h ∧ y ≠ z ∧ y * z < x * (x + y + z) ∧
      p = (y * (y + z) + x * (y - z)) / (y + z) ∧
      p ^ 2 + h ^ 2 = (x + y) ^ 2 ∧
      (p - (y + z)) ^ 2 + h ^ 2 = (z + x) ^ 2 ∧
      (y + z) ^ 2 * h ^ 2 = 4 * (x + y + z) * x * y * z ∧
      inner ℝ (B - B) u = 0 ∧ inner ℝ (B - B) v = 0 ∧
      inner ℝ (C - B) u = y + z ∧ inner ℝ (C - B) v = 0 ∧
      inner ℝ (A - B) u = p ∧ inner ℝ (A - B) v = h ∧
      inner ℝ (H₀ - B) u = p ∧ inner ℝ (H₀ - B) v = 0 ∧
      inner ℝ (E - B) u = p + (x * (x + y + z) - y * z) / (z + x) ^ 2 * (y + z - p) ∧
      inner ℝ (E - B) v = h * (1 - (x * (x + y + z) - y * z) / (z + x) ^ 2) ∧
      inner ℝ (F - B) u = p * (1 - (x * (x + y + z) - y * z) / (x + y) ^ 2) ∧
      inner ℝ (F - B) v = h * (1 - (x * (x + y + z) - y * z) / (x + y) ^ 2) := by
  let T : Affine.Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
  have hAB : A ≠ B := tri.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAC : A ≠ C := tri.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hBC : B ≠ C := tri.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have ha_pos : 0 < dist B C := dist_pos.mpr hBC
  have hb_pos : 0 < dist A C := dist_pos.mpr hAC
  have hc_pos : 0 < dist A B := dist_pos.mpr hAB
  obtain ⟨a, ha_def⟩ : ∃ a, dist B C = a := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, dist A C = b := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c, dist A B = c := ⟨_, rfl⟩
  have ha : 0 < a := ha_def ▸ ha_pos
  have hb : 0 < b := hb_def ▸ hb_pos
  have hc : 0 < c := hc_def ▸ hc_pos
  have hbc_ne : c ≠ b := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n_isosceles
    rw [← hc_def, ← hb_def]; exact n_isosceles.1.1
  have hCB_norm : ‖C - B‖ = a := by rw [← dist_eq_norm, dist_comm, ha_def]
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ², u = a⁻¹ • (C - B) := ⟨_, rfl⟩
  have hu : inner ℝ u u = 1 := by
    rw [hu_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hCB_norm]
    field_simp [ha.ne']
  have hCu : inner ℝ (C - B) u = a := by
    have hCB : C - B = a • u := by rw [hu_def, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [hCB, inner_smul_left, RCLike.conj_to_real, hu, mul_one]
  have hCrot : inner ℝ (C - B) (rot90 u) = 0 := by
    have hCB : C - B = a • u := by rw [hu_def, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [hCB, inner_smul_left, RCLike.conj_to_real, inner_u_rot90, mul_zero]
  have hArot_ne : inner ℝ (A - B) (rot90 u) ≠ 0 := by
    intro h0
    have hA_mem : A ∈ affineSpan ℝ ({B, C} : Set ℝ²) := by
      rw [mem_line_iff_exists_smul]
      have hdecomp := decomp_onb_rot hu (A - B)
      rw [h0, zero_smul, add_zero] at hdecomp
      have hCB : B - C = (-a) • u := by
        rw [hu_def, smul_smul, neg_mul, mul_inv_cancel₀ ha.ne', neg_one_smul, neg_sub]
      refine ⟨1 - inner ℝ (A - B) u / a, ?_⟩
      have h1 : C - B = a • u := by rw [hu_def, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      calc A - C = (A - B) - (C - B) := by abel
        _ = inner ℝ (A - B) u • u - a • u := by rw [← hdecomp, h1]
        _ = (inner ℝ (A - B) u - a) • u := by module
        _ = (1 - inner ℝ (A - B) u / a) • ((-a) • u) := by
              rw [smul_smul]; congr 1; field_simp [ha.ne']; ring
        _ = (1 - inner ℝ (A - B) u / a) • (B - C) := by rw [hCB]
    have hnot := tri.notMem_affineSpan_diff (0 : Fin 3) Set.univ
    have hset : (![A, B, C] : Fin 3 → ℝ²) '' (Set.univ \ {(0 : Fin 3)}) = {B, C} := by
      rw [← Set.compl_eq_univ_diff]; exact img_compl_fin3_0 A B C
    rw [hset] at hnot; exact hnot hA_mem
  obtain ⟨v, hv_eq, hh_pos⟩ : ∃ v : ℝ², (v = rot90 u ∨ v = -rot90 u) ∧ 0 < inner ℝ (A - B) v := by
    rcases lt_or_gt_of_ne hArot_ne with hlt | hgt
    · exact ⟨-rot90 u, Or.inr rfl, by rw [inner_neg_right]; linarith only [hlt]⟩
    · exact ⟨rot90 u, Or.inl rfl, hgt⟩
  have hCv : inner ℝ (C - B) v = 0 := by
    rcases hv_eq with rfl | rfl
    · exact hCrot
    · rw [inner_neg_right, hCrot, neg_zero]
  have hBu : inner ℝ (B - B) u = 0 := by simp
  have hBv : inner ℝ (B - B) v = 0 := by simp
  obtain ⟨p, hp_def⟩ : ∃ p, inner ℝ (A - B) u = p := ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ : ∃ h, inner ℝ (A - B) v = h := ⟨_, rfl⟩
  have hh_pos' : 0 < h := hh_def ▸ hh_pos
  have hAB_sq : p ^ 2 + h ^ 2 = c ^ 2 := by
    have := dist_sq_coords2 hu hv_eq B A B
    rw [hc_def, hp_def, hh_def, hBu, hBv] at this; linarith only [this]
  have hAC_sq : (p - a) ^ 2 + h ^ 2 = b ^ 2 := by
    have := dist_sq_coords2 hu hv_eq B A C
    rw [hb_def, hp_def, hh_def, hCu, hCv] at this; linarith only [this]
  -- Acute inequalities -> x, y, z > 0 and x*s > y*z
  have hacute := Affine.Triangle.acuteAngled_iff_angle_lt.mp h_acute
  have hAngA : 0 < b ^ 2 + c ^ 2 - a ^ 2 := by
    have hp := inner_pos_of_angle_lt_pi_div_two hAC.symm hAB.symm hacute.2.2
    rw [inner_coords2 hu hv_eq B, hp_def, hh_def, hBu, hBv, hCu, hCv] at hp
    linarith only [hp, hAB_sq, hAC_sq]
  have hAngB : 0 < a ^ 2 + c ^ 2 - b ^ 2 := by
    have hp := inner_pos_of_angle_lt_pi_div_two hAB hBC.symm hacute.1
    rw [inner_coords2 hu hv_eq B, hp_def, hh_def, hBu, hBv, hCu, hCv] at hp
    linarith only [hp, hAB_sq, hAC_sq]
  have hAngC : 0 < a ^ 2 + b ^ 2 - c ^ 2 := by
    have hp := inner_pos_of_angle_lt_pi_div_two hBC hAC hacute.2.1
    rw [inner_coords2 hu hv_eq B, hp_def, hh_def, hBu, hBv, hCu, hCv] at hp
    linarith only [hp, hAB_sq, hAC_sq]
  set s := (a + b + c) / 2
  set x := s - a
  set y := s - b
  set z := s - c
  have hx : 0 < x := by
    dsimp only [x, s]
    have : a ^ 2 < (b + c) ^ 2 := by nlinarith only [hAngA, hb, hc]
    nlinarith only [this, ha, hb, hc]
  have hy : 0 < y := by
    dsimp only [y, s]
    have : b ^ 2 < (a + c) ^ 2 := by nlinarith only [hAngB, ha, hc]
    nlinarith only [this, ha, hb, hc]
  have hz : 0 < z := by
    dsimp only [z, s]
    have : c ^ 2 < (a + b) ^ 2 := by nlinarith only [hAngC, ha, hb]
    nlinarith only [this, ha, hb, hc]
  have ha_yz : a = y + z := by dsimp only [y, z, s]; ring
  have hb_zx : b = z + x := by dsimp only [z, x, s]; ring
  have hc_xy : c = x + y := by dsimp only [x, y, s]; ring
  have hyz_ne : y ≠ z := by intro heq; apply hbc_ne; linarith only [heq, hb_zx, hc_xy]
  have hxs_gt : y * z < x * (x + y + z) := by
    have : b ^ 2 + c ^ 2 - a ^ 2 = 2 * (x * (x + y + z) - y * z) := by
      rw [ha_yz, hb_zx, hc_xy]; ring
    linarith only [hAngA, this]
  have hp_eq : p = (y * (y + z) + x * (y - z)) / (y + z) := by
    have h2ap : 2 * a * p = a ^ 2 + c ^ 2 - b ^ 2 := by linarith only [hAB_sq, hAC_sq]
    rw [ha_yz, hb_zx, hc_xy] at h2ap
    have ha' : y + z ≠ 0 := by linarith only [hy, hz]
    field_simp [ha']; linear_combination h2ap / 2
  have hHeron : (y + z) ^ 2 * h ^ 2 = 4 * (x + y + z) * x * y * z := by
    have h1 : 4 * a ^ 2 * h ^ 2 = 4 * a ^ 2 * c ^ 2 - (a ^ 2 + c ^ 2 - b ^ 2) ^ 2 := by
      have h2ap : 2 * a * p = a ^ 2 + c ^ 2 - b ^ 2 := by linarith only [hAB_sq, hAC_sq]
      linear_combination 4 * a ^ 2 * hAB_sq - (2 * a * p + (a ^ 2 + c ^ 2 - b ^ 2)) * h2ap
    rw [ha_yz, hb_zx, hc_xy] at h1
    linear_combination h1 / 4
  have hface0 : affineSpan ℝ (Set.range (T.faceOpposite 0).points) = affineSpan ℝ ({B, C} : Set ℝ²) := by
    rw [Affine.Simplex.range_faceOpposite_points]; exact congrArg (affineSpan ℝ) (img_compl_fin3_0 A B C)
  have hface1 : affineSpan ℝ (Set.range (T.faceOpposite 1).points) = affineSpan ℝ ({A, C} : Set ℝ²) := by
    rw [Affine.Simplex.range_faceOpposite_points]; exact congrArg (affineSpan ℝ) (img_compl_fin3_1 A B C)
  have hface2 : affineSpan ℝ (Set.range (T.faceOpposite 2).points) = affineSpan ℝ ({A, B} : Set ℝ²) := by
    rw [Affine.Simplex.range_faceOpposite_points]; exact congrArg (affineSpan ℝ) (img_compl_fin3_2 A B C)
  have hH0_coords : inner ℝ (H₀ - B) u = p ∧ inner ℝ (H₀ - B) v = 0 := by
    have hmem : H₀ ∈ affineSpan ℝ ({B, C} : Set ℝ²) := by
      rw [← hface0, hH₀]; exact Affine.Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 0
    have horth : inner ℝ (B - C) (H₀ - A) = 0 := by
      have hm : H₀ ∈ T.altitude 0 := by rw [hH₀]; exact Affine.Simplex.altitudeFoot_mem_altitude T 0
      rw [Affine.Simplex.altitude_def, img_compl_fin3_0 A B C] at hm
      have hm1 : H₀ ∈ AffineSubspace.mk' (T.points 0) (affineSpan ℝ ({B, C} : Set ℝ²)).directionᗮ := hm.1
      rw [AffineSubspace.mem_mk'] at hm1
      exact mem_direction_pair_orth_iff.mp (by simpa [T, vsub_eq_sub] using hm1)
    have h1 := mem_line_det_zero2 (u := u) (v := v) B B C H₀ hmem
    rw [hBu, hBv, hCu, hCv] at h1
    rw [inner_coords2 hu hv_eq B, hBu, hBv, hCu, hCv, hp_def, hh_def] at horth
    have hvy : inner ℝ (H₀ - B) v = 0 := by
      have : inner ℝ (H₀ - B) v * (-a) = 0 := by linarith only [h1]
      exact (mul_eq_zero.mp this).resolve_right (by linarith only [ha])
    have hux : inner ℝ (H₀ - B) u = p := by
      have : (-a) * (inner ℝ (H₀ - B) u - p) = 0 := by linarith only [horth]
      linarith only [(mul_eq_zero.mp this).resolve_left (by linarith only [ha])]
    exact ⟨hux, hvy⟩
  have hm_eq : x * (x + y + z) - y * z = c ^ 2 - a * p := by
    have h2ap : 2 * a * p = a ^ 2 + c ^ 2 - b ^ 2 := by linarith only [hAB_sq, hAC_sq]
    rw [ha_yz, hb_zx, hc_xy] at h2ap
    rw [ha_yz, hc_xy]; linear_combination h2ap / 2
  have hE_coords : inner ℝ (E - B) u = p + (x * (x + y + z) - y * z) / (z + x) ^ 2 * (y + z - p) ∧
      inner ℝ (E - B) v = h * (1 - (x * (x + y + z) - y * z) / (z + x) ^ 2) := by
    have hmem : E ∈ affineSpan ℝ ({A, C} : Set ℝ²) := by
      rw [← hface1, hE]; exact Affine.Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 1
    have horth : inner ℝ (A - C) (E - B) = 0 := by
      have hm : E ∈ T.altitude 1 := by rw [hE]; exact Affine.Simplex.altitudeFoot_mem_altitude T 1
      rw [Affine.Simplex.altitude_def, img_compl_fin3_1 A B C] at hm
      have hm1 : E ∈ AffineSubspace.mk' (T.points 1) (affineSpan ℝ ({A, C} : Set ℝ²)).directionᗮ := hm.1
      rw [AffineSubspace.mem_mk'] at hm1
      exact mem_direction_pair_orth_iff.mp (by simpa [T, vsub_eq_sub] using hm1)
    have h1 := mem_line_det_zero2 (u := u) (v := v) B A C E hmem
    rw [hp_def, hh_def, hCu, hCv] at h1
    rw [inner_coords2 hu hv_eq B, hp_def, hh_def, hBu, hBv, hCu, hCv] at horth
    have hEx_b2 : b ^ 2 * inner ℝ (E - B) u = a * h ^ 2 := by
      linear_combination h * h1 + (p - a) * horth - inner ℝ (E - B) u * hAC_sq
    have hEy_b2 : b ^ 2 * inner ℝ (E - B) v = a * h * (a - p) := by
      linear_combination -(p - a) * h1 + h * horth - inner ℝ (E - B) v * hAC_sq
    have hb_ne : z + x ≠ 0 := by linarith only [hx, hz]
    constructor
    · field_simp [hb_ne]
      rw [hm_eq, ← ha_yz, ← hb_zx]
      linear_combination hEx_b2 + (a - p) * hAB_sq + p * hAC_sq
    · field_simp [hb_ne]
      rw [hm_eq, ← hb_zx]
      linear_combination hEy_b2 + h * (hAC_sq - hAB_sq)
  have hF_coords : inner ℝ (F - B) u = p * (1 - (x * (x + y + z) - y * z) / (x + y) ^ 2) ∧
      inner ℝ (F - B) v = h * (1 - (x * (x + y + z) - y * z) / (x + y) ^ 2) := by
    have hmem : F ∈ affineSpan ℝ ({A, B} : Set ℝ²) := by
      rw [← hface2, hF]; exact Affine.Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 2
    have horth : inner ℝ (A - B) (F - C) = 0 := by
      have hm : F ∈ T.altitude 2 := by rw [hF]; exact Affine.Simplex.altitudeFoot_mem_altitude T 2
      rw [Affine.Simplex.altitude_def, img_compl_fin3_2 A B C] at hm
      have hm1 : F ∈ AffineSubspace.mk' (T.points 2) (affineSpan ℝ ({A, B} : Set ℝ²)).directionᗮ := hm.1
      rw [AffineSubspace.mem_mk'] at hm1
      exact mem_direction_pair_orth_iff.mp (by simpa [T, vsub_eq_sub] using hm1)
    have h1 := mem_line_det_zero2 (u := u) (v := v) B A B F hmem
    rw [hp_def, hh_def, hBu, hBv] at h1
    rw [inner_coords2 hu hv_eq B, hp_def, hh_def, hBu, hBv, hCu, hCv] at horth
    have hFx_c2 : c ^ 2 * inner ℝ (F - B) u = a * p ^ 2 := by
      linear_combination h * h1 + p * horth - inner ℝ (F - B) u * hAB_sq
    have hFy_c2 : c ^ 2 * inner ℝ (F - B) v = a * p * h := by
      linear_combination -p * h1 + h * horth - inner ℝ (F - B) v * hAB_sq
    have hc_ne : x + y ≠ 0 := by linarith only [hx, hy]
    constructor
    · field_simp [hc_ne]; rw [hm_eq, ← hc_xy]; linear_combination hFx_c2
    · field_simp [hc_ne]; rw [hm_eq, ← hc_xy]; linear_combination hFy_c2
  exact ⟨u, v, x, y, z, p, h, hu, hv_eq, hx, hy, hz, hh_pos', hyz_ne, hxs_gt, hp_eq,
    hc_xy ▸ hAB_sq, ha_yz ▸ hb_zx ▸ hAC_sq, hHeron, hBu, hBv, ha_yz ▸ hCu, hCv,
    hp_def, hh_def, hH0_coords.1, hH0_coords.2, hE_coords.1, hE_coords.2, hF_coords.1, hF_coords.2⟩

-- Triangle coordinate setup Part 2: Incenter I, touchpoint D, circumcenter O, and radii r, R
private lemma pb015_setup_centers
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (D : ℝ²) (hD : D = touchpoint ⟨![A, B, C], tri⟩ ∅ 0)
    (I : ℝ²) (hI : I = incenter ⟨![A, B, C], tri⟩)
    (O : ℝ²) (hO : O = circumcenter ⟨![A, B, C], tri⟩)
    {u v : ℝ²} {x y z p h : ℝ}
    (hu : inner ℝ u u = 1) (hv_eq : v = rot90 u ∨ v = -rot90 u)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hh_pos : 0 < h)
    (hAB_sq : p ^ 2 + h ^ 2 = (x + y) ^ 2)
    (hAC_sq : (p - (y + z)) ^ 2 + h ^ 2 = (z + x) ^ 2)
    (hHeron : (y + z) ^ 2 * h ^ 2 = 4 * (x + y + z) * x * y * z)
    (hBu : inner ℝ (B - B) u = 0) (hBv : inner ℝ (B - B) v = 0)
    (hCu : inner ℝ (C - B) u = y + z) (hCv : inner ℝ (C - B) v = 0)
    (hp_def : inner ℝ (A - B) u = p) (hh_def : inner ℝ (A - B) v = h) :
    ∃ (r oy R : ℝ),
      0 < r ∧ 0 < R ∧
      (x + y + z) * r ^ 2 = x * y * z ∧
      h = 2 * (x + y + z) * r / (y + z) ∧
      oy = (y + z) * (x * (x + y + z) - y * z) / (4 * (x + y + z) * r) ∧
      R = (y + z) * (z + x) * (x + y) / (4 * (x + y + z) * r) ∧
      (⟨![A, B, C], tri⟩ : Affine.Triangle ℝ ℝ²).inradius = r ∧
      (⟨![A, B, C], tri⟩ : Affine.Triangle ℝ ℝ²).circumradius = R ∧
      ((y + z) / 2) ^ 2 + oy ^ 2 = R ^ 2 ∧
      (p - (y + z) / 2) ^ 2 + (h - oy) ^ 2 = R ^ 2 ∧
      inner ℝ (I - B) u = y ∧ inner ℝ (I - B) v = r ∧
      inner ℝ (D - B) u = y ∧ inner ℝ (D - B) v = 0 ∧
      inner ℝ (O - B) u = (y + z) / 2 ∧ inner ℝ (O - B) v = oy := by
  let T : Affine.Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
  set a := y + z
  set b := z + x
  set c := x + y
  set s := x + y + z
  have ha : 0 < a := by dsimp only [a]; linarith only [hy, hz]
  have hb : 0 < b := by dsimp only [b]; linarith only [hz, hx]
  have hc : 0 < c := by dsimp only [c]; linarith only [hx, hy]
  have hs : 0 < s := by dsimp only [s]; linarith only [hx, hy, hz]
  have hface0 : affineSpan ℝ (Set.range (T.faceOpposite 0).points) = affineSpan ℝ ({B, C} : Set ℝ²) := by
    rw [Affine.Simplex.range_faceOpposite_points]; exact congrArg (affineSpan ℝ) (img_compl_fin3_0 A B C)
  have hface1 : affineSpan ℝ (Set.range (T.faceOpposite 1).points) = affineSpan ℝ ({A, C} : Set ℝ²) := by
    rw [Affine.Simplex.range_faceOpposite_points]; exact congrArg (affineSpan ℝ) (img_compl_fin3_1 A B C)
  have hface2 : affineSpan ℝ (Set.range (T.faceOpposite 2).points) = affineSpan ℝ ({A, B} : Set ℝ²) := by
    rw [Affine.Simplex.range_faceOpposite_points]; exact congrArg (affineSpan ℝ) (img_compl_fin3_2 A B C)
  -- Incenter I, inradius r, touchpoint D
  obtain ⟨r, hr_def⟩ : ∃ r, T.inradius = r := ⟨_, rfl⟩
  have hr : 0 < r := hr_def ▸ T.inradius_pos
  have hI_signs : 0 < inner ℝ (I - B) v ∧
      p * inner ℝ (I - B) v - h * inner ℝ (I - B) u < 0 ∧
      0 < (p - a) * inner ℝ (I - B) v - h * (inner ℝ (I - B) u - a) := by
    have haff : I = Finset.univ.affineCombination ℝ T.points (T.excenterWeights ∅) := by
      rw [hI]; exact T.incenter_eq_affineCombination
    have hsum : ∑ i : Fin 3, T.excenterWeights ∅ i = 1 :=
      T.excenterExists_empty.sum_excenterWeights_eq_one
    have hw0 : 0 < T.excenterWeights ∅ 0 := T.excenterWeights_empty_pos 0
    have hw1 : 0 < T.excenterWeights ∅ 1 := T.excenterWeights_empty_pos 1
    have hw2 : 0 < T.excenterWeights ∅ 2 := T.excenterWeights_empty_pos 2
    have hIB : I - B = T.excenterWeights ∅ 0 • (A - B) + T.excenterWeights ∅ 2 • (C - B) := by
      rw [haff, Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ hsum B,
          vadd_eq_add, add_sub_cancel_right, Finset.weightedVSubOfPoint_apply]
      rw [Fin.sum_univ_three]
      simp [T, vsub_eq_sub]
    have hIu : inner ℝ (I - B) u = T.excenterWeights ∅ 0 * p + T.excenterWeights ∅ 2 * a := by
      rw [hIB, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, hp_def, hCu]
    have hIv : inner ℝ (I - B) v = T.excenterWeights ∅ 0 * h := by
      rw [hIB, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, hh_def, hCv, mul_zero, add_zero]
    have hsum3 : T.excenterWeights ∅ 0 + T.excenterWeights ∅ 1 + T.excenterWeights ∅ 2 = 1 := by
      rw [Fin.sum_univ_three] at hsum; linarith only [hsum]
    refine ⟨by rw [hIv]; positivity, ?_, ?_⟩
    · rw [hIu, hIv]
      have : p * (T.excenterWeights ∅ 0 * h) -
          h * (T.excenterWeights ∅ 0 * p + T.excenterWeights ∅ 2 * a) =
          -(T.excenterWeights ∅ 2 * a * h) := by ring
      rw [this]; exact neg_lt_zero.mpr (by positivity)
    · rw [hIu, hIv]
      have : (p - a) * (T.excenterWeights ∅ 0 * h) -
          h * (T.excenterWeights ∅ 0 * p + T.excenterWeights ∅ 2 * a - a) =
          T.excenterWeights ∅ 1 * a * h := by
        linear_combination -a * h * hsum3
      rw [this]; positivity
  have ht0 := (T.isTangentAt_insphere_touchpoint 0).isTangent
  have ht1 := (T.isTangentAt_insphere_touchpoint 1).isTangent
  have ht2 := (T.isTangentAt_insphere_touchpoint 2).isTangent
  rw [hface0] at ht0; rw [hface1] at ht1; rw [hface2] at ht2
  have hins_c : T.insphere.center = I := hI.symm
  have hins_r : T.insphere.radius = r := hr_def
  have hIv : inner ℝ (I - B) v = r := by
    have h0 := (isTangent_pair_eq hu hv_eq B B C ht0).2
    rw [hins_c, hins_r, hBu, hBv, hCu, hCv] at h0
    have hsq : a ^ 2 * (inner ℝ (I - B) v - r) * (inner ℝ (I - B) v + r) = 0 := by
      linear_combination h0
    have h1 := (mul_eq_zero.mp hsq).resolve_right (by linarith only [hI_signs.1, hr])
    linarith only [(mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha.ne')]
  have hdB_I : p * r - h * inner ℝ (I - B) u = -(r * c) := by
    have h2 := (isTangent_pair_eq hu hv_eq B B A (by rw [Set.pair_comm]; exact ht2)).2
    rw [hins_c, hins_r, hBu, hBv, hp_def, hh_def, hIv] at h2
    have hsq : (p * r - h * inner ℝ (I - B) u) ^ 2 = (r * c) ^ 2 := by
      linear_combination h2 + r ^ 2 * hAB_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exfalso; rw [hIv] at hI_signs; linarith only [hpos, hI_signs.2.1, mul_pos hr hc]
    · exact hneg
  have hdC_I : (p - a) * r - h * (inner ℝ (I - B) u - a) = r * b := by
    have h1 := (isTangent_pair_eq hu hv_eq B C A (by rw [Set.pair_comm]; exact ht1)).2
    rw [hins_c, hins_r, hCu, hCv, hp_def, hh_def, hIv] at h1
    have hsq : ((p - a) * r - h * (inner ℝ (I - B) u - a)) ^ 2 = (r * b) ^ 2 := by
      linear_combination h1 + r ^ 2 * hAC_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact hpos
    · exfalso; rw [hIv] at hI_signs; linarith only [hneg, hI_signs.2.2, mul_pos hr hb]
  have hah : a * h = 2 * s * r := by
    have hsum : a * h - a * r = r * (b + c) := by linear_combination hdC_I - hdB_I
    dsimp only [a, b, c, s] at hsum ⊢; linear_combination hsum
  have hh_eq : h = 2 * s * r / a := by
    field_simp [ha.ne']; linarith only [hah]
  have h2ap : 2 * a * p = a ^ 2 + c ^ 2 - b ^ 2 := by linear_combination hAB_sq - hAC_sq
  have hIu : inner ℝ (I - B) u = y := by
    have h1 : a * h * inner ℝ (I - B) u = r * (a * p + a * c) := by
      linear_combination -a * hdB_I
    rw [hah] at h1
    have hap_ac : 2 * (a * p + a * c) = 4 * s * y := by
      dsimp only [a, b, c, s] at h2ap ⊢; linear_combination h2ap
    have h2 : 2 * s * r * (inner ℝ (I - B) u - y) = 0 := by
      linear_combination h1 + (r / 2) * hap_ac
    linarith only [(mul_eq_zero.mp h2).resolve_left (by positivity)]
  have hsr2 : s * r ^ 2 = x * y * z := by
    have h1 : 4 * s ^ 2 * r ^ 2 = 4 * s * x * y * z := by
      linear_combination hHeron - (a * h + 2 * s * r) * hah
    have h2 : (4 * s) * (s * r ^ 2 - x * y * z) = 0 := by linear_combination h1
    linarith only [(mul_eq_zero.mp h2).resolve_left (by positivity)]
  have hD_coords : inner ℝ (D - B) u = y ∧ inner ℝ (D - B) v = 0 := by
    have hD_mem : D ∈ affineSpan ℝ ({B, C} : Set ℝ²) := by
      rw [← hface0, hD]; exact T.touchpoint_mem_affineSpan ∅ 0
    have h1 := mem_line_det_zero2 (u := u) (v := v) B B C D hD_mem
    rw [hBu, hBv, hCu, hCv] at h1
    have hDv : inner ℝ (D - B) v = 0 := by
      have : inner ℝ (D - B) v * (-a) = 0 := by linarith only [h1]
      exact (mul_eq_zero.mp this).resolve_right (by linarith only [ha])
    have hD_sph : dist D I = r := by
      rw [dist_comm, hI, hD, ← hr_def]; exact T.dist_incenter 0
    have hsq := dist_sq_coords2 hu hv_eq B D I
    rw [hD_sph, hIu, hIv, hDv] at hsq
    have hDu_sq : (inner ℝ (D - B) u - y) ^ 2 = 0 := by linarith only [hsq]
    exact ⟨by linarith only [sq_eq_zero_iff.mp hDu_sq], hDv⟩
  -- Circumcenter O and circumradius R
  obtain ⟨R, hR_def⟩ : ∃ R, T.circumradius = R := ⟨_, rfl⟩
  have hR : 0 < R := hR_def ▸ T.circumradius_pos
  have hOB : dist B O = R := by rw [hO, ← hR_def]; exact T.dist_circumcenter_eq_circumradius 1
  have hOC : dist C O = R := by rw [hO, ← hR_def]; exact T.dist_circumcenter_eq_circumradius 2
  have hOA : dist A O = R := by rw [hO, ← hR_def]; exact T.dist_circumcenter_eq_circumradius 0
  have hOB2 : inner ℝ (O - B) u ^ 2 + inner ℝ (O - B) v ^ 2 = R ^ 2 := by
    have := dist_sq_coords2 hu hv_eq B B O
    rw [hOB, hBu, hBv] at this; linarith only [this]
  have hOC2 : (a - inner ℝ (O - B) u) ^ 2 + inner ℝ (O - B) v ^ 2 = R ^ 2 := by
    have := dist_sq_coords2 hu hv_eq B C O
    rw [hOC, hCu, hCv] at this; linarith only [this]
  have hOA2 : (p - inner ℝ (O - B) u) ^ 2 + (h - inner ℝ (O - B) v) ^ 2 = R ^ 2 := by
    have := dist_sq_coords2 hu hv_eq B A O
    rw [hOA, hp_def, hh_def] at this; linarith only [this]
  have hOu : inner ℝ (O - B) u = a / 2 := by
    have : a * (a - 2 * inner ℝ (O - B) u) = 0 := by linear_combination hOC2 - hOB2
    have h1 := (mul_eq_zero.mp this).resolve_left ha.ne'
    linarith only [h1]
  obtain ⟨oy, hoy_def⟩ : ∃ oy, inner ℝ (O - B) v = oy := ⟨_, rfl⟩
  have hOB_sq : (a / 2) ^ 2 + oy ^ 2 = R ^ 2 := by rw [hOu, hoy_def] at hOB2; exact hOB2
  have hOA_sq : (p - a / 2) ^ 2 + (h - oy) ^ 2 = R ^ 2 := by rw [hOu, hoy_def] at hOA2; exact hOA2
  have hoy_eq : oy = a * (x * s - y * z) / (4 * s * r) := by
    have h1 : 2 * h * oy = c ^ 2 - a * p := by
      linear_combination hAB_sq - hOA_sq + hOB_sq
    have h2 : c ^ 2 - a * p = x * s - y * z := by
      dsimp only [a, b, c, s] at h2ap ⊢; linear_combination -h2ap / 2
    rw [h2, hh_eq] at h1
    field_simp [ha.ne', hs.ne', hr.ne'] at h1 ⊢; linarith only [h1]
  have hR_eq : R = a * b * c / (4 * s * r) := by
    have hbc_id : b * c = x * s + y * z := by dsimp only [b, c, s]; ring
    have hsq : R ^ 2 = (a * b * c / (4 * s * r)) ^ 2 := by
      rw [← hOB_sq, hoy_eq]
      have hmul : (16 * s ^ 2 * r ^ 2) *
          ((a / 2) ^ 2 + (a * (x * s - y * z) / (4 * s * r)) ^ 2 -
           (a * b * c / (4 * s * r)) ^ 2) = 0 := by
        have h1 : (16 * s ^ 2 * r ^ 2) *
            ((a / 2) ^ 2 + (a * (x * s - y * z) / (4 * s * r)) ^ 2 -
             (a * b * c / (4 * s * r)) ^ 2) =
            a ^ 2 * (4 * s * (s * r ^ 2) + (x * s - y * z) ^ 2 - (b * c) ^ 2) := by
          field_simp [hs.ne', hr.ne']; ring
        rw [h1, hsr2, hbc_id]; ring
      linarith only [(mul_eq_zero.mp hmul).resolve_left (by positivity)]
    have hpos : 0 < a * b * c / (4 * s * r) := by positivity
    have hfac : (R - a * b * c / (4 * s * r)) * (R + a * b * c / (4 * s * r)) = 0 := by
      linear_combination hsq
    linarith only [(mul_eq_zero.mp hfac).resolve_right (by linarith only [hR, hpos])]
  exact ⟨r, oy, R, hr, hR, hsr2, hh_eq, hoy_eq, hR_eq, hr_def, hR_def, hOB_sq, hOA_sq,
    hIu, hIv, hD_coords.1, hD_coords.2, hOu, hoy_def⟩

theorem PBAdvanced015
    -- a triangle ABC
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    -- ABC is acute
    (h_acute : AcuteAngled ⟨![A, B, C], tri⟩)
    -- ABC is non-isosceles
    (n_isosceles : [dist A B, dist A C, dist B C].Nodup )
    (H₀ : ℝ²) (hH₀ : H₀ = altitudeFoot ⟨![A, B, C], tri⟩ 0) -- H₀ is the foot from A
    (E : ℝ²) (hE : E = altitudeFoot ⟨![A, B, C], tri⟩ 1) -- E is the foot from B
    (F : ℝ²) (hF : F = altitudeFoot ⟨![A, B, C], tri⟩ 2) -- F is the foot from C
    -- Let $D$ be the point where the incircle of $\triangle ABC$ is tangent to side $ BC $.
    (D : ℝ²) (hD : D = touchpoint ⟨![A, B, C], tri⟩ ∅ 0)
    (I : ℝ²) (hI : I = incenter ⟨![A, B, C], tri⟩) -- I is the incenter
    (O : ℝ²) (hO : O = circumcenter ⟨![A, B, C], tri⟩) -- O is the circumcenter
    -- Let $K$ be the intersection of line $IO$ and line $BC$.
    (K : ℝ²) (hK : Collinear ℝ {K, I, O} ∧ Collinear ℝ {K, B, C})
    -- We denote the circumcircle of ABC as ω
    (ω : Sphere ℝ²) (hω : ω = circumsphere ⟨![A, B, C], tri⟩)
    -- Let $Q$ be the point where the ray $IH_0$ intersects the circumcircle of $\triangle ABC$ again.
    (Q : ℝ²) (hQ : Q ∈ ray I H₀ ∩ ω)
    -- Let $X$ be the point where the line $ QD $ intersects the circumcircle of $\triangle ABC$ at a point other than $Q$.
    (X : ℝ²) (hX : X ≠ Q ∧ X ∈ (affineSpan ℝ {Q, D} ∩ ω : Set ℝ²))
    -- Let $Y$ be the point where the circle that touches rays $AB$, $AC$, and is also externally tangent to the circumcircle of $\triangle ABC$, touches the circumcircle of $ \triangle ABC$.
    (Y : ℝ²) (ωY : Sphere ℝ²) (hY :
      ωY.IsTangent (affineSpan ℝ {A, B}) ∧
      ωY.IsTangent (affineSpan ℝ {A, C}) ∧
      ωY.IsExtTangentAt ω Y ∧
      (affineSpan ℝ {A, ωY.center}).SOppSide B C) -- ensure ωY is in the angle BAC
    -- $EF$ is tangent to the incircle of $ \triangle ABC$
    (h : (insphere ⟨![A, B, C], tri⟩).IsTangent (affineSpan ℝ {E, F}))
    -- then $X$, $Y$, and $K$ are collinear.
    : Collinear ℝ {X, Y, K} := by
  obtain ⟨u, v, x, y, z, p, h_alt, hu, hv, hx, hy, hz, hh_pos, hyz_ne, hxs_gt, hp_eq,
    hAB_sq, hAC_sq, hHeron, hBu, hBv, hCu, hCv, hAu, hAv, hH0u, hH0v, hEu, hEv, hFu, hFv⟩ :=
    pb015_setup_frame_and_feet A B C tri h_acute n_isosceles H₀ hH₀ E hE F hF
  obtain ⟨r, oy, R, hr, hR, hsr2, hh_eq, hoy_eq, hR_eq, hr_def, hR_def, hOB_sq, hOA_sq,
    hIu, hIv, hDu, hDv, hOu, hOv⟩ :=
    pb015_setup_centers A B C tri D hD I hI O hO hu hv hx hy hz hh_pos hAB_sq hAC_sq hHeron
      hBu hBv hCu hCv hAu hAv
  -- Core 1: tangency of EF to insphere -> cond = 0, oy = r/2, a - 2*x > 0
  have htang_EF := (isTangent_pair_eq hu hv B E F h).2
  have hins_c : (insphere ⟨![A, B, C], tri⟩).center = I := hI.symm
  have hins_r : (insphere ⟨![A, B, C], tri⟩).radius = r := hr_def
  rw [hins_c, hins_r, hIu, hIv] at htang_EF
  obtain ⟨hcond, hoy_r2, ha2x_pos⟩ :=
    pb015_core1 hx hy hz hr hyz_ne hxs_gt hsr2 hh_eq hoy_eq hR_eq hAB_sq hAC_sq hOB_sq hOA_sq
      hEu hEv hFu hFv htang_EF
  -- Core 2: K = (z, 0), X = (a - p, h_alt)
  have hω_c : ω.center = O := by rw [hω, Affine.Simplex.circumsphere_center, hO]
  have hω_r : ω.radius = R := by rw [hω, Affine.Simplex.circumsphere_radius, hR_def]
  have hR2 : R ^ 2 = ((y + z) / 2) ^ 2 + (r / 2) ^ 2 := by
    rw [hoy_r2] at hOB_sq; linarith only [hOB_sq]
  have hKv : inner ℝ (K - B) v = 0 := by
    have hd := collinear_det_zero2 (u := u) (v := v) B K B C hK.2
    rw [hBu, hBv, hCu, hCv] at hd
    have h1 : inner ℝ (K - B) v * (0 - (y + z)) = 0 := by linarith only [hd]
    exact (mul_eq_zero.mp h1).resolve_right (by linarith only [hy, hz])
  have hK_col : (inner ℝ (K - B) u - (y + z) / 2) * (r - oy) = (0 - oy) * (y - (y + z) / 2) := by
    have hd := collinear_det_zero2 (u := u) (v := v) B K I O hK.1
    rw [hKv, hIu, hIv, hOu, hOv] at hd; exact hd
  have hQ_ray : ∃ t : ℝ, 0 ≤ t ∧ inner ℝ (Q - B) u = y + t * (p - y) ∧
      inner ℝ (Q - B) v = r * (1 - t) := by
    obtain ⟨t, ht, hQt⟩ := hQ.1
    refine ⟨t, ht, ?_, ?_⟩
    · have hQB : Q - B = (I - B) + t • (H₀ - I) := by
        rw [← hQt, AffineMap.lineMap_apply_module]; module
      rw [hQB, inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_sub_eq B u H₀ I,
          hIu, hH0u]
    · have hQB : Q - B = (I - B) + t • (H₀ - I) := by
        rw [← hQt, AffineMap.lineMap_apply_module]; module
      rw [hQB, inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_sub_eq B v H₀ I,
          hIv, hH0v]; ring
  have hQ_circ : (inner ℝ (Q - B) u - (y + z) / 2) ^ 2 + (inner ℝ (Q - B) v - oy) ^ 2 = R ^ 2 := by
    have hmem : dist Q O = R := by
      have hQ2 : Q ∈ Metric.sphere ω.center ω.radius := hQ.2
      rwa [Metric.mem_sphere, hω_c, hω_r] at hQ2
    have hsq := dist_sq_coords2 hu hv B Q O
    rw [hmem, hOu, hOv] at hsq; linarith only [hsq]
  have hX_ne : (inner ℝ (X - B) u - inner ℝ (Q - B) u) ^ 2 +
      (inner ℝ (X - B) v - inner ℝ (Q - B) v) ^ 2 ≠ 0 := by
    rw [← dist_sq_coords2 hu hv B X Q]
    exact pow_ne_zero 2 (dist_ne_zero.mpr hX.1)
  have hX_line : (inner ℝ (X - B) u - y) * (inner ℝ (Q - B) v - 0) =
      (inner ℝ (X - B) v - 0) * (inner ℝ (Q - B) u - y) := by
    have hd := mem_line_det_zero2 (u := u) (v := v) B Q D X hX.2.1
    rw [hDu, hDv] at hd; exact hd
  have hX_circ : (inner ℝ (X - B) u - (y + z) / 2) ^ 2 + (inner ℝ (X - B) v - oy) ^ 2 = R ^ 2 := by
    have hmem : dist X O = R := by
      have hX2 : X ∈ Metric.sphere ω.center ω.radius := hX.2.2
      rwa [Metric.mem_sphere, hω_c, hω_r] at hX2
    have hsq := dist_sq_coords2 hu hv B X O
    rw [hmem, hOu, hOv] at hsq; linarith only [hsq]
  obtain ⟨hKu, hXu, hXv⟩ := pb015_core2 hx hy hz hr hsr2 hcond ha2x_pos hp_eq hh_eq hoy_r2 hR2
    hOA_sq hK_col hQ_ray hQ_circ hX_ne hX_line hX_circ
  -- Core 3: Y coordinates and Y - K = lam • (X - K)
  have htAB_raw := isTangent_pair_eq hu hv B B A (by rw [Set.pair_comm]; exact hY.1)
  have hrho : 0 ≤ ωY.radius := htAB_raw.1
  have htAB : (inner ℝ (ωY.center - B) u * h_alt - inner ℝ (ωY.center - B) v * p) ^ 2 =
      ωY.radius ^ 2 * (x + y) ^ 2 := by
    have h1 := htAB_raw.2
    rw [hBu, hBv, hAu, hAv] at h1
    rw [show (p - 0) ^ 2 + (h_alt - 0) ^ 2 = (x + y) ^ 2 by linarith only [hAB_sq]] at h1
    linear_combination h1
  have htAC : ((inner ℝ (ωY.center - B) u - (y + z)) * h_alt -
      inner ℝ (ωY.center - B) v * (p - (y + z))) ^ 2 = ωY.radius ^ 2 * (z + x) ^ 2 := by
    have h1 := (isTangent_pair_eq hu hv B C A (by rw [Set.pair_comm]; exact hY.2.1)).2
    rw [hCu, hCv, hAu, hAv] at h1
    rw [show (p - (y + z)) ^ 2 + (h_alt - 0) ^ 2 = (z + x) ^ 2 by linarith only [hAC_sq]] at h1
    linear_combination h1
  have hABC_not_col : ¬Collinear ℝ ({A, B, C} : Set ℝ²) := by
    intro hcol
    have hd := collinear_det_zero2 (u := u) (v := v) B A B C hcol
    rw [hAu, hAv, hBu, hBv, hCu, hCv] at hd
    have hmul : h_alt * (y + z) = 0 := by linarith only [hd]
    have hpos : 0 < h_alt * (y + z) := by positivity
    linarith only [hmul, hpos]
  have hopp : (p * inner ℝ (ωY.center - B) v - h_alt * inner ℝ (ωY.center - B) u) *
      ((p - (y + z)) * inner ℝ (ωY.center - B) v - h_alt * (inner ℝ (ωY.center - B) u - (y + z))) < 0 := by
    have hs := sOppSide_cross_neg hu hv B A ωY.center B C hABC_not_col hY.2.2.2
    rw [hAu, hAv, hBu, hBv, hCu, hCv] at hs
    convert hs using 1; ring
  have hPO : (inner ℝ (ωY.center - B) u - (y + z) / 2) ^ 2 +
      (inner ℝ (ωY.center - B) v - oy) ^ 2 = (R + ωY.radius) ^ 2 := by
    have hd := hY.2.2.1.isExtTangent.dist_center
    rw [hω_c, hω_r] at hd
    have hsq := dist_sq_coords2 hu hv B ωY.center O
    rw [hd, hOu, hOv] at hsq; linear_combination -hsq
  have hYO : (inner ℝ (Y - B) u - (y + z) / 2) ^ 2 +
      (inner ℝ (Y - B) v - oy) ^ 2 = R ^ 2 := by
    have hmem : Y ∈ ω := hY.2.2.1.mem_right
    rw [EuclideanGeometry.mem_sphere, hω_c, hω_r] at hmem
    have hsq := dist_sq_coords2 hu hv B Y O
    rw [hmem, hOu, hOv] at hsq; linarith only [hsq]
  have hYP : (inner ℝ (Y - B) u - inner ℝ (ωY.center - B) u) ^ 2 +
      (inner ℝ (Y - B) v - inner ℝ (ωY.center - B) v) ^ 2 = ωY.radius ^ 2 := by
    have hmem : Y ∈ ωY := hY.2.2.1.mem_left
    rw [EuclideanGeometry.mem_sphere] at hmem
    have hsq := dist_sq_coords2 hu hv B Y ωY.center
    rw [hmem] at hsq; linarith only [hsq]
  obtain ⟨hrho_pos, hpx, hpy, hrho_eq⟩ :=
    pb015_core3_P hx hy hz hr hrho hsr2 hp_eq hh_eq hoy_eq hR_eq hAB_sq hAC_sq hOB_sq hOA_sq
      htAB htAC hopp hPO
  obtain ⟨hYx_col, hYy_col⟩ :=
    pb015_core3_Y hx hy hz hr hrho_pos hsr2 hp_eq hh_eq hoy_eq hR_eq hpx hpy hrho_eq hPO hYO hYP
  apply collinear_of_smul (lam := -((y + z) * y * z) / (x * (4 * y * z + (y + z) * x)))
  apply vec_eq_smul_of_coords hu hv B X Y K
  · rw [hKu, hXu]; exact hYx_col
  · rw [hKv, hXv]; exact hYy_col
