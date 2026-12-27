import Mathlib

/-
In $\triangle ABC$ the altitudes $BE$ and $CF$ intersect at $H$. A circle $(W)$ is
externally tangent to the Euler circle $(E)$ of $\triangle ABC$ and also tangent
to the sides $AB$ and $AC$ at $X$ and $Y$, respectively, with
the center of $(W)$ inside $\triangle ABC$. Let $I'$ be the
incenter of $\triangle AEF$. Prove that $AXI'Y$ is a rhombus.
-/
open Real Affine Simplex EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section PBBasic028Proof

private lemma inner_r2_p28 (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inner_lincomb_p28 {u v : ℝ²} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (x₁ • u + y₁ • v) (x₂ • u + y₂ • v) = x₁ * x₂ + y₁ * y₂ := by
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hu, hv, huv, hvu]
  ring

private lemma decomp_onb_p28 {u v : ℝ²} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) (w : ℝ²) :
    w = (inner ℝ w u) • u + (inner ℝ w v) • v := by
  have h0 : inner ℝ u u = u 0 * u 0 + u 1 * u 1 := inner_r2_p28 u u
  have h1 : inner ℝ v v = v 0 * v 0 + v 1 * v 1 := inner_r2_p28 v v
  have h2 : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := inner_r2_p28 u v
  have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := by linarith
  have hv' : v 0 ^ 2 + v 1 ^ 2 = 1 := by linarith
  have huv' : u 0 * v 0 + u 1 * v 1 = 0 := by linarith
  have hrot : (v 0 = -u 1 ∧ v 1 = u 0) ∨ (v 0 = u 1 ∧ v 1 = -u 0) := by
    have hfac : (u 0 * v 1 - u 1 * v 0 - 1) * (u 0 * v 1 - u 1 * v 0 + 1) = 0 := by
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu' + hv' - (u 0 * v 0 + u 1 * v 1) * huv'
    rcases mul_eq_zero.mp hfac with hp | hm
    · left
      have hp' : u 0 * v 1 - u 1 * v 0 = 1 := by linarith
      constructor
      · linear_combination u 0 * huv' - u 1 * hp' - v 0 * hu'
      · linear_combination u 1 * huv' + u 0 * hp' - v 1 * hu'
    · right
      have hm' : u 0 * v 1 - u 1 * v 0 = -1 := by linarith
      constructor
      · linear_combination u 0 * huv' - u 1 * hm' - v 0 * hu'
      · linear_combination u 1 * huv' + u 0 * hm' - v 1 * hu'
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2_p28]
    rcases hrot with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> rw [hv0, hv1] <;> linear_combination -(w 0) * hu'
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2_p28]
    rcases hrot with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> rw [hv0, hv1] <;> linear_combination -(w 1) * hu'

private lemma dist_sq_lincomb_p28 {u v : ℝ²} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) {P Q : ℝ²} {x y : ℝ} (h : P - Q = x • u + y • v) :
    dist P Q ^ 2 = x ^ 2 + y ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, h, inner_lincomb_p28 hu hv huv]
  ring

private lemma eq_of_sq_eq_sq_of_nonneg_p28 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  have hfac : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith only [h1]
  · linarith only [h2, hx, hy]

private lemma mem_line_iff_exists_smul_p28 {P Q R : ℝ²} :
    R ∈ affineSpan ℝ {P, Q} ↔ ∃ t : ℝ, R - Q = t • (P - Q) := by
  have h : R = (R - Q) +ᵥ Q := by simp [vadd_eq_add]
  conv_lhs => rw [h]
  rw [vadd_right_mem_affineSpan_pair]
  simp [vsub_eq_sub, eq_comm]

private lemma mem_convexHull_triple {A B C P : ℝ²} (hP : P ∈ convexHull ℝ {A, B, C}) :
    ∃ tA tB tC : ℝ, 0 ≤ tA ∧ 0 ≤ tB ∧ 0 ≤ tC ∧ tA + tB + tC = 1 ∧
      P = tA • A + tB • B + tC • C := by
  let S : Set ℝ² := { Q | ∃ tA tB tC : ℝ, 0 ≤ tA ∧ 0 ≤ tB ∧ 0 ≤ tC ∧ tA + tB + tC = 1 ∧
      Q = tA • A + tB • B + tC • C }
  have hsub : ({A, B, C} : Set ℝ²) ⊆ S := by
    intro Q hQ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  have hconv : Convex ℝ S := by
    rintro x ⟨a1, b1, c1, ha1, hb1, hc1, hs1, rfl⟩ y ⟨a2, b2, c2, ha2, hb2, hc2, hs2, rfl⟩
      p q hp hq hpq
    refine ⟨p * a1 + q * a2, p * b1 + q * b2, p * c1 + q * c2,
      by positivity, by positivity, by positivity, by linear_combination p * hs1 + q * hs2 + hpq, ?_⟩
    module
  exact (mem_convexHull_iff.mp hP) S hsub hconv

private lemma fin3_ne_eq_or_eq :
    ∀ i j k m : Fin 3, i ≠ j → i ≠ k → j ≠ k → m ≠ i → m = j ∨ m = k := by decide

private lemma height_mul_dist_eq_abs_det {u v : ℝ²}
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (s : Simplex ℝ ℝ² 2) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    s.height i * dist (s.points j) (s.points k) =
      |inner ℝ (s.points i - s.points j) u * inner ℝ (s.points k - s.points j) v -
       inner ℝ (s.points i - s.points j) v * inner ℝ (s.points k - s.points j) u| := by
  set Q := s.altitudeFoot i
  have hrange : Set.range (s.faceOpposite i).points = {s.points j, s.points k} := by
    rw [Simplex.range_faceOpposite_points]
    ext p
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases fin3_ne_eq_or_eq i j k m hij hik hjk hm with rfl | rfl
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨j, hij.symm, rfl⟩
      · exact ⟨k, hik.symm, rfl⟩
  have hQmem : Q ∈ affineSpan ℝ {s.points k, s.points j} := by
    have h := s.altitudeFoot_mem_affineSpan_faceOpposite i
    rw [hrange, Set.pair_comm] at h
    exact h
  obtain ⟨t, ht⟩ := mem_line_iff_exists_smul_p28.mp hQmem
  have horth : inner ℝ (s.points i - Q) (s.points k - s.points j) = 0 := by
    have hvsub := vsub_orthogonalProjection_mem_direction_orthogonal
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i)
    rw [Submodule.mem_orthogonal] at hvsub
    have hdir : s.points k -ᵥ s.points j ∈
        (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction := by
      rw [hrange, direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (Set.mem_insert _ _)
    have h0 := hvsub (s.points k -ᵥ s.points j) hdir
    rw [real_inner_comm] at h0
    simpa only [Q, Simplex.altitudeFoot, Simplex.orthogonalProjectionSpan, vsub_eq_sub] using h0
  set p1 := s.points i - Q
  set p2 := s.points k - s.points j
  have hp1_rel : s.points i - s.points j = p1 + t • p2 := by
    have h1 : s.points i - s.points j = (s.points i - Q) + (Q - s.points j) := by abel
    rw [h1, ht]
  have hdet_eq : inner ℝ (s.points i - s.points j) u * inner ℝ p2 v -
      inner ℝ (s.points i - s.points j) v * inner ℝ p2 u =
      inner ℝ p1 u * inner ℝ p2 v - inner ℝ p1 v * inner ℝ p2 u := by
    rw [hp1_rel, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real]
    ring
  have hnorm1 : dist (s.points i) Q ^ 2 = (inner ℝ p1 u) ^ 2 + (inner ℝ p1 v) ^ 2 :=
    dist_sq_lincomb_p28 hu hv huv (decomp_onb_p28 hu hv huv p1)
  have hnorm2 : dist (s.points k) (s.points j) ^ 2 = (inner ℝ p2 u) ^ 2 + (inner ℝ p2 v) ^ 2 :=
    dist_sq_lincomb_p28 hu hv huv (decomp_onb_p28 hu hv huv p2)
  have hin0 : inner ℝ p1 u * inner ℝ p2 u + inner ℝ p1 v * inner ℝ p2 v = 0 := by
    have h1 := decomp_onb_p28 hu hv huv p1
    have h2 := decomp_onb_p28 hu hv huv p2
    rw [← inner_lincomb_p28 hu hv huv, ← h1, ← h2, horth]
  have hsq : (s.height i * dist (s.points j) (s.points k)) ^ 2 =
      |inner ℝ (s.points i - s.points j) u * inner ℝ p2 v -
       inner ℝ (s.points i - s.points j) v * inner ℝ p2 u| ^ 2 := by
    rw [sq_abs, hdet_eq, mul_pow, Simplex.height, dist_comm (s.points j) (s.points k),
      hnorm1, hnorm2]
    linear_combination (inner ℝ p1 u * inner ℝ p2 u + inner ℝ p1 v * inner ℝ p2 v) * hin0
  exact eq_of_sq_eq_sq_of_nonneg_p28
    (mul_nonneg (s.height_pos i).le dist_nonneg) (abs_nonneg _) hsq

private lemma nine_point_circle_eq
    (A B C u v eB eC : ℝ²) (a b c cs sn : ℝ) (ω : Sphere ℝ²)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hcs_pos : 0 < cs) (hsn_pos : 0 < sn)
    (hcs_sn : cs ^ 2 + sn ^ 2 = 1)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (heB_uv : eB = cs • u + (-sn) • v) (heC_uv : eC = cs • u + sn • v)
    (hBA : B - A = c • eB) (hCA : C - A = b • eC)
    (ha2 : a ^ 2 = (c - b) ^ 2 * cs ^ 2 + (c + b) ^ 2 * sn ^ 2)
    (hω : midpoint ℝ A B ∈ ω ∧ midpoint ℝ B C ∈ ω ∧ midpoint ℝ C A ∈ ω) :
    ω.center = A + ((b + c) * (4 * cs ^ 2 - 1) / (8 * cs)) • u +
      ((b - c) * (4 * sn ^ 2 - 1) / (8 * sn)) • v ∧
    ω.radius = a / (8 * sn * cs) := by
  have hBA_uv : B - A = (c * cs) • u + (-c * sn) • v := by rw [hBA, heB_uv]; module
  have hCA_uv : C - A = (b * cs) • u + (b * sn) • v := by rw [hCA, heC_uv]; module
  set xO : ℝ := (b + c) / (4 * cs)
  set yO : ℝ := (b - c) / (4 * sn)
  set O_cand : ℝ² := A + xO • u + yO • v
  set xN : ℝ := (b + c) * (4 * cs ^ 2 - 1) / (8 * cs)
  set yN : ℝ := (b - c) * (4 * sn ^ 2 - 1) / (8 * sn)
  set N_cand : ℝ² := A + xN • u + yN • v
  set R9 : ℝ := a / (8 * sn * cs)
  have hO_distA : dist O_cand A = 2 * R9 := by
    have hOA : O_cand - A = xO • u + yO • v := by simp only [O_cand]; abel
    have hsq : dist O_cand A ^ 2 = (2 * R9) ^ 2 := by
      rw [dist_sq_lincomb_p28 hu hv huv hOA]
      calc xO ^ 2 + yO ^ 2
          = ((c - b) ^ 2 * cs ^ 2 + (c + b) ^ 2 * sn ^ 2) / (16 * sn ^ 2 * cs ^ 2) := by
            simp only [xO, yO]; field_simp; ring
        _ = a ^ 2 / (16 * sn ^ 2 * cs ^ 2) := by rw [← ha2]
        _ = (2 * R9) ^ 2 := by simp only [R9]; field_simp; ring
    exact eq_of_sq_eq_sq_of_nonneg_p28 dist_nonneg (by positivity) hsq
  have hO_distB : dist O_cand B = 2 * R9 := by
    have hOB : O_cand - B = (xO - c * cs) • u + (yO + c * sn) • v := by
      have : O_cand - B = (O_cand - A) - (B - A) := by abel
      rw [this, hBA_uv]; simp only [O_cand]; module
    have hsq : dist O_cand B ^ 2 = (2 * R9) ^ 2 := by
      rw [dist_sq_lincomb_p28 hu hv huv hOB]
      have h1 : (xO - c * cs) ^ 2 + (yO + c * sn) ^ 2 = xO ^ 2 + yO ^ 2 := by
        simp only [xO, yO]; field_simp
        linear_combination 16 * c ^ 2 * cs ^ 2 * sn ^ 2 * hcs_sn
      rw [h1]
      have hOA : O_cand - A = xO • u + yO • v := by simp only [O_cand]; abel
      rw [← dist_sq_lincomb_p28 hu hv huv hOA, hO_distA]
    exact eq_of_sq_eq_sq_of_nonneg_p28 dist_nonneg (by positivity) hsq
  have hO_distC : dist O_cand C = 2 * R9 := by
    have hOC : O_cand - C = (xO - b * cs) • u + (yO - b * sn) • v := by
      have : O_cand - C = (O_cand - A) - (C - A) := by abel
      rw [this, hCA_uv]; simp only [O_cand]; module
    have hsq : dist O_cand C ^ 2 = (2 * R9) ^ 2 := by
      rw [dist_sq_lincomb_p28 hu hv huv hOC]
      have h1 : (xO - b * cs) ^ 2 + (yO - b * sn) ^ 2 = xO ^ 2 + yO ^ 2 := by
        simp only [xO, yO]; field_simp
        linear_combination 16 * b ^ 2 * cs ^ 2 * sn ^ 2 * hcs_sn
      rw [h1]
      have hOA : O_cand - A = xO • u + yO • v := by simp only [O_cand]; abel
      rw [← dist_sq_lincomb_p28 hu hv huv hOA, hO_distA]
    exact eq_of_sq_eq_sq_of_nonneg_p28 dist_nonneg (by positivity) hsq
  have hNA : N_cand - A = xN • u + yN • v := by simp only [N_cand]; abel
  have hOA : O_cand - A = xO • u + yO • v := by simp only [O_cand]; abel
  have hMAB_N : midpoint ℝ A B - N_cand = (1 / 2 : ℝ) • (O_cand - C) := by
    have h1 : midpoint ℝ A B - A = (1 / 2 : ℝ) • (B - A) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have h2 : midpoint ℝ A B - N_cand = (midpoint ℝ A B - A) - (N_cand - A) := by abel
    have h3 : O_cand - C = (O_cand - A) - (C - A) := by abel
    rw [h2, h1, hBA_uv, h3, hCA_uv, hNA, hOA]
    have hcu : (1 / 2 : ℝ) * (c * cs) - xN = (1 / 2 : ℝ) * (xO - b * cs) := by
      simp only [xN, xO]; field_simp; ring
    have hcv : (1 / 2 : ℝ) * (-c * sn) - yN = (1 / 2 : ℝ) * (yO - b * sn) := by
      simp only [yN, yO]; field_simp; ring
    have hL : (1 / 2 : ℝ) • ((c * cs) • u + (-c * sn) • v) - (xN • u + yN • v) =
        ((1 / 2 : ℝ) * (c * cs) - xN) • u + ((1 / 2 : ℝ) * (-c * sn) - yN) • v := by module
    have hR : (1 / 2 : ℝ) • (xO • u + yO • v - ((b * cs) • u + (b * sn) • v)) =
        ((1 / 2 : ℝ) * (xO - b * cs)) • u + ((1 / 2 : ℝ) * (yO - b * sn)) • v := by module
    rw [hL, hR, hcu, hcv]
  have hMCA_N : midpoint ℝ C A - N_cand = (1 / 2 : ℝ) • (O_cand - B) := by
    have h1 : midpoint ℝ C A - A = (1 / 2 : ℝ) • (C - A) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have h2 : midpoint ℝ C A - N_cand = (midpoint ℝ C A - A) - (N_cand - A) := by abel
    have h3 : O_cand - B = (O_cand - A) - (B - A) := by abel
    rw [h2, h1, hCA_uv, h3, hBA_uv, hNA, hOA]
    have hcu : (1 / 2 : ℝ) * (b * cs) - xN = (1 / 2 : ℝ) * (xO - c * cs) := by
      simp only [xN, xO]; field_simp; ring
    have hcv : (1 / 2 : ℝ) * (b * sn) - yN = (1 / 2 : ℝ) * (yO + c * sn) := by
      simp only [yN, yO]; field_simp; ring
    have hL : (1 / 2 : ℝ) • ((b * cs) • u + (b * sn) • v) - (xN • u + yN • v) =
        ((1 / 2 : ℝ) * (b * cs) - xN) • u + ((1 / 2 : ℝ) * (b * sn) - yN) • v := by module
    have hR : (1 / 2 : ℝ) • (xO • u + yO • v - ((c * cs) • u + (-c * sn) • v)) =
        ((1 / 2 : ℝ) * (xO - c * cs)) • u + ((1 / 2 : ℝ) * (yO + c * sn)) • v := by module
    rw [hL, hR, hcu, hcv]
  have hMBC_N : midpoint ℝ B C - N_cand = (1 / 2 : ℝ) • (O_cand - A) := by
    have h1 : midpoint ℝ B C - A = (1 / 2 : ℝ) • ((B - A) + (C - A)) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have h2 : midpoint ℝ B C - N_cand = (midpoint ℝ B C - A) - (N_cand - A) := by abel
    rw [h2, h1, hBA_uv, hCA_uv, hNA, hOA]
    have hcu : (1 / 2 : ℝ) * ((c + b) * cs) - xN = (1 / 2 : ℝ) * xO := by
      simp only [xN, xO]; field_simp; ring
    have hcv : (1 / 2 : ℝ) * ((b - c) * sn) - yN = (1 / 2 : ℝ) * yO := by
      simp only [yN, yO]; field_simp; ring
    have hL : (1 / 2 : ℝ) • ((c * cs) • u + (-c * sn) • v + ((b * cs) • u + (b * sn) • v)) -
        (xN • u + yN • v) =
        ((1 / 2 : ℝ) * ((c + b) * cs) - xN) • u + ((1 / 2 : ℝ) * ((b - c) * sn) - yN) • v := by module
    have hR : (1 / 2 : ℝ) • (xO • u + yO • v) = ((1 / 2 : ℝ) * xO) • u + ((1 / 2 : ℝ) * yO) • v := by module
    rw [hL, hR, hcu, hcv]
  have hd_MAB : dist (midpoint ℝ A B) N_cand = R9 := by
    rw [dist_eq_norm, hMAB_N, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      ← dist_eq_norm, hO_distC]; ring
  have hd_MCA : dist (midpoint ℝ C A) N_cand = R9 := by
    rw [dist_eq_norm, hMCA_N, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      ← dist_eq_norm, hO_distB]; ring
  have hd_MBC : dist (midpoint ℝ B C) N_cand = R9 := by
    rw [dist_eq_norm, hMBC_N, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      ← dist_eq_norm, hO_distA]; ring
  have hω_center : ω.center = N_cand := by
    have hperp : ∀ P Q : ℝ², dist P ω.center = dist Q ω.center → dist P N_cand = dist Q N_cand →
        inner ℝ (P - Q) (ω.center - N_cand) = 0 := by
      intro P Q h1 h2
      have hsq1 : ‖P - ω.center‖ ^ 2 = ‖Q - ω.center‖ ^ 2 := by
        rw [← dist_eq_norm, ← dist_eq_norm, h1]
      have hsq2 : ‖P - N_cand‖ ^ 2 = ‖Q - N_cand‖ ^ 2 := by
        rw [← dist_eq_norm, ← dist_eq_norm, h2]
      have hP : P - ω.center = (P - N_cand) - (ω.center - N_cand) := by abel
      have hQ : Q - ω.center = (Q - N_cand) - (ω.center - N_cand) := by abel
      have h1' := norm_sub_sq_real (P - N_cand) (ω.center - N_cand)
      have h2' := norm_sub_sq_real (Q - N_cand) (ω.center - N_cand)
      rw [hP, hQ, h1', h2', hsq2] at hsq1
      have hdiff : inner ℝ (P - N_cand) (ω.center - N_cand) =
          inner ℝ (Q - N_cand) (ω.center - N_cand) := by linarith
      have hsub : P - Q = (P - N_cand) - (Q - N_cand) := by abel
      rw [hsub, inner_sub_left, hdiff, sub_self]
    have hω1 : dist (midpoint ℝ A B) ω.center = ω.radius := hω.1
    have hω2 : dist (midpoint ℝ B C) ω.center = ω.radius := hω.2.1
    have hω3 : dist (midpoint ℝ C A) ω.center = ω.radius := hω.2.2
    have horth1 : inner ℝ (midpoint ℝ B C - midpoint ℝ A B) (ω.center - N_cand) = 0 :=
      hperp _ _ (by rw [hω2, hω1]) (by rw [hd_MBC, hd_MAB])
    have horth2 : inner ℝ (midpoint ℝ B C - midpoint ℝ C A) (ω.center - N_cand) = 0 :=
      hperp _ _ (by rw [hω2, hω3]) (by rw [hd_MBC, hd_MCA])
    have hmd1 : midpoint ℝ B C - midpoint ℝ A B = (b / 2) • eC := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
      have : (2⁻¹ : ℝ) • (B + C) - (2⁻¹ : ℝ) • (A + B) = (1 / 2 : ℝ) • (C - A) := by module
      rw [this, hCA, smul_smul]; congr 1; ring
    have hmd2 : midpoint ℝ B C - midpoint ℝ C A = (c / 2) • eB := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
      have : (2⁻¹ : ℝ) • (B + C) - (2⁻¹ : ℝ) • (C + A) = (1 / 2 : ℝ) • (B - A) := by module
      rw [this, hBA, smul_smul]; congr 1; ring
    rw [hmd1, inner_smul_left, RCLike.conj_to_real] at horth1
    rw [hmd2, inner_smul_left, RCLike.conj_to_real] at horth2
    have heC0 : inner ℝ eC (ω.center - N_cand) = 0 :=
      (mul_eq_zero.mp horth1).resolve_left (by positivity)
    have heB0 : inner ℝ eB (ω.center - N_cand) = 0 :=
      (mul_eq_zero.mp horth2).resolve_left (by positivity)
    have hsum_uv : eB + eC = (2 * cs) • u := by rw [heB_uv, heC_uv]; module
    have hsub_uv : eC - eB = (2 * sn) • v := by rw [heB_uv, heC_uv]; module
    have hu0 : inner ℝ (ω.center - N_cand) u = 0 := by
      have h1 : inner ℝ (eB + eC) (ω.center - N_cand) = 0 := by
        rw [inner_add_left, heB0, heC0, add_zero]
      rw [hsum_uv, inner_smul_left, RCLike.conj_to_real, real_inner_comm] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have hv0 : inner ℝ (ω.center - N_cand) v = 0 := by
      have h1 : inner ℝ (eC - eB) (ω.center - N_cand) = 0 := by
        rw [inner_sub_left, heC0, heB0, sub_self]
      rw [hsub_uv, inner_smul_left, RCLike.conj_to_real, real_inner_comm] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have hsub0 : ω.center - N_cand = 0 := by
      rw [decomp_onb_p28 hu hv huv (ω.center - N_cand), hu0, hv0]; simp
    exact sub_eq_zero.mp hsub0
  refine ⟨hω_center, ?_⟩
  have hω1 : dist (midpoint ℝ A B) ω.center = ω.radius := hω.1
  rw [← hω1, hω_center, hd_MAB]

private lemma tangent_circle_w_eq
    (A B C X Y u v eB eC : ℝ²) (a b c cs sn : ℝ) (ω W : Sphere ℝ²)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hcs_pos : 0 < cs) (hsn_pos : 0 < sn)
    (hcs_sn : cs ^ 2 + sn ^ 2 = 1)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (heB_norm : inner ℝ eB eB = 1) (heC_norm : inner ℝ eC eC = 1)
    (heB_uv : eB = cs • u + (-sn) • v) (heC_uv : eC = cs • u + sn • v)
    (hBA : B - A = c • eB) (hCA : C - A = b • eC)
    (ha2 : a ^ 2 = (c - b) ^ 2 * cs ^ 2 + (c + b) ^ 2 * sn ^ 2)
    (hω_c : ω.center = A + ((b + c) * (4 * cs ^ 2 - 1) / (8 * cs)) • u +
      ((b - c) * (4 * sn ^ 2 - 1) / (8 * sn)) • v)
    (hω_r : ω.radius = a / (8 * sn * cs))
    (hX : W.IsTangentAt X (affineSpan ℝ {A, B}))
    (hY : W.IsTangentAt Y (affineSpan ℝ {A, C}))
    (tangent : W.IsExtTangent ω)
    (inside : W.center ∈ convexHull ℝ {A, B, C}) :
    ∃ w : ℝ, (a + b + c) * cs * w = b * c * (cs ^ 2 - sn ^ 2) ∧
      X - A = (w * cs) • eB ∧ Y - A = (w * cs) • eC := by
  have h4bc_cs2 : 4 * b * c * cs ^ 2 = (b + c) ^ 2 - a ^ 2 := by
    linear_combination ha2 + (b + c) ^ 2 * hcs_sn
  have htri_ineq : 0 < b + c - a := by
    have hprod : (b + c - a) * (b + c + a) = 4 * b * c * cs ^ 2 := by
      linear_combination -h4bc_cs2
    have hrhs : 0 < 4 * b * c * cs ^ 2 := by positivity
    have hsum : 0 < b + c + a := by positivity
    nlinarith only [hprod, hrhs, hsum]
  obtain ⟨tA, tB, tC, htA, htB, htC, htSum, hWc_hull⟩ := mem_convexHull_triple inside
  have hWc_sub : W.center - A = (tB * c) • eB + (tC * b) • eC := by
    have h1 : W.center - A = tB • (B - A) + tC • (C - A) := by
      rw [hWc_hull]
      have : tA = 1 - tB - tC := by linarith
      rw [this]; module
    rw [h1, hBA, hCA, smul_smul, smul_smul]
  have hX_proj : X - A = (inner ℝ (W.center - A) eB) • eB ∧
      W.radius ^ 2 = (inner ℝ (W.center - A) (sn • u + cs • v)) ^ 2 := by
    have hXmem := hX.mem_space
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul_p28.mp (by rw [Set.pair_comm] at hXmem; exact hXmem)
    have hXA : X - A = (t * c) • eB := by rw [ht, hBA, smul_smul]
    have horth := hX.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A B)
    have horth2 := hX.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ A B)
    simp only [vsub_eq_sub] at horth horth2
    have hAB_orth : inner ℝ (B - A) (X - W.center) = 0 := by
      have : B - A = (B - X) - (A - X) := by abel
      rw [this, inner_sub_left, horth2, horth, sub_self]
    rw [hBA, inner_smul_left, RCLike.conj_to_real] at hAB_orth
    have heB_orth : inner ℝ eB (X - W.center) = 0 :=
      (mul_eq_zero.mp hAB_orth).resolve_left hc_pos.ne'
    have htc : t * c = inner ℝ (W.center - A) eB := by
      have : X - W.center = (X - A) - (W.center - A) := by abel
      rw [this, inner_sub_right, hXA, inner_smul_right, heB_norm, mul_one, real_inner_comm] at heB_orth
      linarith
    have hXA' : X - A = (inner ℝ (W.center - A) eB) • eB := by rw [hXA, htc]
    refine ⟨hXA', ?_⟩
    set nB : ℝ² := sn • u + cs • v
    have hnB_norm : inner ℝ nB nB = 1 := by
      simp only [nB, inner_lincomb_p28 hu hv huv]; linarith
    have heB_nB : inner ℝ eB nB = 0 := by
      rw [heB_uv]; simp only [nB, inner_lincomb_p28 hu hv huv]; ring
    have hdecomp_B := decomp_onb_p28 heB_norm hnB_norm heB_nB (W.center - A)
    have hXW : W.center - X = (inner ℝ (W.center - A) nB) • nB := by
      have : W.center - X = (W.center - A) - (X - A) := by abel
      rw [this, hXA']
      nth_rw 1 [hdecomp_B]
      abel
    have hWrad : dist X W.center = W.radius := hX.mem_sphere
    rw [← hWrad, dist_comm, dist_eq_norm, ← real_inner_self_eq_norm_sq, hXW,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hnB_norm]
    ring
  have hY_proj : Y - A = (inner ℝ (W.center - A) eC) • eC ∧
      W.radius ^ 2 = (inner ℝ (W.center - A) ((-sn) • u + cs • v)) ^ 2 := by
    have hYmem := hY.mem_space
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul_p28.mp (by rw [Set.pair_comm] at hYmem; exact hYmem)
    have hYA : Y - A = (t * b) • eC := by rw [ht, hCA, smul_smul]
    have horth := hY.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A C)
    have horth2 := hY.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ A C)
    simp only [vsub_eq_sub] at horth horth2
    have hAC_orth : inner ℝ (C - A) (Y - W.center) = 0 := by
      have : C - A = (C - Y) - (A - Y) := by abel
      rw [this, inner_sub_left, horth2, horth, sub_self]
    rw [hCA, inner_smul_left, RCLike.conj_to_real] at hAC_orth
    have heC_orth : inner ℝ eC (Y - W.center) = 0 :=
      (mul_eq_zero.mp hAC_orth).resolve_left hb_pos.ne'
    have htb : t * b = inner ℝ (W.center - A) eC := by
      have : Y - W.center = (Y - A) - (W.center - A) := by abel
      rw [this, inner_sub_right, hYA, inner_smul_right, heC_norm, mul_one, real_inner_comm] at heC_orth
      linarith
    have hYA' : Y - A = (inner ℝ (W.center - A) eC) • eC := by rw [hYA, htb]
    refine ⟨hYA', ?_⟩
    set nC : ℝ² := (-sn) • u + cs • v
    have hnC_norm : inner ℝ nC nC = 1 := by
      simp only [nC, inner_lincomb_p28 hu hv huv]; linarith
    have heC_nC : inner ℝ eC nC = 0 := by
      rw [heC_uv]; simp only [nC, inner_lincomb_p28 hu hv huv]; ring
    have hdecomp_C := decomp_onb_p28 heC_norm hnC_norm heC_nC (W.center - A)
    have hYW : W.center - Y = (inner ℝ (W.center - A) nC) • nC := by
      have : W.center - Y = (W.center - A) - (Y - A) := by abel
      rw [this, hYA']
      nth_rw 1 [hdecomp_C]
      abel
    have hWrad : dist Y W.center = W.radius := hY.mem_sphere
    rw [← hWrad, dist_comm, dist_eq_norm, ← real_inner_self_eq_norm_sq, hYW,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hnC_norm]
    ring
  have hWc_nB : inner ℝ (W.center - A) (sn • u + cs • v) = 2 * sn * cs * (tC * b) := by
    rw [hWc_sub, heB_uv, heC_uv]
    have h1 : (tB * c) • (cs • u + (-sn) • v) + (tC * b) • (cs • u + sn • v) =
        ((tB * c + tC * b) * cs) • u + ((tC * b - tB * c) * sn) • v := by module
    rw [h1, inner_lincomb_p28 hu hv huv]; ring
  have hWc_nC : inner ℝ (W.center - A) ((-sn) • u + cs • v) = -(2 * sn * cs * (tB * c)) := by
    rw [hWc_sub, heB_uv, heC_uv]
    have h1 : (tB * c) • (cs • u + (-sn) • v) + (tC * b) • (cs • u + sn • v) =
        ((tB * c + tC * b) * cs) • u + ((tC * b - tB * c) * sn) • v := by module
    rw [h1, inner_lincomb_p28 hu hv huv]; ring
  have htBc_eq : tB * c = tC * b := by
    have hsq : (2 * sn * cs * (tC * b)) ^ 2 = (2 * sn * cs * (tB * c)) ^ 2 := by
      have h1 := hX_proj.2
      have h2 := hY_proj.2
      rw [hWc_nB] at h1
      rw [hWc_nC] at h2
      linarith
    have heq := eq_of_sq_eq_sq_of_nonneg_p28 (by positivity) (by positivity) hsq
    have h2sc : 0 < 2 * sn * cs := by positivity
    nlinarith only [heq, h2sc]
  set w : ℝ := 2 * tB * c * cs
  have hWc_uv : W.center - A = w • u := by
    rw [hWc_sub, heB_uv, heC_uv]
    have h1 : (tB * c) • (cs • u + (-sn) • v) + (tC * b) • (cs • u + sn • v) =
        ((tB * c + tC * b) * cs) • u + ((tC * b - tB * c) * sn) • v := by module
    rw [h1, ← htBc_eq]
    simp only [w, sub_self, zero_mul, zero_smul, add_zero]
    congr 1; ring
  have hW_rad_eq : W.radius = w * sn := by
    have hrad_nn : 0 ≤ W.radius := W.radius_nonneg_of_mem hX.mem_sphere
    have hsq : W.radius ^ 2 = (w * sn) ^ 2 := by
      rw [hX_proj.2, hWc_nB, ← htBc_eq]
      simp only [w]; ring
    exact eq_of_sq_eq_sq_of_nonneg_p28 hrad_nn (by positivity) hsq
  have hw_le : w * (b + c) ≤ 2 * b * c * cs := by
    have htB_eq : 2 * c * cs * tB = w := by simp only [w]; ring
    have htC_eq : 2 * b * cs * tC = w := by
      simp only [w]; linear_combination -2 * cs * htBc_eq
    have hle1 : tB + tC ≤ 1 := by linarith only [htA, htSum]
    have hpos : 0 < 2 * b * c * cs := by positivity
    have hmul : 2 * b * c * cs * (tB + tC) ≤ 2 * b * c * cs := by
      nlinarith only [hle1, hpos]
    linear_combination hmul - b * htB_eq - c * htC_eq
  -- External tangency quadratic
  set xN : ℝ := (b + c) * (4 * cs ^ 2 - 1) / (8 * cs)
  set yN : ℝ := (b - c) * (4 * sn ^ 2 - 1) / (8 * sn)
  set R9 : ℝ := a / (8 * sn * cs)
  have hdist_W_ω : dist W.center ω.center = w * sn + R9 := by
    have h := tangent.dist_center
    rw [hW_rad_eq, hω_r] at h
    exact h
  have hquad : (w - xN) ^ 2 + (-yN) ^ 2 = (w * sn + R9) ^ 2 := by
    have hWN : W.center - ω.center = (w - xN) • u + (-yN) • v := by
      have : W.center - ω.center = (W.center - A) - (ω.center - A) := by abel
      have hNA : ω.center - A = xN • u + yN • v := by rw [hω_c]; abel
      rw [this, hWc_uv, hNA]; module
    rw [← dist_sq_lincomb_p28 hu hv huv hWN, hdist_W_ω]
  have hN_pow : xN ^ 2 + yN ^ 2 - R9 ^ 2 = b * c * (cs ^ 2 - sn ^ 2) / 2 := by
    have hnum : (b + c) ^ 2 * (4 * cs ^ 2 - 1) ^ 2 * sn ^ 2 +
        (b - c) ^ 2 * (4 * sn ^ 2 - 1) ^ 2 * cs ^ 2 - a ^ 2 =
        32 * b * c * cs ^ 2 * sn ^ 2 * (cs ^ 2 - sn ^ 2) := by
      linear_combination -ha2 + 8 * cs ^ 2 * sn ^ 2 * ((b + c) ^ 2 + (b - c) ^ 2) * hcs_sn
    calc xN ^ 2 + yN ^ 2 - R9 ^ 2
        = ((b + c) ^ 2 * (4 * cs ^ 2 - 1) ^ 2 * sn ^ 2 +
            (b - c) ^ 2 * (4 * sn ^ 2 - 1) ^ 2 * cs ^ 2 - a ^ 2) / (64 * sn ^ 2 * cs ^ 2) := by
          simp only [xN, yN, R9]; field_simp; ring
      _ = (32 * b * c * cs ^ 2 * sn ^ 2 * (cs ^ 2 - sn ^ 2)) / (64 * sn ^ 2 * cs ^ 2) := by rw [hnum]
      _ = b * c * (cs ^ 2 - sn ^ 2) / 2 := by field_simp; ring
  have hsum_coeff : xN + R9 * sn = ((b + c) * (4 * cs ^ 2 - 1) + a) / (8 * cs) := by
    simp only [xN, R9]; field_simp
  have hq_exp : w ^ 2 * cs ^ 2 - 2 * w * (xN + R9 * sn) + (xN ^ 2 + yN ^ 2 - R9 ^ 2) = 0 := by
    linear_combination hquad + w ^ 2 * hcs_sn
  rw [hsum_coeff, hN_pow] at hq_exp
  have hfac : ((a + b + c) * cs * w - b * c * (cs ^ 2 - sn ^ 2)) *
      ((b + c - a) * w - 2 * b * c * cs) = 0 := by
    have hmul : 4 * b * c * cs *
        (w ^ 2 * cs ^ 2 - 2 * w * (((b + c) * (4 * cs ^ 2 - 1) + a) / (8 * cs)) +
          b * c * (cs ^ 2 - sn ^ 2) / 2) = 0 := by
      rw [hq_exp, mul_zero]
    have hclear : 4 * b * c * cs *
        (w ^ 2 * cs ^ 2 - 2 * w * (((b + c) * (4 * cs ^ 2 - 1) + a) / (8 * cs)) +
          b * c * (cs ^ 2 - sn ^ 2) / 2) =
        4 * b * c * cs ^ 3 * w ^ 2 - b * c * ((b + c) * (4 * cs ^ 2 - 1) + a) * w +
        2 * b ^ 2 * c ^ 2 * cs * (cs ^ 2 - sn ^ 2) := by
      field_simp; ring
    rw [hclear] at hmul
    linear_combination hmul - w ^ 2 * cs * h4bc_cs2 + b * c * (b + c - a) * w * hcs_sn
  have hw_eq : (a + b + c) * cs * w = b * c * (cs ^ 2 - sn ^ 2) := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith only [h1]
    · exfalso
      have hw2 : (b + c - a) * w = 2 * b * c * cs := by linarith only [h2]
      have hw_pos : 0 < w := by
        have hrhs : 0 < 2 * b * c * cs := by positivity
        nlinarith only [hw2, htri_ineq, hrhs]
      nlinarith only [hw2, hw_le, hw_pos, ha_pos]
  refine ⟨w, hw_eq, ?_, ?_⟩
  · have hinB : inner ℝ (W.center - A) eB = w * cs := by
      rw [hWc_uv, heB_uv]
      simpa using inner_lincomb_p28 hu hv huv w 0 cs (-sn)
    rw [hX_proj.1, hinB]
  · have hinC : inner ℝ (W.center - A) eC = w * cs := by
      rw [hWc_uv, heC_uv]
      simpa using inner_lincomb_p28 hu hv huv w 0 cs sn
    rw [hY_proj.1, hinC]

private lemma incenter_AEF_eq
    (A B C u v eB eC : ℝ²) (a b c cs sn : ℝ)
    (tri : AffineIndependent ℝ ![A, B, C])
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hcs_pos : 0 < cs) (hsn_pos : 0 < sn)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (heB_norm : inner ℝ eB eB = 1) (heC_norm : inner ℝ eC eC = 1)
    (heB_uv : eB = cs • u + (-sn) • v) (heC_uv : eC = cs • u + sn • v)
    (hBA : B - A = c • eB) (hCA : C - A = b • eC)
    (ha2 : a ^ 2 = (c - b) ^ 2 * cs ^ 2 + (c + b) ^ 2 * sn ^ 2)
    (tri2 : AffineIndependent ℝ ![A, altitudeFoot ⟨![A, B, C], tri⟩ 1,
      altitudeFoot ⟨![A, B, C], tri⟩ 2]) :
    let E := altitudeFoot ⟨![A, B, C], tri⟩ 1
    let F := altitudeFoot ⟨![A, B, C], tri⟩ 2
    incenter ⟨![A, E, F], tri2⟩ - A =
      (b * c * (cs ^ 2 - sn ^ 2) / (a + b + c)) • eB +
      (b * c * (cs ^ 2 - sn ^ 2) / (a + b + c)) • eC := by
  intro E F
  set T : Simplex ℝ ℝ² 2 := ⟨![A, B, C], tri⟩
  set T' : Simplex ℝ ℝ² 2 := ⟨![A, E, F], tri2⟩
  set cosA : ℝ := cs ^ 2 - sn ^ 2
  have heB_eC : inner ℝ eB eC = cosA := by
    rw [heB_uv, heC_uv, inner_lincomb_p28 hu hv huv]; simp only [cosA]; ring
  have hE_uv : E - A = (c * cosA) • eC := by
    have hEmem := T.altitudeFoot_mem_affineSpan_faceOpposite 1
    have hrange : Set.range (T.faceOpposite 1).points = {A, C} := by
      rw [Simplex.range_faceOpposite_points]
      ext p
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rcases fin3_ne_eq_or_eq 1 0 2 m (by decide) (by decide) (by decide) hm with rfl | rfl
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rw [hrange, Set.pair_comm] at hEmem
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul_p28.mp hEmem
    have hEA : E - A = (t * b) • eC := by rw [ht, hCA, smul_smul]
    have horth : inner ℝ (B - E) (C - A) = 0 := by
      have hvsub := vsub_orthogonalProjection_mem_direction_orthogonal
        (affineSpan ℝ (Set.range (T.faceOpposite 1).points)) (T.points 1)
      rw [Submodule.mem_orthogonal] at hvsub
      have hdir : C -ᵥ A ∈ (affineSpan ℝ (Set.range (T.faceOpposite 1).points)).direction := by
        rw [hrange, direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert _ _)
      have h0 := hvsub (C -ᵥ A) hdir
      rw [real_inner_comm] at h0
      simpa only [E, T, Simplex.altitudeFoot, Simplex.orthogonalProjectionSpan, vsub_eq_sub] using h0
    rw [hCA, inner_smul_right] at horth
    have heC0 : inner ℝ (B - E) eC = 0 := (mul_eq_zero.mp horth).resolve_left hb_pos.ne'
    have hBE : B - E = (B - A) - (E - A) := by abel
    rw [hBE, inner_sub_left, hBA, inner_smul_left, RCLike.conj_to_real, heB_eC, hEA,
      inner_smul_left, RCLike.conj_to_real, heC_norm, mul_one] at heC0
    rw [hEA, show t * b = c * cosA by linarith]
  have hF_uv : F - A = (b * cosA) • eB := by
    have hFmem := T.altitudeFoot_mem_affineSpan_faceOpposite 2
    have hrange : Set.range (T.faceOpposite 2).points = {A, B} := by
      rw [Simplex.range_faceOpposite_points]
      ext p
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rcases fin3_ne_eq_or_eq 2 0 1 m (by decide) (by decide) (by decide) hm with rfl | rfl
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
    rw [hrange, Set.pair_comm] at hFmem
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul_p28.mp hFmem
    have hFA : F - A = (t * c) • eB := by rw [ht, hBA, smul_smul]
    have horth : inner ℝ (C - F) (B - A) = 0 := by
      have hvsub := vsub_orthogonalProjection_mem_direction_orthogonal
        (affineSpan ℝ (Set.range (T.faceOpposite 2).points)) (T.points 2)
      rw [Submodule.mem_orthogonal] at hvsub
      have hdir : B -ᵥ A ∈ (affineSpan ℝ (Set.range (T.faceOpposite 2).points)).direction := by
        rw [hrange, direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert _ _)
      have h0 := hvsub (B -ᵥ A) hdir
      rw [real_inner_comm] at h0
      simpa only [F, T, Simplex.altitudeFoot, Simplex.orthogonalProjectionSpan, vsub_eq_sub] using h0
    rw [hBA, inner_smul_right] at horth
    have heB0 : inner ℝ (C - F) eB = 0 := (mul_eq_zero.mp horth).resolve_left hc_pos.ne'
    have hCF : C - F = (C - A) - (F - A) := by abel
    rw [hCF, inner_sub_left, hCA, inner_smul_left, RCLike.conj_to_real, real_inner_comm, heB_eC, hFA,
      inner_smul_left, RCLike.conj_to_real, heB_norm, mul_one] at heB0
    rw [hFA, show t * c = b * cosA by linarith]
  have hcosA_ne : cosA ≠ 0 := by
    intro h0
    have hEA : E = A := sub_eq_zero.mp (by rw [hE_uv, h0, mul_zero, zero_smul])
    exact tri2.injective.ne (by decide : (1 : Fin 3) ≠ 0) hEA
  have habs_cosA : 0 < |cosA| := abs_pos.mpr hcosA_ne
  have heBn : ‖eB‖ = 1 :=
    eq_of_sq_eq_sq_of_nonneg_p28 (norm_nonneg _) zero_le_one (by rw [← real_inner_self_eq_norm_sq, heB_norm]; ring)
  have heCn : ‖eC‖ = 1 :=
    eq_of_sq_eq_sq_of_nonneg_p28 (norm_nonneg _) zero_le_one (by rw [← real_inner_self_eq_norm_sq, heC_norm]; ring)
  have hd_AE : dist A E = c * |cosA| := by
    rw [dist_comm, dist_eq_norm, hE_uv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos, heCn, mul_one]
  have hd_AF : dist A F = b * |cosA| := by
    rw [dist_comm, dist_eq_norm, hF_uv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hb_pos, heBn, mul_one]
  have hd_EF : dist E F = a * |cosA| := by
    have hEF : E - F = ((c - b) * cosA * cs) • u + ((c + b) * cosA * sn) • v := by
      have : E - F = (E - A) - (F - A) := by abel
      rw [this, hE_uv, hF_uv, heC_uv, heB_uv]; module
    have hsq : dist E F ^ 2 = (a * |cosA|) ^ 2 := by
      rw [dist_sq_lincomb_p28 hu hv huv hEF, mul_pow a |cosA| 2, sq_abs]
      linear_combination -cosA ^ 2 * ha2
    exact eq_of_sq_eq_sq_of_nonneg_p28 dist_nonneg (by positivity) hsq
  set Δ : ℝ := 2 * b * c * cs * sn * cosA ^ 2
  have hΔ_pos : 0 < Δ := by positivity
  have hE_u : inner ℝ (E - A) u = c * cosA * cs := by
    rw [hE_uv, heC_uv]
    have h1 : (c * cosA) • (cs • u + sn • v) = (c * cosA * cs) • u + (c * cosA * sn) • v := by module
    rw [h1]; simpa using inner_lincomb_p28 hu hv huv (c * cosA * cs) (c * cosA * sn) 1 0
  have hE_v : inner ℝ (E - A) v = c * cosA * sn := by
    rw [hE_uv, heC_uv]
    have h1 : (c * cosA) • (cs • u + sn • v) = (c * cosA * cs) • u + (c * cosA * sn) • v := by module
    rw [h1]; simpa using inner_lincomb_p28 hu hv huv (c * cosA * cs) (c * cosA * sn) 0 1
  have hF_u : inner ℝ (F - A) u = b * cosA * cs := by
    rw [hF_uv, heB_uv]
    have h1 : (b * cosA) • (cs • u + (-sn) • v) = (b * cosA * cs) • u + (-b * cosA * sn) • v := by module
    rw [h1]; simpa using inner_lincomb_p28 hu hv huv (b * cosA * cs) (-b * cosA * sn) 1 0
  have hF_v : inner ℝ (F - A) v = -b * cosA * sn := by
    rw [hF_uv, heB_uv]
    have h1 : (b * cosA) • (cs • u + (-sn) • v) = (b * cosA * cs) • u + (-b * cosA * sn) • v := by module
    rw [h1]; simpa using inner_lincomb_p28 hu hv huv (b * cosA * cs) (-b * cosA * sn) 0 1
  have hh0 : T'.height 0 * (a * |cosA|) = Δ := by
    have h := height_mul_dist_eq_abs_det hu hv huv T' (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    simp only [T', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h
    rw [hd_EF] at h
    have hAE' : A - E = -(E - A) := by abel
    have hFE' : F - E = (F - A) - (E - A) := by abel
    rw [hAE', hFE', inner_neg_left, inner_neg_left, inner_sub_left (F - A),
      inner_sub_left (F - A), hE_u, hE_v, hF_u, hF_v] at h
    have hval : -(c * cosA * cs) * (-b * cosA * sn - c * cosA * sn) -
        -(c * cosA * sn) * (b * cosA * cs - c * cosA * cs) = Δ := by simp only [Δ]; ring
    rw [hval, abs_of_pos hΔ_pos] at h
    exact h
  have hh1 : T'.height 1 * (b * |cosA|) = Δ := by
    have h := height_mul_dist_eq_abs_det hu hv huv T' (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
    simp only [T', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h
    rw [hd_AF, hE_u, hE_v, hF_u, hF_v] at h
    have hval : c * cosA * cs * (-b * cosA * sn) - c * cosA * sn * (b * cosA * cs) = -Δ := by
      simp only [Δ]; ring
    rw [hval, abs_neg, abs_of_pos hΔ_pos] at h
    exact h
  have hh2 : T'.height 2 * (c * |cosA|) = Δ := by
    have h := height_mul_dist_eq_abs_det hu hv huv T' (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    simp only [T', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h
    rw [hd_AE, hE_u, hE_v, hF_u, hF_v] at h
    have hval : b * cosA * cs * (c * cosA * sn) - -b * cosA * sn * (c * cosA * cs) = Δ := by
      simp only [Δ]; ring
    rw [hval, abs_of_pos hΔ_pos] at h
    exact h
  have hinv0 : (T'.height 0)⁻¹ = a * |cosA| / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity)]; exact hh0
  have hinv1 : (T'.height 1)⁻¹ = b * |cosA| / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity)]; exact hh1
  have hinv2 : (T'.height 2)⁻¹ = c * |cosA| / Δ := by
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity)]; exact hh2
  have hsum_unnorm : ∑ i, T'.excenterWeightsUnnorm ∅ i = (a + b + c) * |cosA| / Δ := by
    rw [Fin.sum_univ_three]
    simp only [Simplex.excenterWeightsUnnorm_empty_apply]
    rw [hinv0, hinv1, hinv2]
    ring
  have habc : a + b + c ≠ 0 := by positivity
  have hw1 : T'.excenterWeights ∅ 1 = b / (a + b + c) := by
    simp only [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul]
    rw [hsum_unnorm, Simplex.excenterWeightsUnnorm_empty_apply, hinv1]
    field_simp
  have hw2 : T'.excenterWeights ∅ 2 = c / (a + b + c) := by
    simp only [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul]
    rw [hsum_unnorm, Simplex.excenterWeightsUnnorm_empty_apply, hinv2]
    field_simp
  have hsum1 : ∑ i, T'.excenterWeights ∅ i = 1 := T'.excenterExists_empty.sum_excenterWeights_eq_one
  have hcomb : T'.incenter - A = ∑ i : Fin 3, T'.excenterWeights ∅ i • (T'.points i - A) := by
    have h := Finset.sum_smul_vsub_const_eq_affineCombination_vsub (k := ℝ) Finset.univ
      (T'.excenterWeights ∅) T'.points A hsum1
    simpa only [T', Simplex.incenter_eq_affineCombination, vsub_eq_sub] using h.symm
  change T'.incenter - A = _
  rw [hcomb]
  simp only [Fin.sum_univ_three, T', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_self, smul_zero, zero_add,
    hw1, hw2, hE_uv, hF_uv, smul_smul, cosA]
  rw [add_comm]
  congr 1 <;> (congr 1; ring)

end PBBasic028Proof

theorem PBBasic028
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (ω : Sphere ℝ²) -- ω is the 9-point (Euler) circle
    (hω : midpoint ℝ A B ∈ ω ∧ midpoint ℝ B C ∈ ω ∧ midpoint ℝ C A ∈ ω)
    (W : Sphere ℝ²) (X Y : ℝ²) -- W is a circle that
    (hX : W.IsTangentAt X (affineSpan ℝ {A, B})) -- is tangent to AB at X
    (hY : W.IsTangentAt Y (affineSpan ℝ {A, C})) -- is tangent to AC at Y
    (tangent : W.IsExtTangent ω) -- is externally tangent to the 9-point circle
    (inside : W.center ∈ convexHull ℝ {A, B, C}) : -- and the center of W is inside triangle ABC
    let E := altitudeFoot ⟨![A, B, C], tri⟩ 1 -- E is the foot from B
    let F := altitudeFoot ⟨![A, B, C], tri⟩ 2 -- F is the foot from C
    let H := Triangle.orthocenter ⟨![A, B, C], tri⟩ -- H is the orthocenter
    ∀ tri2 : AffineIndependent ℝ ![A, E, F], -- aux assumption to take the incenter
    let I' := incenter ⟨![A, E, F], tri2⟩ -- I' is the incenter of AEF
    -- then all `dist A X`, `dist X I'`, `dist I' Y`, `dist Y A` are equal
    List.Pairwise (· = ·) [dist A X, dist X I', dist I' Y, dist Y A] := by
  intro E F H tri2 I'
  have hAB : B ≠ A := tri.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hAC : C ≠ A := tri.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hBC : B ≠ C := tri.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  set c : ℝ := dist B A
  set b : ℝ := dist C A
  set a : ℝ := dist B C
  have hc_pos : 0 < c := dist_pos.mpr hAB
  have hb_pos : 0 < b := dist_pos.mpr hAC
  have ha_pos : 0 < a := dist_pos.mpr hBC
  set eB : ℝ² := c⁻¹ • (B - A)
  set eC : ℝ² := b⁻¹ • (C - A)
  have heB_norm : inner ℝ eB eB = 1 := by
    simp only [eB, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, ← dist_eq_norm]
    have h1 : dist B A = c := rfl
    rw [h1]; field_simp
  have heC_norm : inner ℝ eC eC = 1 := by
    simp only [eC, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, ← dist_eq_norm]
    have h1 : dist C A = b := rfl
    rw [h1]; field_simp
  have hBA : B - A = c • eB := by
    simp only [eB, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hCA : C - A = b • eC := by
    simp only [eC, smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
  have heB_add_ne : eB + eC ≠ 0 := by
    intro h0
    have hrel : (b⁻¹) • (C - A) + (c⁻¹) • (B - A) = 0 := by
      have : eC + eB = 0 := by rw [add_comm]; exact h0
      exact this
    have hsum0 : ∑ i : Fin 3, (![-(b⁻¹ + c⁻¹), c⁻¹, b⁻¹] : Fin 3 → ℝ) i = 0 := by
      simp [Fin.sum_univ_three]
    have haff : (Finset.univ : Finset (Fin 3)).weightedVSub ![A, B, C] ![-(b⁻¹ + c⁻¹), c⁻¹, b⁻¹] = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum0 A]
      simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, vsub_eq_sub,
        sub_self, smul_zero, zero_add]
      rw [add_comm]; exact hrel
    have hw := tri Finset.univ ![-(b⁻¹ + c⁻¹), c⁻¹, b⁻¹] hsum0 haff 1 (Finset.mem_univ _)
    simp at hw
    exact hc_pos.ne' hw
  have heC_sub_ne : eC - eB ≠ 0 := by
    intro h0
    have hrel : (b⁻¹) • (C - A) + (-c⁻¹) • (B - A) = 0 := by
      simpa only [eC, eB, neg_smul, ← sub_eq_add_neg] using h0
    have hsum0 : ∑ i : Fin 3, (![c⁻¹ - b⁻¹, -c⁻¹, b⁻¹] : Fin 3 → ℝ) i = 0 := by
      simp [Fin.sum_univ_three]; ring
    have haff : (Finset.univ : Finset (Fin 3)).weightedVSub ![A, B, C] ![c⁻¹ - b⁻¹, -c⁻¹, b⁻¹] = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum0 A]
      simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, vsub_eq_sub,
        sub_self, smul_zero, zero_add]
      rw [add_comm]; exact hrel
    have hw := tri Finset.univ ![c⁻¹ - b⁻¹, -c⁻¹, b⁻¹] hsum0 haff 2 (Finset.mem_univ _)
    simp at hw
    exact hb_pos.ne' hw
  set cs : ℝ := ‖eB + eC‖ / 2
  set sn : ℝ := ‖eC - eB‖ / 2
  have hcs_pos : 0 < cs := div_pos (norm_pos_iff.mpr heB_add_ne) two_pos
  have hsn_pos : 0 < sn := div_pos (norm_pos_iff.mpr heC_sub_ne) two_pos
  have hcs_sn : cs ^ 2 + sn ^ 2 = 1 := by
    have h1 : ‖eB + eC‖ ^ 2 = 2 + 2 * inner ℝ eB eC := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        heB_norm, heC_norm, real_inner_comm eC eB]; ring
    have h2 : ‖eC - eB‖ ^ 2 = 2 - 2 * inner ℝ eB eC := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        heB_norm, heC_norm, real_inner_comm eC eB]; ring
    simp only [cs, sn]
    linear_combination (h1 + h2) / 4
  set u : ℝ² := (2 * cs)⁻¹ • (eB + eC)
  set v : ℝ² := (2 * sn)⁻¹ • (eC - eB)
  have hu : inner ℝ u u = 1 := by
    simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, cs]
    have hne : ‖eB + eC‖ ≠ 0 := norm_ne_zero_iff.mpr heB_add_ne
    field_simp
  have hv : inner ℝ v v = 1 := by
    simp only [v, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, sn]
    have hne : ‖eC - eB‖ ≠ 0 := norm_ne_zero_iff.mpr heC_sub_ne
    field_simp
  have huv : inner ℝ u v = 0 := by
    simp only [u, v, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_add_left, inner_sub_right, heB_norm, heC_norm, real_inner_comm eC eB]
    ring
  have heB_uv : eB = cs • u + (-sn) • v := by
    simp only [u, v, smul_smul]
    have h1 : cs * (2 * cs)⁻¹ = 1 / 2 := by field_simp
    have h2 : (-sn) * (2 * sn)⁻¹ = -(1 / 2) := by field_simp
    rw [h1, h2]; module
  have heC_uv : eC = cs • u + sn • v := by
    simp only [u, v, smul_smul]
    have h1 : cs * (2 * cs)⁻¹ = 1 / 2 := by field_simp
    have h2 : sn * (2 * sn)⁻¹ = 1 / 2 := by field_simp
    rw [h1, h2]; module
  have ha2 : a ^ 2 = (c - b) ^ 2 * cs ^ 2 + (c + b) ^ 2 * sn ^ 2 := by
    have hBC_uv : B - C = ((c - b) * cs) • u + (-(c + b) * sn) • v := by
      have : B - C = (B - A) - (C - A) := by abel
      rw [this, hBA, hCA, heB_uv, heC_uv]; module
    have h := dist_sq_lincomb_p28 hu hv huv hBC_uv
    simp only [a]
    linear_combination h
  -- Apply the 3 modular lemmas
  obtain ⟨hω_c, hω_r⟩ := nine_point_circle_eq A B C u v eB eC a b c cs sn ω
    ha_pos hb_pos hc_pos hcs_pos hsn_pos hcs_sn hu hv huv heB_uv heC_uv hBA hCA ha2 hω
  obtain ⟨w, hw_eq, hXA_eq, hYA_eq⟩ := tangent_circle_w_eq A B C X Y u v eB eC a b c cs sn ω W
    ha_pos hb_pos hc_pos hcs_pos hsn_pos hcs_sn hu hv huv heB_norm heC_norm
    heB_uv heC_uv hBA hCA ha2 hω_c hω_r hX hY tangent inside
  have hI'_eq := incenter_AEF_eq A B C u v eB eC a b c cs sn tri
    ha_pos hb_pos hc_pos hcs_pos hsn_pos hu hv huv heB_norm heC_norm
    heB_uv heC_uv hBA hCA ha2 tri2
  have hcoeff : b * c * (cs ^ 2 - sn ^ 2) / (a + b + c) = w * cs := by
    have habc : a + b + c ≠ 0 := by positivity
    rw [div_eq_iff habc]
    linear_combination -hw_eq
  have hrhomb : I' - A = (X - A) + (Y - A) := by
    change incenter ⟨![A, E, F], tri2⟩ - A = (X - A) + (Y - A)
    rw [hI'_eq, hcoeff, hXA_eq, hYA_eq]
  have heBn : ‖eB‖ = 1 :=
    eq_of_sq_eq_sq_of_nonneg_p28 (norm_nonneg _) zero_le_one (by rw [← real_inner_self_eq_norm_sq, heB_norm]; ring)
  have heCn : ‖eC‖ = 1 :=
    eq_of_sq_eq_sq_of_nonneg_p28 (norm_nonneg _) zero_le_one (by rw [← real_inner_self_eq_norm_sq, heC_norm]; ring)
  have hd_AX : dist A X = |w * cs| := by
    rw [dist_comm, dist_eq_norm, hXA_eq, norm_smul, Real.norm_eq_abs, heBn, mul_one]
  have hd_YA : dist Y A = |w * cs| := by
    rw [dist_eq_norm, hYA_eq, norm_smul, Real.norm_eq_abs, heCn, mul_one]
  have hd_XI' : dist X I' = |w * cs| := by
    have h : X - I' = -(Y - A) := by
      have : X - I' = (X - A) - (I' - A) := by abel
      rw [this, hrhomb]; abel
    rw [dist_eq_norm, h, norm_neg, ← dist_eq_norm, hd_YA]
  have hd_I'Y : dist I' Y = |w * cs| := by
    have h : I' - Y = X - A := by
      have : I' - Y = (I' - A) - (Y - A) := by abel
      rw [this, hrhomb]; abel
    rw [dist_eq_norm, h, ← dist_eq_norm, dist_comm, hd_AX]
  simp [hd_AX, hd_XI', hd_I'Y, hd_YA]
