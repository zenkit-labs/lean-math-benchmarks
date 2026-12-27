import Mathlib

/-
Let $H$ be the orthocenter of an acute-angled triangle $A B C$, and let $D, E, F$ be the feet of the altitudes from vertices $A, B, C$ to the opposite sides, respectively. Let $G$ be the midpoint of $B C$. Let $I, J$ be the feet of the perpendiculars from $B, C$ to $AG$, respectively. Let $K (\neq D)$ be the second intersection of the circumcircles of triangle $D I F$ and triangle $D J E$. Let $M$ be the midpoint of segment $A H$. Let $L$ be the foot of the perpendicular from $M$ to $A G$. Let $R (\neq G)$ be the second intersection of the circumcircle of triangle $A H G$ with $B C$. Let $S$ be the intersection of line $A H$ and $E F$. Let $N$ be the foot of the perpendicular from point $D$ to $R S$. Let $O$ be the midpoint of segment $D N$. Let line $D N$ intersect the circumcircle of triangle $D K L$ again at point $P (\neq D)$. Let $Q (\neq C)$ be the second intersection of the circumcircle of triangle $O C P$ and line $B C$. Prove that $A B=A Q$.
-/

open Affine Simplex EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private def rot90 (u : ℝ²) : ℝ² := WithLp.toLp 2 ![-u 1, u 0]

private lemma inner_r2 (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inner_u_rot90 (u : ℝ²) : inner ℝ u (rot90 u) = 0 := by
  rw [inner_r2]
  change u 0 * (-u 1) + u 1 * u 0 = 0
  ring

private lemma inner_onb {u : ℝ²} (hu : inner ℝ u u = 1) (w₁ w₂ : ℝ²) :
    inner ℝ w₁ w₂ =
      inner ℝ w₁ u * inner ℝ w₂ u + inner ℝ w₁ (rot90 u) * inner ℝ w₂ (rot90 u) := by
  rw [inner_r2] at hu
  rw [inner_r2, inner_r2, inner_r2, inner_r2, inner_r2]
  change w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1 =
    (w₁ 0 * u 0 + w₁ 1 * u 1) * (w₂ 0 * u 0 + w₂ 1 * u 1) +
    (w₁ 0 * (-u 1) + w₁ 1 * u 0) * (w₂ 0 * (-u 1) + w₂ 1 * u 0)
  linear_combination -(w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) * hu

private lemma dist_sq_onb {u : ℝ²} (hu : inner ℝ u u = 1) (P Q : ℝ²) :
    dist P Q ^ 2 = (inner ℝ (P - Q) u) ^ 2 + (inner ℝ (P - Q) (rot90 u)) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_onb hu (P - Q) (P - Q)]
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

private lemma inner_sub_eq (D u P Q : ℝ²) :
    inner ℝ (P - Q) u = inner ℝ (P - D) u - inner ℝ (Q - D) u := by
  rw [← inner_sub_left]; congr 1; abel

private lemma inner_coords {u : ℝ²} (hu : inner ℝ u u = 1) (D P Q R S : ℝ²) :
    inner ℝ (P - Q) (R - S) =
      (inner ℝ (P - D) u - inner ℝ (Q - D) u) * (inner ℝ (R - D) u - inner ℝ (S - D) u) +
      (inner ℝ (P - D) (rot90 u) - inner ℝ (Q - D) (rot90 u)) *
      (inner ℝ (R - D) (rot90 u) - inner ℝ (S - D) (rot90 u)) := by
  rw [inner_onb hu, inner_sub_eq D u P Q, inner_sub_eq D u R S,
      inner_sub_eq D (rot90 u) P Q, inner_sub_eq D (rot90 u) R S]

private lemma dist_sq_coords {u : ℝ²} (hu : inner ℝ u u = 1) (D P Q : ℝ²) :
    dist P Q ^ 2 =
      (inner ℝ (P - D) u - inner ℝ (Q - D) u) ^ 2 +
      (inner ℝ (P - D) (rot90 u) - inner ℝ (Q - D) (rot90 u)) ^ 2 := by
  rw [dist_sq_onb hu, inner_sub_eq D u P Q, inner_sub_eq D (rot90 u) P Q]

private lemma collinear_det_zero {u : ℝ²} (D P Q R : ℝ²) (h : Collinear ℝ ({P, Q, R} : Set ℝ²)) :
    (inner ℝ (P - D) u - inner ℝ (R - D) u) * (inner ℝ (Q - D) (rot90 u) - inner ℝ (R - D) (rot90 u)) =
    (inner ℝ (P - D) (rot90 u) - inner ℝ (R - D) (rot90 u)) * (inner ℝ (Q - D) u - inner ℝ (R - D) u) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨r₁, hr₁⟩ := hv P (by simp)
  obtain ⟨r₂, hr₂⟩ := hv Q (by simp)
  obtain ⟨r₃, hr₃⟩ := hv R (by simp)
  have hPR : P - R = (r₁ - r₃) • v := by rw [hr₁, hr₃, vadd_eq_add, vadd_eq_add]; module
  have hQR : Q - R = (r₂ - r₃) • v := by rw [hr₂, hr₃, vadd_eq_add, vadd_eq_add]; module
  rw [← inner_sub_eq D u P R, ← inner_sub_eq D (rot90 u) Q R,
      ← inner_sub_eq D (rot90 u) P R, ← inner_sub_eq D u Q R,
      hPR, hQR, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]; ring

private lemma mem_line_det_zero {u : ℝ²} (D P Q R : ℝ²) (h : R ∈ affineSpan ℝ {P, Q}) :
    (inner ℝ (R - D) u - inner ℝ (Q - D) u) * (inner ℝ (P - D) (rot90 u) - inner ℝ (Q - D) (rot90 u)) =
    (inner ℝ (R - D) (rot90 u) - inner ℝ (Q - D) (rot90 u)) * (inner ℝ (P - D) u - inner ℝ (Q - D) u) := by
  obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp h
  rw [← inner_sub_eq D u R Q, ← inner_sub_eq D (rot90 u) P Q,
      ← inner_sub_eq D (rot90 u) R Q, ← inner_sub_eq D u P Q,
      ht, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]; ring

private lemma orthProj_eqs {u : ℝ²} (hu : inner ℝ u u = 1) (D P Q Y X : ℝ²)
    (hX : X = orthogonalProjection (affineSpan ℝ {P, Q}) Y) :
    (inner ℝ (X - D) u - inner ℝ (Q - D) u) * (inner ℝ (P - D) (rot90 u) - inner ℝ (Q - D) (rot90 u)) =
      (inner ℝ (X - D) (rot90 u) - inner ℝ (Q - D) (rot90 u)) * (inner ℝ (P - D) u - inner ℝ (Q - D) u) ∧
    (inner ℝ (P - D) u - inner ℝ (Q - D) u) * (inner ℝ (Y - D) u - inner ℝ (X - D) u) +
      (inner ℝ (P - D) (rot90 u) - inner ℝ (Q - D) (rot90 u)) *
      (inner ℝ (Y - D) (rot90 u) - inner ℝ (X - D) (rot90 u)) = 0 := by
  have hne : Nonempty (affineSpan ℝ ({P, Q} : Set ℝ²)) := ⟨⟨P, subset_affineSpan ℝ _ (by simp)⟩⟩
  have hmem : X ∈ affineSpan ℝ ({P, Q} : Set ℝ²) := by rw [hX]; exact EuclideanGeometry.orthogonalProjection_mem Y
  have horth : Y - X ∈ (affineSpan ℝ ({P, Q} : Set ℝ²)).directionᗮ := by
    rw [hX, ← vsub_eq_sub]
    exact EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ Y
  rw [mem_direction_pair_orth_iff, inner_coords hu D] at horth
  exact ⟨mem_line_det_zero D P Q X hmem, horth⟩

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

private lemma eq_of_sq_eq_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  have hfac : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith

private lemma ne_zero_coords_of_ne {u : ℝ²} (hu : inner ℝ u u = 1) {D P Q : ℝ²} (hne : P ≠ Q) :
    (inner ℝ (P - D) u - inner ℝ (Q - D) u) ^ 2 +
    (inner ℝ (P - D) (rot90 u) - inner ℝ (Q - D) (rot90 u)) ^ 2 ≠ 0 := by
  rw [← dist_sq_coords hu D P Q]
  exact pow_ne_zero 2 (dist_ne_zero.mpr hne)

private lemma cospherical_eq_zero {u : ℝ²} (hu : inner ℝ u u = 1) (D : ℝ²)
    {s : Set ℝ²} (hD : D ∈ s) (hc : Cospherical s) :
    ∃ u₀ v₀ : ℝ, ∀ X ∈ s,
      u₀ * inner ℝ (X - D) u + v₀ * inner ℝ (X - D) (rot90 u) =
      inner ℝ (X - D) u ^ 2 + inner ℝ (X - D) (rot90 u) ^ 2 := by
  obtain ⟨O, r, hO⟩ := (EuclideanGeometry.cospherical_def s).mp hc
  refine ⟨2 * inner ℝ (O - D) u, 2 * inner ℝ (O - D) (rot90 u), ?_⟩
  intro X hX
  have h1 : dist D O ^ 2 = r ^ 2 := by rw [hO D hD]
  have h2 : dist X O ^ 2 = r ^ 2 := by rw [hO X hX]
  rw [dist_sq_coords hu D] at h1 h2
  simp only [sub_self, inner_zero_left] at h1
  linarith

private lemma cospherical_eq_gen {u : ℝ²} (hu : inner ℝ u u = 1) (D : ℝ²)
    {s : Set ℝ²} (hc : Cospherical s) :
    ∃ x₀ y₀ w : ℝ, ∀ X ∈ s,
      inner ℝ (X - D) u ^ 2 + inner ℝ (X - D) (rot90 u) ^ 2 -
      2 * x₀ * inner ℝ (X - D) u - 2 * y₀ * inner ℝ (X - D) (rot90 u) + w = 0 := by
  obtain ⟨O, r, hO⟩ := (EuclideanGeometry.cospherical_def s).mp hc
  refine ⟨inner ℝ (O - D) u, inner ℝ (O - D) (rot90 u),
    inner ℝ (O - D) u ^ 2 + inner ℝ (O - D) (rot90 u) ^ 2 - r ^ 2, ?_⟩
  intro X hX
  have h1 : dist X O ^ 2 = r ^ 2 := by rw [hO X hX]
  rw [dist_sq_coords hu D] at h1
  linarith

private lemma foot_lin_solve {a d y0 x y : ℝ} (hd : a ^ 2 + d ^ 2 ≠ 0)
    (h1 : (x - d) * a = y * (-d))
    (h2 : (-d) * (y0 - x) + a * (-y) = 0) :
    x = d * (a ^ 2 + d * y0) / (a ^ 2 + d ^ 2) ∧ y = a * d * (d - y0) / (a ^ 2 + d ^ 2) := by
  constructor
  · field_simp; linear_combination a * h1 + d * h2
  · field_simp; linear_combination d * h1 - a * h2

private lemma foot_L_solve {a b c g x y : ℝ} (ha : a ≠ 0) (hd : a ^ 2 + g ^ 2 ≠ 0)
    (h1 : (x - g) * a = y * (-g))
    (h2 : (-g) * (-x) + a * ((a ^ 2 - b * c) / (2 * a) - y) = 0) :
    x = g * (a ^ 2 + b * c) / (2 * (a ^ 2 + g ^ 2)) ∧
    y = a * (2 * g ^ 2 + a ^ 2 - b * c) / (2 * (a ^ 2 + g ^ 2)) := by
  have h2' : 2 * g * x + (a ^ 2 - b * c) - 2 * a * y = 0 := by
    field_simp at h2; linear_combination h2
  constructor
  · field_simp; linear_combination 2 * a * h1 + g * h2'
  · field_simp; linear_combination 2 * g * h1 - a * h2'

-- Pure ℝ algebraic core 1: R, S, N, O and b + c ≠ 0
private lemma pb009_part1
    {a b c rx sx sy nx ny ox oy : ℝ}
    (ha : a ≠ 0) (hb : b < 0) (hc : 0 < c) (h_a2_bc : 0 < a ^ 2 + b * c)
    (hRG_ne : rx ≠ (b + c) / 2)
    (hR_circ : ∃ x₀ y₀ w : ℝ,
      rx ^ 2 - 2 * x₀ * rx + w = 0 ∧
      a ^ 2 - 2 * y₀ * a + w = 0 ∧
      (-b * c / a) ^ 2 - 2 * y₀ * (-b * c / a) + w = 0 ∧
      ((b + c) / 2) ^ 2 - 2 * x₀ * ((b + c) / 2) + w = 0)
    (hSx : sx = 0)
    (hS_EF : (sx - b * (a ^ 2 + b * c) / (a ^ 2 + b ^ 2)) *
        (a * c * (c - b) / (a ^ 2 + c ^ 2) - a * b * (b - c) / (a ^ 2 + b ^ 2)) =
      (sy - a * b * (b - c) / (a ^ 2 + b ^ 2)) *
        (c * (a ^ 2 + b * c) / (a ^ 2 + c ^ 2) - b * (a ^ 2 + b * c) / (a ^ 2 + b ^ 2)))
    (hN1 : (nx - sx) * (0 - sy) = (ny - sy) * (rx - sx))
    (hN2 : (rx - sx) * (0 - nx) + (0 - sy) * (0 - ny) = 0)
    (hOx : ox = nx / 2) (hOy : oy = ny / 2) :
    let p0x := b + c
    let p0y := (a ^ 2 - b * c) / a
    let p0sq := p0x ^ 2 + p0y ^ 2
    b + c ≠ 0 ∧ 0 < p0sq ∧
    nx = -2 * b * c * p0x / p0sq ∧ ny = -2 * b * c * p0y / p0sq ∧
    ox = -b * c * p0x / p0sq ∧ oy = -b * c * p0y / p0sq := by
  have hbc_neg : b * c < 0 := mul_neg_of_neg_of_pos hb hc
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ha2_sub_bc_pos : 0 < a ^ 2 - b * c := by linarith
  have ha2_b2_pos : 0 < a ^ 2 + b ^ 2 := by positivity
  have ha2_c2_pos : 0 < a ^ 2 + c ^ 2 := by positivity
  obtain ⟨x₀, y₀, w, hR', hA', hH', hG'⟩ := hR_circ
  have hAH_ne : a ≠ -b * c / a := by
    intro heq
    have : a ^ 2 = -b * c := by
      have hmul := congrArg (· * a) heq
      field_simp at hmul; linarith
    linarith
  have h2y₀ : 2 * y₀ = a + -b * c / a := by
    have hsub : (a - (-b * c / a)) * (a + (-b * c / a) - 2 * y₀) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hAH_ne
    · linarith
  have hw_eq : w = -b * c := by
    have hmul : 2 * y₀ * a = a ^ 2 - b * c := by rw [h2y₀]; field_simp; ring
    linarith
  have hbc_sum_ne : b + c ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hG'
    linarith
  have hrx : rx = -2 * b * c / (b + c) := by
    have h2x₀ : 2 * x₀ = rx + (b + c) / 2 := by
      have hsub : (rx - (b + c) / 2) * (rx + (b + c) / 2 - 2 * x₀) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hRG_ne
      · linarith
    have hG2 : ((b + c) / 2) ^ 2 - (rx + (b + c) / 2) * ((b + c) / 2) - b * c = 0 := by
      rw [← h2x₀]; linarith
    field_simp at hG2 ⊢
    linear_combination -hG2 / 2
  have hsy : sy = -2 * a * b * c / (a ^ 2 - b * c) := by
    rw [hSx] at hS_EF
    field_simp at hS_EF ⊢
    have hfac : (sy * (a ^ 2 - b * c) + 2 * a * b * c) *
        ((a ^ 2 + b ^ 2) * (a ^ 2 + b * c) * (c - b)) = 0 := by
      linear_combination -hS_EF
    have hpos : 0 < (a ^ 2 + b ^ 2) * (a ^ 2 + b * c) * (c - b) :=
      mul_pos (mul_pos ha2_b2_pos h_a2_bc) (by linarith)
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  dsimp only
  set p0x : ℝ := b + c
  set p0y : ℝ := (a ^ 2 - b * c) / a
  set p0sq : ℝ := p0x ^ 2 + p0y ^ 2
  have hp0y_ne : p0y ≠ 0 := div_ne_zero ha2_sub_bc_pos.ne' ha
  have hp0sq_pos : 0 < p0sq := by
    have : 0 < p0y ^ 2 := sq_pos_of_ne_zero hp0y_ne
    nlinarith [sq_nonneg p0x]
  rw [hSx, hrx, hsy] at hN1 hN2
  have hR_eq : -2 * b * c / (b + c) = -2 * b * c / p0x := rfl
  have hS_eq : -2 * a * b * c / (a ^ 2 - b * c) = -2 * b * c / p0y := by
    dsimp only [p0y]; field_simp
  rw [hR_eq, hS_eq] at hN1 hN2
  have heq1 : p0x * nx + p0y * ny = -2 * b * c := by
    field_simp at hN1
    have hfac : (2 * b * c) * (p0x * nx + p0y * ny + 2 * b * c) = 0 := by linear_combination hN1
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  have heq2 : p0y * nx - p0x * ny = 0 := by
    field_simp at hN2
    have hfac : (2 * b * c) * (p0y * nx - p0x * ny) = 0 := by linear_combination hN2
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  have hnx : nx = -2 * b * c * p0x / p0sq := by
    field_simp [hp0sq_pos.ne']
    dsimp only [p0sq]; linear_combination p0x * heq1 + p0y * heq2
  have hny : ny = -2 * b * c * p0y / p0sq := by
    field_simp [hp0sq_pos.ne']
    dsimp only [p0sq]; linear_combination p0y * heq1 - p0x * heq2
  refine ⟨hbc_sum_ne, hp0sq_pos, hnx, hny, ?_, ?_⟩
  · rw [hOx, hnx]; ring
  · rw [hOy, hny]; ring

-- Fast squared-norm identities for feet
private lemma sq_sum_foot (a d y0 : ℝ) (hd : a ^ 2 + d ^ 2 ≠ 0) :
    (d * (a ^ 2 + d * y0) / (a ^ 2 + d ^ 2)) ^ 2 +
    (a * d * (d - y0) / (a ^ 2 + d ^ 2)) ^ 2 =
    d ^ 2 * (a ^ 2 + y0 ^ 2) / (a ^ 2 + d ^ 2) := by
  field_simp; ring

private lemma sq_sum_L (a b c g : ℝ) (hd : a ^ 2 + g ^ 2 ≠ 0) :
    (g * (a ^ 2 + b * c) / (2 * (a ^ 2 + g ^ 2))) ^ 2 +
    (a * (2 * g ^ 2 + a ^ 2 - b * c) / (2 * (a ^ 2 + g ^ 2))) ^ 2 =
    (4 * a ^ 2 * g ^ 2 + (a ^ 2 - b * c) ^ 2) / (4 * (a ^ 2 + g ^ 2)) := by
  field_simp; ring

-- Pure ℝ algebraic core 2a: derive circle equations for U1, U2, W, K, L
private lemma pb009_part2a
    {a b c g kx ky lx ly u1 v1 u2 v2 : ℝ}
    (ha : a ≠ 0) (hb : b < 0) (hc : 0 < c) (h_a2_bc : 0 < a ^ 2 + b * c)
    (hg : 2 * g = b + c) (hbc_sum_ne : b + c ≠ 0)
    (hL_x : lx = g * (a ^ 2 + b * c) / (2 * (a ^ 2 + g ^ 2)))
    (hL_y : ly = a * (2 * g ^ 2 + a ^ 2 - b * c) / (2 * (a ^ 2 + g ^ 2)))
    (hO1_K : u1 * kx + v1 * ky = kx ^ 2 + ky ^ 2)
    (hO1_I : u1 * (g * (a ^ 2 + g * b) / (a ^ 2 + g ^ 2)) +
      v1 * (a * g * (g - b) / (a ^ 2 + g ^ 2)) =
      (g * (a ^ 2 + g * b) / (a ^ 2 + g ^ 2)) ^ 2 +
      (a * g * (g - b) / (a ^ 2 + g ^ 2)) ^ 2)
    (hO1_F : u1 * (b * (a ^ 2 + b * c) / (a ^ 2 + b ^ 2)) +
      v1 * (a * b * (b - c) / (a ^ 2 + b ^ 2)) =
      (b * (a ^ 2 + b * c) / (a ^ 2 + b ^ 2)) ^ 2 + (a * b * (b - c) / (a ^ 2 + b ^ 2)) ^ 2)
    (hO2_K : u2 * kx + v2 * ky = kx ^ 2 + ky ^ 2)
    (hO2_J : u2 * (g * (a ^ 2 + g * c) / (a ^ 2 + g ^ 2)) +
      v2 * (a * g * (g - c) / (a ^ 2 + g ^ 2)) =
      (g * (a ^ 2 + g * c) / (a ^ 2 + g ^ 2)) ^ 2 +
      (a * g * (g - c) / (a ^ 2 + g ^ 2)) ^ 2)
    (hO2_E : u2 * (c * (a ^ 2 + b * c) / (a ^ 2 + c ^ 2)) +
      v2 * (a * c * (c - b) / (a ^ 2 + c ^ 2)) =
      (c * (a ^ 2 + b * c) / (a ^ 2 + c ^ 2)) ^ 2 + (a * c * (c - b) / (a ^ 2 + c ^ 2)) ^ 2) :
    let wx := (a ^ 2 - b * c + (b + c) ^ 2) / (b + c)
    let wy := -b * c / a
    kx * wx + ky * wy = kx ^ 2 + ky ^ 2 ∧
    lx * wx + ly * wy = lx ^ 2 + ly ^ 2 ∧
    u1 * lx + v1 * ly ≠ lx ^ 2 + ly ^ 2 := by
  have hbc_neg : b * c < 0 := mul_neg_of_neg_of_pos hb hc
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ha2_b2_pos : 0 < a ^ 2 + b ^ 2 := by positivity
  have ha2_c2_pos : 0 < a ^ 2 + c ^ 2 := by positivity
  have ha2_g2_pos : 0 < a ^ 2 + g ^ 2 := by positivity
  have hg_ne : g ≠ 0 := by intro h0; apply hbc_sum_ne; linarith
  rw [sq_sum_foot a g b ha2_g2_pos.ne'] at hO1_I
  rw [sq_sum_foot a b c ha2_b2_pos.ne'] at hO1_F
  rw [sq_sum_foot a g c ha2_g2_pos.ne'] at hO2_J
  have hE_sq : (c * (a ^ 2 + b * c) / (a ^ 2 + c ^ 2)) ^ 2 +
      (a * c * (c - b) / (a ^ 2 + c ^ 2)) ^ 2 = c ^ 2 * (a ^ 2 + b ^ 2) / (a ^ 2 + c ^ 2) := by
    field_simp; ring
  rw [hE_sq] at hO2_E
  have hU1_I : (2 * a ^ 2 + b * (b + c)) * u1 + a * (c - b) * v1 = (b + c) * (a ^ 2 + b ^ 2) := by
    field_simp [ha2_g2_pos.ne', hg_ne] at hO1_I
    linear_combination 2 * hO1_I - (b * u1 + a * v1 - (a ^ 2 + b ^ 2)) * hg
  have hU1_F : (a ^ 2 + b * c) * u1 - a * (c - b) * v1 = b * (a ^ 2 + c ^ 2) := by
    have hb_ne : b ≠ 0 := by linarith
    field_simp [ha2_b2_pos.ne', hb_ne] at hO1_F
    linear_combination hO1_F
  have hU2_J : (2 * a ^ 2 + c * (b + c)) * u2 - a * (c - b) * v2 = (b + c) * (a ^ 2 + c ^ 2) := by
    field_simp [ha2_g2_pos.ne', hg_ne] at hO2_J
    linear_combination 2 * hO2_J - (c * u2 + a * v2 - (a ^ 2 + c ^ 2)) * hg
  have hU2_E : (a ^ 2 + b * c) * u2 + a * (c - b) * v2 = c * (a ^ 2 + b ^ 2) := by
    have hc_ne : c ≠ 0 := by linarith
    field_simp [ha2_c2_pos.ne', hc_ne] at hO2_E
    linear_combination hO2_E
  set D1 : ℝ := 3 * a ^ 2 + b ^ 2 + 2 * b * c
  set D2 : ℝ := 3 * a ^ 2 + c ^ 2 + 2 * b * c
  have hD1_pos : 0 < D1 := by dsimp only [D1]; nlinarith only [ha2_pos, h_a2_bc, sq_nonneg b]
  have hD2_pos : 0 < D2 := by dsimp only [D2]; nlinarith only [ha2_pos, h_a2_bc, sq_nonneg c]
  have hD1_u1 : D1 * u1 = (b + c) * (a ^ 2 + b ^ 2) + b * (a ^ 2 + c ^ 2) := by
    dsimp only [D1]; linear_combination hU1_I + hU1_F
  have hD1_v1 : a * D1 * v1 = a ^ 4 - a ^ 2 * b * c - b ^ 3 * c - b ^ 2 * c ^ 2 := by
    have hfac : (c - b) * (a * D1 * v1 - (a ^ 4 - a ^ 2 * b * c - b ^ 3 * c - b ^ 2 * c ^ 2)) = 0 := by
      dsimp only [D1]; linear_combination (a ^ 2 + b * c) * hD1_u1 - D1 * hU1_F
    linarith [(mul_eq_zero.mp hfac).resolve_left (by linarith)]
  have hD2_u2 : D2 * u2 = (b + c) * (a ^ 2 + c ^ 2) + c * (a ^ 2 + b ^ 2) := by
    dsimp only [D2]; linear_combination hU2_J + hU2_E
  have hD2_v2 : a * D2 * v2 = a ^ 4 - a ^ 2 * b * c - b ^ 2 * c ^ 2 - b * c ^ 3 := by
    have hfac : (c - b) * (a * D2 * v2 - (a ^ 4 - a ^ 2 * b * c - b ^ 2 * c ^ 2 - b * c ^ 3)) = 0 := by
      dsimp only [D2]; linear_combination D2 * hU2_E - (a ^ 2 + b * c) * hD2_u2
    linarith [(mul_eq_zero.mp hfac).resolve_left (by linarith)]
  dsimp only
  set wx : ℝ := (a ^ 2 - b * c + (b + c) ^ 2) / (b + c)
  set wy : ℝ := -b * c / a
  have hD21 : D2 - D1 = (c - b) * (b + c) := by dsimp only [D1, D2]; ring
  have hD21_ne : D2 - D1 ≠ 0 := by rw [hD21]; exact mul_ne_zero (by linarith) hbc_sum_ne
  have hWx : (D2 - D1) * wx = D2 * u2 - D1 * u1 := by
    rw [hD21, hD2_u2, hD1_u1]; dsimp only [wx]; field_simp; ring
  have hWy : (D2 - D1) * wy = D2 * v2 - D1 * v1 := by
    have h1 : a * ((D2 - D1) * wy - (D2 * v2 - D1 * v1)) = 0 := by
      have hwy : a * ((D2 - D1) * wy) = (D2 - D1) * (-b * c) := by dsimp only [wy]; field_simp
      calc a * ((D2 - D1) * wy - (D2 * v2 - D1 * v1))
          = a * ((D2 - D1) * wy) - a * D2 * v2 + a * D1 * v1 := by ring
        _ = (D2 - D1) * (-b * c) - a * D2 * v2 + a * D1 * v1 := by rw [hwy]
        _ = 0 := by rw [hD21, hD2_v2, hD1_v1]; ring
    linarith [(mul_eq_zero.mp h1).resolve_left ha]
  have hK_W : kx * wx + ky * wy = kx ^ 2 + ky ^ 2 := by
    have hc' : (D2 - D1) * (kx * wx + ky * wy - (kx ^ 2 + ky ^ 2)) = 0 := by
      linear_combination kx * hWx + ky * hWy + D2 * hO2_K - D1 * hO1_K
    linarith [(mul_eq_zero.mp hc').resolve_left hD21_ne]
  have hL_W : lx * wx + ly * wy = lx ^ 2 + ly ^ 2 := by
    rw [hL_x, hL_y, sq_sum_L a b c g ha2_g2_pos.ne']
    have hgx : g * wx = (a ^ 2 - b * c + 4 * g ^ 2) / 2 := by
      dsimp only [wx]; rw [← hg]; field_simp [hg_ne]; ring
    have h1 : g * (a ^ 2 + b * c) / (2 * (a ^ 2 + g ^ 2)) * wx =
        (g * wx) * (a ^ 2 + b * c) / (2 * (a ^ 2 + g ^ 2)) := by ring
    rw [h1, hgx]
    dsimp only [wy]; field_simp [ha, ha2_g2_pos.ne']; ring
  have hL_not_DIF : u1 * lx + v1 * ly ≠ lx ^ 2 + ly ^ 2 := by
    intro hL1
    have hsq := sq_sum_L a b c g ha2_g2_pos.ne'
    rw [hL_x, hL_y, hsq] at hL1
    have hclear : 2 * g * (a ^ 2 + b * c) * u1 + 2 * a * (2 * g ^ 2 + a ^ 2 - b * c) * v1 =
        4 * a ^ 2 * g ^ 2 + (a ^ 2 - b * c) ^ 2 := by
      field_simp [ha2_g2_pos.ne'] at hL1; linear_combination hL1 / 2
    have hmul : D1 * (2 * g * (a ^ 2 + b * c) * u1 + 2 * a * (2 * g ^ 2 + a ^ 2 - b * c) * v1 -
        (4 * a ^ 2 * g ^ 2 + (a ^ 2 - b * c) ^ 2)) =
        -(a ^ 2 + b * c) * (a ^ 2 + b ^ 2) * (a ^ 2 + c ^ 2) := by
      have h1 : D1 * (2 * g * (a ^ 2 + b * c) * u1) =
          (b + c) * (a ^ 2 + b * c) * (D1 * u1) := by rw [← hg]; ring
      have h2 : D1 * (2 * a * (2 * g ^ 2 + a ^ 2 - b * c) * v1) =
          ((b + c) ^ 2 + 2 * (a ^ 2 - b * c)) * (a * D1 * v1) := by
        have h4g2 : 4 * g ^ 2 = (b + c) ^ 2 := by linear_combination (2 * g + b + c) * hg
        linear_combination (a * D1 * v1) * h4g2
      have h3 : 4 * a ^ 2 * g ^ 2 = a ^ 2 * (b + c) ^ 2 := by
        linear_combination a ^ 2 * (2 * g + b + c) * hg
      calc D1 * (2 * g * (a ^ 2 + b * c) * u1 + 2 * a * (2 * g ^ 2 + a ^ 2 - b * c) * v1 -
              (4 * a ^ 2 * g ^ 2 + (a ^ 2 - b * c) ^ 2))
          = D1 * (2 * g * (a ^ 2 + b * c) * u1) + D1 * (2 * a * (2 * g ^ 2 + a ^ 2 - b * c) * v1) -
              D1 * (4 * a ^ 2 * g ^ 2 + (a ^ 2 - b * c) ^ 2) := by ring
        _ = (b + c) * (a ^ 2 + b * c) * (D1 * u1) +
              ((b + c) ^ 2 + 2 * (a ^ 2 - b * c)) * (a * D1 * v1) -
              D1 * (a ^ 2 * (b + c) ^ 2 + (a ^ 2 - b * c) ^ 2) := by rw [h1, h2, h3]
        _ = -(a ^ 2 + b * c) * (a ^ 2 + b ^ 2) * (a ^ 2 + c ^ 2) := by
              rw [hD1_u1, hD1_v1]; dsimp only [D1]; ring
    have hlhs : D1 * (2 * g * (a ^ 2 + b * c) * u1 + 2 * a * (2 * g ^ 2 + a ^ 2 - b * c) * v1 -
        (4 * a ^ 2 * g ^ 2 + (a ^ 2 - b * c) ^ 2)) = 0 := by rw [sub_eq_zero.mpr hclear, mul_zero]
    have hrhs : 0 < (a ^ 2 + b * c) * (a ^ 2 + b ^ 2) * (a ^ 2 + c ^ 2) := by positivity
    linarith
  exact ⟨hK_W, hL_W, hL_not_DIF⟩

-- Pure ℝ algebraic core 2b: uniqueness of circle (DKL) and P = P0
private lemma pb009_part2b
    {a b c g kx ky lx ly px py u1 v1 u3 v3 : ℝ}
    (ha : a ≠ 0) (hb : b < 0) (hc : 0 < c) (h_a2_bc : 0 < a ^ 2 + b * c)
    (hg : 2 * g = b + c) (hbc_sum_ne : b + c ≠ 0)
    (hK_ne : kx ^ 2 + ky ^ 2 ≠ 0) (hP_ne : px ^ 2 + py ^ 2 ≠ 0)
    (hL_x : lx = g * (a ^ 2 + b * c) / (2 * (a ^ 2 + g ^ 2)))
    (hO1_K : u1 * kx + v1 * ky = kx ^ 2 + ky ^ 2)
    (hK_W : kx * ((a ^ 2 - b * c + (b + c) ^ 2) / (b + c)) + ky * (-b * c / a) = kx ^ 2 + ky ^ 2)
    (hL_W : lx * ((a ^ 2 - b * c + (b + c) ^ 2) / (b + c)) + ly * (-b * c / a) = lx ^ 2 + ly ^ 2)
    (hL_not_DIF : u1 * lx + v1 * ly ≠ lx ^ 2 + ly ^ 2)
    (hO3_P : u3 * px + v3 * py = px ^ 2 + py ^ 2)
    (hO3_K : u3 * kx + v3 * ky = kx ^ 2 + ky ^ 2)
    (hO3_L : u3 * lx + v3 * ly = lx ^ 2 + ly ^ 2)
    (hP_line : px * ((a ^ 2 - b * c) / a) - py * (b + c) = 0) :
    px = b + c ∧ py = (a ^ 2 - b * c) / a := by
  have hbc_neg : b * c < 0 := mul_neg_of_neg_of_pos hb hc
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ha2_sub_bc_pos : 0 < a ^ 2 - b * c := by linarith
  have ha2_g2_pos : 0 < a ^ 2 + g ^ 2 := by positivity
  set wx : ℝ := (a ^ 2 - b * c + (b + c) ^ 2) / (b + c)
  set wy : ℝ := -b * c / a
  have hL_ne : lx ^ 2 + ly ^ 2 ≠ 0 := by
    intro h0
    have hlx0 : lx = 0 := by nlinarith
    rw [hL_x] at hlx0
    have hnum0 : g * (a ^ 2 + b * c) = 0 :=
      (div_eq_zero_iff.mp hlx0).resolve_right (by positivity)
    rcases mul_eq_zero.mp hnum0 with h1 | h2
    · apply hbc_sum_ne; linarith
    · linarith
  have hdetKL_ne : kx * ly - ky * lx ≠ 0 := by
    intro hdet
    set t : ℝ := (kx * lx + ky * ly) / (lx ^ 2 + ly ^ 2)
    have hKx : kx = t * lx := by dsimp only [t]; field_simp; linear_combination ly * hdet
    have hKy : ky = t * ly := by dsimp only [t]; field_simp; linear_combination -lx * hdet
    have ht_ne : t ≠ 0 := by intro ht0; apply hK_ne; rw [hKx, hKy, ht0]; ring
    have ht_eq : t * (1 - t) * (lx ^ 2 + ly ^ 2) = 0 := by
      have := hK_W; rw [hKx, hKy] at this; linear_combination this - t * hL_W
    have ht1 : t = 1 := by
      rcases mul_eq_zero.mp ht_eq with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact absurd h1 ht_ne
        · linarith
      · exact absurd h3 hL_ne
    rw [ht1, one_mul] at hKx hKy
    apply hL_not_DIF; rw [← hKx, ← hKy]; exact hO1_K
  have hO3_W : u3 = wx ∧ v3 = wy := by
    have e1 : kx * (u3 - wx) + ky * (v3 - wy) = 0 := by linarith
    have e2 : lx * (u3 - wx) + ly * (v3 - wy) = 0 := by linarith
    constructor
    · have : (kx * ly - ky * lx) * (u3 - wx) = 0 := by linear_combination ly * e1 - ky * e2
      linarith [(mul_eq_zero.mp this).resolve_left hdetKL_ne]
    · have : (kx * ly - ky * lx) * (v3 - wy) = 0 := by linear_combination -lx * e1 + kx * e2
      linarith [(mul_eq_zero.mp this).resolve_left hdetKL_ne]
  have hP_W : px * wx + py * wy = px ^ 2 + py ^ 2 := by rw [← hO3_W.1, ← hO3_W.2]; linarith
  set p0x : ℝ := b + c
  set p0y : ℝ := (a ^ 2 - b * c) / a
  set p0sq : ℝ := p0x ^ 2 + p0y ^ 2
  have hp0sq_pos : 0 < p0sq := by
    have : 0 < p0y ^ 2 := sq_pos_of_ne_zero (div_ne_zero ha2_sub_bc_pos.ne' ha)
    nlinarith [sq_nonneg p0x]
  have hP0_W : p0x * wx + p0y * wy = p0sq := by
    dsimp only [p0x, p0y, p0sq, wx, wy]
    have hbc' : b + c ≠ 0 := hbc_sum_ne
    field_simp [hbc', ha]; ring
  set t : ℝ := (px * p0x + py * p0y) / p0sq
  have hPx : px = t * p0x := by
    dsimp only [t, p0sq]; field_simp [hp0sq_pos.ne']; linear_combination p0y * hP_line
  have hPy : py = t * p0y := by
    dsimp only [t, p0sq]; field_simp [hp0sq_pos.ne']; linear_combination -p0x * hP_line
  have ht_ne : t ≠ 0 := by intro ht0; apply hP_ne; rw [hPx, hPy, ht0]; ring
  have ht_eq : t * (1 - t) * p0sq = 0 := by
    have := hP_W; rw [hPx, hPy] at this; dsimp only [p0sq] at hP0_W ⊢
    linear_combination this - t * hP0_W
  have ht1 : t = 1 := by
    rcases mul_eq_zero.mp ht_eq with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd h1 ht_ne
      · linarith
    · linarith
  rw [ht1, one_mul] at hPx hPy
  exact ⟨hPx, hPy⟩

-- Pure ℝ algebraic core 3: Circle (Q, O, C, P) -> qx = -b
private lemma pb009_part3
    {a b c qx x4 y4 w : ℝ}
    (ha : a ≠ 0) (hb : b < 0) (hc : 0 < c) (hq_ne : qx ≠ c)
    (hQ4 : qx ^ 2 - 2 * x4 * qx + w = 0)
    (hC4 : c ^ 2 - 2 * x4 * c + w = 0)
    (hP4 : (b + c) ^ 2 + ((a ^ 2 - b * c) / a) ^ 2 -
      2 * x4 * (b + c) - 2 * y4 * ((a ^ 2 - b * c) / a) + w = 0)
    (hO4 : let p0sq := (b + c) ^ 2 + ((a ^ 2 - b * c) / a) ^ 2
      (-b * c * (b + c) / p0sq) ^ 2 + (-b * c * ((a ^ 2 - b * c) / a) / p0sq) ^ 2 -
      2 * x4 * (-b * c * (b + c) / p0sq) - 2 * y4 * (-b * c * ((a ^ 2 - b * c) / a) / p0sq) + w = 0) :
    qx = -b := by
  have hbc_neg : b * c < 0 := mul_neg_of_neg_of_pos hb hc
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ha2_sub_bc_pos : 0 < a ^ 2 - b * c := by linarith
  set p0x : ℝ := b + c
  set p0y : ℝ := (a ^ 2 - b * c) / a
  set p0sq : ℝ := p0x ^ 2 + p0y ^ 2
  have hp0sq_pos : 0 < p0sq := by
    have : 0 < p0y ^ 2 := sq_pos_of_ne_zero (div_ne_zero ha2_sub_bc_pos.ne' ha)
    nlinarith [sq_nonneg p0x]
  have hw_cq : w = c * qx := by
    have hsub : (c - qx) * (c + qx - 2 * x4) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h1 | h2
    · exact absurd (sub_eq_zero.mp h1).symm hq_ne
    · nlinarith
  set lam : ℝ := -b * c / p0sq
  have hO4' : (lam * p0x) ^ 2 + (lam * p0y) ^ 2 - 2 * x4 * (lam * p0x) - 2 * y4 * (lam * p0y) + w = 0 := by
    dsimp only [lam, p0x, p0y, p0sq] at hO4 ⊢
    convert hO4 using 1; ring
  have hpow : (1 - lam) * (lam * p0sq - w) = 0 := by
    dsimp only [p0sq]; linear_combination lam * hP4 - hO4'
  have hlam_ne1 : 1 - lam ≠ 0 := by
    intro h0
    have h1 : p0sq + b * c = 0 := by
      have : 1 - -b * c / p0sq = 0 := h0
      field_simp [hp0sq_pos.ne'] at this; linarith
    have hpos : 0 < a ^ 2 * (p0sq + b * c) := by
      have heq : a ^ 2 * (p0sq + b * c) = a ^ 2 * (b + c) ^ 2 + a ^ 4 - a ^ 2 * b * c + b ^ 2 * c ^ 2 := by
        dsimp only [p0sq, p0x, p0y]; field_simp; ring
      rw [heq]; nlinarith [sq_nonneg (b + c), sq_nonneg (b * c)]
    rw [h1, mul_zero] at hpos; linarith
  have hw_bc : w = -b * c := by
    rcases mul_eq_zero.mp hpow with h1 | h2
    · exact absurd h1 hlam_ne1
    · have hlp : lam * p0sq = -b * c := by dsimp only [lam]; field_simp [hp0sq_pos.ne']
      linarith
  have : c * (qx + b) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0 <;> linarith

private lemma pb009_triangle_setup
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (acute : AcuteAngled ⟨![A, B, C], tri⟩)
    (D : ℝ²) (hD : D = altitudeFoot ⟨![A, B, C], tri⟩ 0)
    (E : ℝ²) (hE : E = altitudeFoot ⟨![A, B, C], tri⟩ 1)
    (F : ℝ²) (hF : F = altitudeFoot ⟨![A, B, C], tri⟩ 2)
    (H : ℝ²) (hH : H = Triangle.orthocenter ⟨![A, B, C], tri⟩)
    (G : ℝ²) (hG : G = midpoint ℝ B C) :
    ∃ (u : ℝ²) (a b c : ℝ),
      inner ℝ u u = 1 ∧ a ≠ 0 ∧ b < 0 ∧ 0 < c ∧ 0 < a ^ 2 + b * c ∧
      inner ℝ (A - D) u = 0 ∧ inner ℝ (A - D) (rot90 u) = a ∧
      inner ℝ (B - D) u = b ∧ inner ℝ (B - D) (rot90 u) = 0 ∧
      inner ℝ (C - D) u = c ∧ inner ℝ (C - D) (rot90 u) = 0 ∧
      inner ℝ (H - D) u = 0 ∧ inner ℝ (H - D) (rot90 u) = -b * c / a ∧
      inner ℝ (E - D) u = c * (a ^ 2 + b * c) / (a ^ 2 + c ^ 2) ∧
      inner ℝ (E - D) (rot90 u) = a * c * (c - b) / (a ^ 2 + c ^ 2) ∧
      inner ℝ (F - D) u = b * (a ^ 2 + b * c) / (a ^ 2 + b ^ 2) ∧
      inner ℝ (F - D) (rot90 u) = a * b * (b - c) / (a ^ 2 + b ^ 2) ∧
      inner ℝ (G - D) u = (b + c) / 2 ∧ inner ℝ (G - D) (rot90 u) = 0 := by
  let T : Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩
  have hAB : A ≠ B := tri.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAC : A ≠ C := tri.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hBC : B ≠ C := tri.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hCB_norm : 0 < ‖C - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC.symm)
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ², u = ‖C - B‖⁻¹ • (C - B) := ⟨_, rfl⟩
  have hu : inner ℝ u u = 1 := by
    rw [hu_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hne : ‖C - B‖ ≠ 0 := hCB_norm.ne'
    field_simp
  have himg0 : T.points '' ({0}ᶜ : Set (Fin 3)) = {B, C} := by
    ext x; simp only [T, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  have himg1 : T.points '' ({1}ᶜ : Set (Fin 3)) = {A, C} := by
    ext x; simp only [T, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  have himg2 : T.points '' ({2}ᶜ : Set (Fin 3)) = {A, B} := by
    ext x; simp only [T, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  have hface0 : affineSpan ℝ (Set.range (T.faceOpposite 0).points) = affineSpan ℝ ({B, C} : Set ℝ²) := by
    rw [Simplex.range_faceOpposite_points, himg0]
  have hface1 : affineSpan ℝ (Set.range (T.faceOpposite 1).points) = affineSpan ℝ ({A, C} : Set ℝ²) := by
    rw [Simplex.range_faceOpposite_points, himg1]
  have hface2 : affineSpan ℝ (Set.range (T.faceOpposite 2).points) = affineSpan ℝ ({A, B} : Set ℝ²) := by
    rw [Simplex.range_faceOpposite_points, himg2]
  have hD_BC : D ∈ affineSpan ℝ ({B, C} : Set ℝ²) := by
    rw [← hface0, hD]; exact Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 0
  have hD_orth : inner ℝ (B - C) (D - A) = 0 := by
    have hm : D ∈ T.altitude 0 := by rw [hD]; exact Simplex.altitudeFoot_mem_altitude T 0
    rw [Simplex.altitude_def, himg0] at hm
    have hm1 : D ∈ AffineSubspace.mk' (T.points 0) (affineSpan ℝ ({B, C} : Set ℝ²)).directionᗮ := hm.1
    rw [AffineSubspace.mem_mk'] at hm1
    exact mem_direction_pair_orth_iff.mp (by simpa [T, vsub_eq_sub] using hm1)
  have hE_AC : E ∈ affineSpan ℝ ({A, C} : Set ℝ²) := by
    rw [← hface1, hE]; exact Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 1
  have hE_orth : inner ℝ (A - C) (E - B) = 0 := by
    have hm : E ∈ T.altitude 1 := by rw [hE]; exact Simplex.altitudeFoot_mem_altitude T 1
    rw [Simplex.altitude_def, himg1] at hm
    have hm1 : E ∈ AffineSubspace.mk' (T.points 1) (affineSpan ℝ ({A, C} : Set ℝ²)).directionᗮ := hm.1
    rw [AffineSubspace.mem_mk'] at hm1
    exact mem_direction_pair_orth_iff.mp (by simpa [T, vsub_eq_sub] using hm1)
  have hF_AB : F ∈ affineSpan ℝ ({A, B} : Set ℝ²) := by
    rw [← hface2, hF]; exact Simplex.altitudeFoot_mem_affineSpan_faceOpposite T 2
  have hF_orth : inner ℝ (A - B) (F - C) = 0 := by
    have hm : F ∈ T.altitude 2 := by rw [hF]; exact Simplex.altitudeFoot_mem_altitude T 2
    rw [Simplex.altitude_def, himg2] at hm
    have hm1 : F ∈ AffineSubspace.mk' (T.points 2) (affineSpan ℝ ({A, B} : Set ℝ²)).directionᗮ := hm.1
    rw [AffineSubspace.mem_mk'] at hm1
    exact mem_direction_pair_orth_iff.mp (by simpa [T, vsub_eq_sub] using hm1)
  have hDx : inner ℝ (D - D) u = 0 := by simp
  have hDy : inner ℝ (D - D) (rot90 u) = 0 := by simp
  have hBy : inner ℝ (B - D) (rot90 u) = 0 := by
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp hD_BC
    have hBD : B - D = (1 - t) • (B - C) := by
      calc B - D = (B - C) - (D - C) := by abel
        _ = (B - C) - t • (B - C) := by rw [ht]
        _ = (1 - t) • (B - C) := by module
    have hBCu : B - C = (-‖C - B‖) • u := by
      rw [hu_def, smul_smul, neg_mul, mul_inv_cancel₀ hCB_norm.ne', neg_one_smul, neg_sub]
    rw [hBD, hBCu, smul_smul, inner_smul_left, RCLike.conj_to_real, inner_u_rot90, mul_zero]
  have hCy : inner ℝ (C - D) (rot90 u) = 0 := by
    have hCD : C - D = (C - B) + (B - D) := by abel
    have hCB : C - B = ‖C - B‖ • u := by
      rw [hu_def, smul_smul, mul_inv_cancel₀ hCB_norm.ne', one_smul]
    rw [hCD, inner_add_left, hCB, inner_smul_left, RCLike.conj_to_real, inner_u_rot90, hBy]; ring
  obtain ⟨b, hb_eq⟩ : ∃ b, inner ℝ (B - D) u = b := ⟨_, rfl⟩
  obtain ⟨c, hc_eq⟩ : ∃ c, inner ℝ (C - D) u = c := ⟨_, rfl⟩
  obtain ⟨a, ha_eq⟩ : ∃ a, inner ℝ (A - D) (rot90 u) = a := ⟨_, rfl⟩
  have hcb_pos : 0 < c - b := by
    have h1 : c - b = inner ℝ (C - B) u := by rw [inner_sub_eq D u, hb_eq, hc_eq]
    have hCB : C - B = ‖C - B‖ • u := by
      rw [hu_def, smul_smul, mul_inv_cancel₀ hCB_norm.ne', one_smul]
    rw [h1, hCB, inner_smul_left, RCLike.conj_to_real, hu, mul_one]
    exact hCB_norm
  have hAx : inner ℝ (A - D) u = 0 := by
    rw [inner_coords hu D, hb_eq, hc_eq, hDx, hDy, hBy, hCy] at hD_orth
    have hmul : (b - c) * inner ℝ (A - D) u = 0 := by linarith only [hD_orth]
    exact (mul_eq_zero.mp hmul).resolve_left (by linarith only [hcb_pos])
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hAD_eq : A = D := by
      have hsq : dist A D ^ 2 = 0 := by
        rw [dist_sq_coords hu D, hAx, ha_eq, hDx, hDy, ha0]; ring
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hA_mem : A ∈ affineSpan ℝ ({B, C} : Set ℝ²) := hAD_eq ▸ hD_BC
    have hnot := tri.notMem_affineSpan_diff (0 : Fin 3) Set.univ
    have hset : ![A, B, C] '' (Set.univ \ {(0 : Fin 3)}) = {B, C} := by
      have : Set.univ \ ({0} : Set (Fin 3)) = {0}ᶜ := by ext i; simp
      rw [this]; exact himg0
    rw [hset] at hnot
    exact hnot hA_mem
  have hacute_angles := Triangle.acuteAngled_iff_angle_lt.mp acute
  have h_a2_bc : 0 < a ^ 2 + b * c := by
    have hp := inner_pos_of_angle_lt_pi_div_two hAC.symm hAB.symm hacute_angles.2.2
    rw [inner_coords hu D, hAx, ha_eq, hb_eq, hc_eq, hBy, hCy] at hp; linarith only [hp]
  have hb_neg : b < 0 := by
    have hp := inner_pos_of_angle_lt_pi_div_two hAB hBC.symm hacute_angles.1
    rw [inner_coords hu D, hAx, ha_eq, hb_eq, hc_eq, hBy, hCy] at hp; nlinarith only [hp, hcb_pos]
  have hc_pos : 0 < c := by
    have hp := inner_pos_of_angle_lt_pi_div_two hBC hAC hacute_angles.2.1
    rw [inner_coords hu D, hAx, ha_eq, hb_eq, hc_eq, hBy, hCy] at hp; nlinarith only [hp, hcb_pos]
  have ha2_b2_pos : 0 < a ^ 2 + b ^ 2 := by positivity
  have ha2_c2_pos : 0 < a ^ 2 + c ^ 2 := by positivity
  have hH_alt0 : inner ℝ (B - C) (H - A) = 0 := by
    have hm : H ∈ T.altitude 0 := by rw [hH]; exact Triangle.orthocenter_mem_altitude T
    rw [Simplex.altitude_def, himg0] at hm
    have hm1 : H ∈ AffineSubspace.mk' (T.points 0) (affineSpan ℝ ({B, C} : Set ℝ²)).directionᗮ := hm.1
    rw [AffineSubspace.mem_mk'] at hm1
    exact mem_direction_pair_orth_iff.mp (by simpa [T, vsub_eq_sub] using hm1)
  have hH_alt1 : inner ℝ (A - C) (H - B) = 0 := by
    have hm : H ∈ T.altitude 1 := by rw [hH]; exact Triangle.orthocenter_mem_altitude T
    rw [Simplex.altitude_def, himg1] at hm
    have hm1 : H ∈ AffineSubspace.mk' (T.points 1) (affineSpan ℝ ({A, C} : Set ℝ²)).directionᗮ := hm.1
    rw [AffineSubspace.mem_mk'] at hm1
    exact mem_direction_pair_orth_iff.mp (by simpa [T, vsub_eq_sub] using hm1)
  have hHx : inner ℝ (H - D) u = 0 := by
    rw [inner_coords hu D, hb_eq, hc_eq, hAx, hBy, hCy] at hH_alt0
    have hmul : (b - c) * inner ℝ (H - D) u = 0 := by linarith only [hH_alt0]
    exact (mul_eq_zero.mp hmul).resolve_left (by linarith only [hcb_pos])
  have hHy : inner ℝ (H - D) (rot90 u) = -b * c / a := by
    rw [inner_coords hu D, hAx, ha_eq, hb_eq, hc_eq, hBy, hCy, hHx] at hH_alt1
    field_simp [ha_ne]; linarith only [hH_alt1]
  have hE_coords : inner ℝ (E - D) u = c * (a ^ 2 + b * c) / (a ^ 2 + c ^ 2) ∧
      inner ℝ (E - D) (rot90 u) = a * c * (c - b) / (a ^ 2 + c ^ 2) := by
    have h1 := mem_line_det_zero (u := u) D A C E hE_AC
    rw [hAx, ha_eq, hc_eq, hCy] at h1
    rw [inner_coords hu D, hAx, ha_eq, hb_eq, hc_eq, hBy, hCy] at hE_orth
    have hres := foot_lin_solve (x := inner ℝ (E - D) u) (y := inner ℝ (E - D) (rot90 u))
      ha2_c2_pos.ne' (y0 := b) (by linear_combination h1) (by linear_combination -hE_orth)
    exact ⟨by convert hres.1 using 1; ring, hres.2⟩
  have hF_coords : inner ℝ (F - D) u = b * (a ^ 2 + b * c) / (a ^ 2 + b ^ 2) ∧
      inner ℝ (F - D) (rot90 u) = a * b * (b - c) / (a ^ 2 + b ^ 2) := by
    have h1 := mem_line_det_zero (u := u) D A B F hF_AB
    rw [hAx, ha_eq, hb_eq, hBy] at h1
    rw [inner_coords hu D, hAx, ha_eq, hb_eq, hc_eq, hBy, hCy] at hF_orth
    exact foot_lin_solve (x := inner ℝ (F - D) u) (y := inner ℝ (F - D) (rot90 u))
      ha2_b2_pos.ne' (y0 := c) (by linear_combination h1) (by linear_combination -hF_orth)
  have hGx : inner ℝ (G - D) u = (b + c) / 2 := by
    rw [hG, midpoint_eq_smul_add, invOf_eq_inv]
    have hs : (2 : ℝ)⁻¹ • (B + C) - D = (2 : ℝ)⁻¹ • ((B - D) + (C - D)) := by module
    rw [hs, inner_smul_left, inner_add_left, RCLike.conj_to_real, hb_eq, hc_eq]; ring
  have hGy : inner ℝ (G - D) (rot90 u) = 0 := by
    rw [hG, midpoint_eq_smul_add, invOf_eq_inv]
    have hs : (2 : ℝ)⁻¹ • (B + C) - D = (2 : ℝ)⁻¹ • ((B - D) + (C - D)) := by module
    rw [hs, inner_smul_left, inner_add_left, RCLike.conj_to_real, hBy, hCy]; ring
  exact ⟨u, a, b, c, hu, ha_ne, hb_neg, hc_pos, h_a2_bc, hAx, ha_eq, hb_eq, hBy, hc_eq, hCy,
    hHx, hHy, hE_coords.1, hE_coords.2, hF_coords.1, hF_coords.2, hGx, hGy⟩

theorem PBAdvanced009
    -- Acute-angled triangle $A, B, C$
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (acute : AcuteAngled ⟨![A, B, C], tri⟩)
    (D : ℝ²) (hD : D = altitudeFoot ⟨![A, B, C], tri⟩ 0) -- D is the foot from A
    (E : ℝ²) (hE : E = altitudeFoot ⟨![A, B, C], tri⟩ 1) -- E is the foot from B
    (F : ℝ²) (hF : F = altitudeFoot ⟨![A, B, C], tri⟩ 2) -- F is the foot from C
    (H : ℝ²) (hH : H = Triangle.orthocenter ⟨![A, B, C], tri⟩) -- H is the orthocenter
    (G : ℝ²) (hG : G = midpoint ℝ B C) -- $G$ is the midpoint of $B C$
    -- $I, J$ are the feet of the perpendiculars from $B, C$ to $AG$
    (I : ℝ²) (hI : I = orthogonalProjection (affineSpan ℝ {A, G}) B)
    (J : ℝ²) (hJ : J = orthogonalProjection (affineSpan ℝ {A, G}) C)
    -- K ≠ D is the second intersection of the circumcircles of triangles $D I F$ and $D J E$
    (K : ℝ²) (hK : K ≠ D ∧ Cospherical {K, D, I, F} ∧ Cospherical {K, D, J, E})
    (M : ℝ²) (hM : M = midpoint ℝ A H) -- M is the midpoint of segment $A H$
    -- Let $L$ be the foot of the perpendicular from $M$ to $A G$.
    (L : ℝ²) (hL : L = orthogonalProjection (affineSpan ℝ {A, G}) M)
    -- Let R ≠ G be the second intersection of the circumcircle of triangle $A H G$ with $B C$.
    (R : ℝ²) (hR : (R ≠ G ∧ Cospherical {R, A, H, G} ∧ Collinear ℝ {R, B, C}))
    -- Let $S$ be the intersection of line $A H$ and $E F$.
    (S : ℝ²) (hS : Collinear ℝ {S, A, H} ∧ Collinear ℝ {S, E, F})
    -- Let $N$ be the foot of the perpendicular from point $D$ to $R S$.
    (N : ℝ²) (hN : N = orthogonalProjection (affineSpan ℝ {R, S}) D)
    -- Let $O$ be the midpoint of segment $D N$.
    (O : ℝ²) (hO : O = midpoint ℝ D N)
    -- Let line $D N$ intersect the circumcircle of triangle $D K L$ again at point $P (\neq D)$.
    (P : ℝ²) (hP : P ≠ D ∧ Collinear ℝ {P, D, N} ∧ Cospherical {P, D, K, L})
    -- Let $Q (\neq C)$ be the second intersection of the circumcircle of triangle $O C P$ and line $B C$.
    (Q : ℝ²) (hQ : Q ≠ C ∧ Cospherical {Q, O, C, P} ∧ Collinear ℝ {Q, B, C}) :
    -- Prove that $A B=A Q$.
    dist A B = dist A Q := by
  obtain ⟨u, a, b, c, hu, ha_ne, hb_neg, hc_pos, h_a2_bc, hAx, ha_eq, hb_eq, hBy, hc_eq, hCy,
    hHx, hHy, hEx, hEy, hFx, hFy, hGx, hGy⟩ :=
    pb009_triangle_setup A B C tri acute D hD E hE F hF H hH G hG
  have hDx : inner ℝ (D - D) u = 0 := by simp
  have hDy : inner ℝ (D - D) (rot90 u) = 0 := by simp
  have hcb_pos : 0 < c - b := by linarith only [hb_neg, hc_pos]
  have hE_coords : inner ℝ (E - D) u = c * (a ^ 2 + b * c) / (a ^ 2 + c ^ 2) ∧
      inner ℝ (E - D) (rot90 u) = a * c * (c - b) / (a ^ 2 + c ^ 2) := ⟨hEx, hEy⟩
  have hF_coords : inner ℝ (F - D) u = b * (a ^ 2 + b * c) / (a ^ 2 + b ^ 2) ∧
      inner ℝ (F - D) (rot90 u) = a * b * (b - c) / (a ^ 2 + b ^ 2) := ⟨hFx, hFy⟩
  -- Part 1: R, S, N, O and b + c ≠ 0
  have hRy : inner ℝ (R - D) (rot90 u) = 0 := by
    have hd := collinear_det_zero (u := u) D R B C hR.2.2
    rw [hb_eq, hc_eq, hBy, hCy] at hd
    have hmul : inner ℝ (R - D) (rot90 u) * (b - c) = 0 := by linarith only [hd]
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith only [hcb_pos])
  have hRG_ne : inner ℝ (R - D) u ≠ (b + c) / 2 := by
    intro heq
    have hnz := ne_zero_coords_of_ne hu (D := D) hR.1
    rw [hGx, hGy, hRy, heq] at hnz; norm_num at hnz
  have hR_circ : ∃ x₀ y₀ w : ℝ,
      inner ℝ (R - D) u ^ 2 - 2 * x₀ * inner ℝ (R - D) u + w = 0 ∧
      a ^ 2 - 2 * y₀ * a + w = 0 ∧
      (-b * c / a) ^ 2 - 2 * y₀ * (-b * c / a) + w = 0 ∧
      ((b + c) / 2) ^ 2 - 2 * x₀ * ((b + c) / 2) + w = 0 := by
    obtain ⟨x₀, y₀, w, hO0⟩ := cospherical_eq_gen hu D hR.2.1
    refine ⟨x₀, y₀, w, ?_, ?_, ?_, ?_⟩
    · have := hO0 R (by simp); rw [hRy] at this; linarith only [this]
    · have := hO0 A (by simp); rw [hAx, ha_eq] at this; linarith only [this]
    · have := hO0 H (by simp); rw [hHx, hHy] at this; linarith only [this]
    · have := hO0 G (by simp); rw [hGx, hGy] at this; linarith only [this]
  have hSx : inner ℝ (S - D) u = 0 := by
    have hd := collinear_det_zero (u := u) D S A H hS.1
    rw [hAx, ha_eq, hHx, hHy] at hd
    have hAH_ne : a - -b * c / a ≠ 0 := by
      intro h0; field_simp [ha_ne] at h0; linarith only [h0, h_a2_bc]
    have : inner ℝ (S - D) u * (a - -b * c / a) = 0 := by linarith only [hd]
    exact (mul_eq_zero.mp this).resolve_right hAH_ne
  have hS_EF := collinear_det_zero (u := u) D S E F hS.2
  rw [hE_coords.1, hE_coords.2, hF_coords.1, hF_coords.2] at hS_EF
  obtain ⟨hN1, hN2⟩ := orthProj_eqs hu D R S D N hN
  rw [hRy] at hN1
  rw [hDx, hDy, hRy] at hN2
  have hOx : inner ℝ (O - D) u = inner ℝ (N - D) u / 2 := by
    rw [hO, midpoint_eq_smul_add, invOf_eq_inv]
    have hs : (2 : ℝ)⁻¹ • (D + N) - D = (2 : ℝ)⁻¹ • (N - D) := by module
    rw [hs, inner_smul_left, RCLike.conj_to_real]; ring
  have hOy : inner ℝ (O - D) (rot90 u) = inner ℝ (N - D) (rot90 u) / 2 := by
    rw [hO, midpoint_eq_smul_add, invOf_eq_inv]
    have hs : (2 : ℝ)⁻¹ • (D + N) - D = (2 : ℝ)⁻¹ • (N - D) := by module
    rw [hs, inner_smul_left, RCLike.conj_to_real]; ring
  obtain ⟨hbc_sum_ne, hp0sq_pos, hNx, hNy, hOx', hOy'⟩ :=
    pb009_part1 ha_ne hb_neg hc_pos h_a2_bc hRG_ne hR_circ hSx hS_EF hN1 hN2 hOx hOy
  -- Coordinates of I, J, M, L
  obtain ⟨g, hg_eq⟩ : ∃ g, (b + c) / 2 = g := ⟨_, rfl⟩
  have hg2 : 2 * g = b + c := by linarith only [hg_eq]
  have hGx' : inner ℝ (G - D) u = g := hGx.trans hg_eq
  have hden_g : 0 < a ^ 2 + g ^ 2 := by positivity
  have hI_coords : inner ℝ (I - D) u = g * (a ^ 2 + g * b) / (a ^ 2 + g ^ 2) ∧
      inner ℝ (I - D) (rot90 u) = a * g * (g - b) / (a ^ 2 + g ^ 2) := by
    obtain ⟨h1, h2⟩ := orthProj_eqs hu D A G B I hI
    rw [hAx, ha_eq, hGx', hGy] at h1
    rw [hAx, ha_eq, hGx', hGy, hb_eq, hBy] at h2
    exact foot_lin_solve hden_g.ne' (by linarith only [h1]) (by linarith only [h2])
  have hJ_coords : inner ℝ (J - D) u = g * (a ^ 2 + g * c) / (a ^ 2 + g ^ 2) ∧
      inner ℝ (J - D) (rot90 u) = a * g * (g - c) / (a ^ 2 + g ^ 2) := by
    obtain ⟨h1, h2⟩ := orthProj_eqs hu D A G C J hJ
    rw [hAx, ha_eq, hGx', hGy] at h1
    rw [hAx, ha_eq, hGx', hGy, hc_eq, hCy] at h2
    exact foot_lin_solve hden_g.ne' (by linarith only [h1]) (by linarith only [h2])
  have hMx : inner ℝ (M - D) u = 0 := by
    rw [hM, midpoint_eq_smul_add, invOf_eq_inv]
    have hs : (2 : ℝ)⁻¹ • (A + H) - D = (2 : ℝ)⁻¹ • ((A - D) + (H - D)) := by module
    rw [hs, inner_smul_left, inner_add_left, RCLike.conj_to_real, hAx, hHx]; ring
  have hMy : inner ℝ (M - D) (rot90 u) = (a ^ 2 - b * c) / (2 * a) := by
    rw [hM, midpoint_eq_smul_add, invOf_eq_inv]
    have hs : (2 : ℝ)⁻¹ • (A + H) - D = (2 : ℝ)⁻¹ • ((A - D) + (H - D)) := by module
    rw [hs, inner_smul_left, inner_add_left, RCLike.conj_to_real, ha_eq, hHy]; field_simp [ha_ne]; ring
  have hL_coords : inner ℝ (L - D) u = g * (a ^ 2 + b * c) / (2 * (a ^ 2 + g ^ 2)) ∧
      inner ℝ (L - D) (rot90 u) = a * (2 * g ^ 2 + a ^ 2 - b * c) / (2 * (a ^ 2 + g ^ 2)) := by
    obtain ⟨h1, h2⟩ := orthProj_eqs hu D A G M L hL
    rw [hAx, ha_eq, hGx', hGy] at h1
    rw [hAx, ha_eq, hGx', hGy, hMx, hMy] at h2
    exact foot_L_solve ha_ne hden_g.ne' (by linarith only [h1]) (by linarith only [h2])
  -- Part 2: P = (b + c, (a^2 - bc) / a)
  obtain ⟨u1, v1, hO1⟩ := cospherical_eq_zero hu D (by simp) hK.2.1
  obtain ⟨u2, v2, hO2⟩ := cospherical_eq_zero hu D (by simp) hK.2.2
  obtain ⟨u3, v3, hO3⟩ := cospherical_eq_zero hu D (by simp) hP.2.2
  have hK_ne : inner ℝ (K - D) u ^ 2 + inner ℝ (K - D) (rot90 u) ^ 2 ≠ 0 := by
    have h := ne_zero_coords_of_ne hu (D := D) hK.1; rw [hDx, hDy] at h; simpa using h
  have hP_ne : inner ℝ (P - D) u ^ 2 + inner ℝ (P - D) (rot90 u) ^ 2 ≠ 0 := by
    have h := ne_zero_coords_of_ne hu (D := D) hP.1; rw [hDx, hDy] at h; simpa using h
  have hP_line : inner ℝ (P - D) u * ((a ^ 2 - b * c) / a) - inner ℝ (P - D) (rot90 u) * (b + c) = 0 := by
    have hPDN : Collinear ℝ ({P, N, D} : Set ℝ²) := by
      convert hP.2.1 using 1; ext z; simp; tauto
    have hd := collinear_det_zero (u := u) D P N D hPDN
    rw [hDx, hDy, hNx, hNy] at hd
    have hfac : (-2 * b * c / ((b + c) ^ 2 + ((a ^ 2 - b * c) / a) ^ 2)) *
        (inner ℝ (P - D) u * ((a ^ 2 - b * c) / a) - inner ℝ (P - D) (rot90 u) * (b + c)) = 0 := by
      linear_combination hd
    rcases mul_eq_zero.mp hfac with h0 | h0
    · have : -2 * b * c = 0 := (div_eq_zero_iff.mp h0).resolve_right hp0sq_pos.ne'
      linarith only [this, mul_neg_of_neg_of_pos hb_neg hc_pos]
    · exact h0
  have hO1_I := hO1 I (by simp); rw [hI_coords.1, hI_coords.2] at hO1_I
  have hO1_F := hO1 F (by simp); rw [hF_coords.1, hF_coords.2] at hO1_F
  have hO2_J := hO2 J (by simp); rw [hJ_coords.1, hJ_coords.2] at hO2_J
  have hO2_E := hO2 E (by simp); rw [hE_coords.1, hE_coords.2] at hO2_E
  obtain ⟨hK_W, hL_W, hL_not_DIF⟩ := pb009_part2a ha_ne hb_neg hc_pos h_a2_bc hg2 hbc_sum_ne
    hL_coords.1 hL_coords.2 (hO1 K (by simp)) hO1_I hO1_F
    (hO2 K (by simp)) hO2_J hO2_E
  obtain ⟨hPx, hPy⟩ := pb009_part2b ha_ne hb_neg hc_pos h_a2_bc hg2 hbc_sum_ne hK_ne hP_ne
    hL_coords.1 (hO1 K (by simp)) hK_W hL_W hL_not_DIF
    (hO3 P (by simp)) (hO3 K (by simp)) (hO3 L (by simp)) hP_line
  -- Part 3: Q = (-b, 0)
  have hQy : inner ℝ (Q - D) (rot90 u) = 0 := by
    have hd := collinear_det_zero (u := u) D Q B C hQ.2.2
    rw [hb_eq, hc_eq, hBy, hCy] at hd
    have hmul : inner ℝ (Q - D) (rot90 u) * (b - c) = 0 := by linarith only [hd]
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith only [hcb_pos])
  have hQ_ne : inner ℝ (Q - D) u ≠ c := by
    intro heq
    have hnz := ne_zero_coords_of_ne hu (D := D) hQ.1
    rw [hc_eq, hCy, hQy, heq] at hnz; norm_num at hnz
  obtain ⟨x4, y4, w4, hO4⟩ := cospherical_eq_gen hu D hQ.2.1
  have hQ4 := hO4 Q (by simp); rw [hQy] at hQ4
  have hC4 := hO4 C (by simp); rw [hc_eq, hCy] at hC4
  have hP4 := hO4 P (by simp); rw [hPx, hPy] at hP4
  have hO4_O := hO4 O (by simp); rw [hOx', hOy'] at hO4_O
  have hQx : inner ℝ (Q - D) u = -b :=
    pb009_part3 ha_ne hb_neg hc_pos hQ_ne (by linear_combination hQ4) (by linear_combination hC4)
      hP4 hO4_O
  -- Conclude dist A B = dist A Q
  apply eq_of_sq_eq_sq_of_nonneg dist_nonneg dist_nonneg
  rw [dist_sq_coords hu D A B, dist_sq_coords hu D A Q, hAx, ha_eq, hb_eq, hBy, hQx, hQy]
  ring
