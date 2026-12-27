import Mathlib

/-
Let $O$ and $G$ be the circumcenter and centroid of a non-isosceles triangle $ABC$, respectively. Let $H$ be the foot of the perpendicular from $A$ to $BC$, and let $M$ be the midpoint of $BC$. For a point $X$ on the line $OG$, not lying on any of the side lines $AB$, $BC$, $CA$, let the line $BX$ intersect $AC$ at $P$, and let the line $CX$ intersect $AB$ at $Q$. Let $H_1$ be the foot of the perpendicular from $P$ to the line $AB$, and let $K$ be the reflection of $A$ about $H_1$, with $K \neq Q$. Let $T$ be the second intersection of the circumcircle of triangle $KPQ$ and the circumcircle of triangle $PHM$, assuming the two circumcircles are distinct. Prove that as $X$ moves along the line $OG$, $T$ moves along a fixed circle.
-/
open Affine.Simplex EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Helpers

private def rot90 (v : ℝ²) : ℝ² :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![-v 1, v 0]

private lemma inner_r2 (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inner_u_rot90 (u : ℝ²) : inner ℝ u (rot90 u) = 0 := by
  rw [inner_r2]
  change u 0 * (-u 1) + u 1 * u 0 = 0
  ring

private lemma inner_rot90_self (u : ℝ²) (hu : inner ℝ u u = 1) :
    inner ℝ (rot90 u) (rot90 u) = 1 := by
  rw [inner_r2] at hu ⊢
  change (-u 1) * (-u 1) + u 0 * u 0 = 1
  linarith

private lemma inner_lincomb_u {u : ℝ²} (hu : inner ℝ u u = 1) (x y : ℝ) :
    inner ℝ (x • u + y • rot90 u) u = x := by
  have huv := inner_u_rot90 u
  have hvu : inner ℝ (rot90 u) u = 0 := by rw [real_inner_comm]; exact huv
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real, hu, hvu]
  ring

private lemma inner_lincomb_v {u : ℝ²} (hu : inner ℝ u u = 1) (x y : ℝ) :
    inner ℝ (x • u + y • rot90 u) (rot90 u) = y := by
  have hvv := inner_rot90_self u hu
  have huv := inner_u_rot90 u
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real, hvv, huv]
  ring

private lemma inner_onb (u w₁ w₂ : ℝ²) (hu : inner ℝ u u = 1) :
    inner ℝ w₁ w₂ = (inner ℝ w₁ u) * (inner ℝ w₂ u) +
      (inner ℝ w₁ (rot90 u)) * (inner ℝ w₂ (rot90 u)) := by
  rw [inner_r2] at hu ⊢
  simp only [inner_r2]
  change w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1 =
    (w₁ 0 * u 0 + w₁ 1 * u 1) * (w₂ 0 * u 0 + w₂ 1 * u 1) +
    (w₁ 0 * (-u 1) + w₁ 1 * u 0) * (w₂ 0 * (-u 1) + w₂ 1 * u 0)
  linear_combination -(w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) * hu

private lemma dist_sq_onb (u P Q : ℝ²) (hu : inner ℝ u u = 1) :
    dist P Q ^ 2 = (inner ℝ (P - Q) u) ^ 2 + (inner ℝ (P - Q) (rot90 u)) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_onb u (P - Q) (P - Q) hu]
  ring

private lemma decomp_onb (u w : ℝ²) (hu : inner ℝ u u = 1) :
    w = (inner ℝ w u) • u + (inner ℝ w (rot90 u)) • rot90 u := by
  rw [inner_r2] at hu
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2]
    change w 0 = (w 0 * u 0 + w 1 * u 1) * u 0 + (w 0 * (-u 1) + w 1 * u 0) * (-u 1)
    linear_combination -(w 0) * hu
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2]
    change w 1 = (w 0 * u 0 + w 1 * u 1) * u 1 + (w 0 * (-u 1) + w 1 * u 0) * u 0
    linear_combination -(w 1) * hu

private lemma eq_of_sq_eq_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  have hfac : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith only [h1]
  · linarith only [h2, hx, hy]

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

private lemma collinear_det_zero {u B P Q R : ℝ²} (hcol : Collinear ℝ ({P, Q, R} : Set ℝ²)) :
    (inner ℝ (P - B) u - inner ℝ (Q - B) u) *
      (inner ℝ (R - B) (rot90 u) - inner ℝ (Q - B) (rot90 u)) -
    (inner ℝ (P - B) (rot90 u) - inner ℝ (Q - B) (rot90 u)) *
      (inner ℝ (R - B) u - inner ℝ (Q - B) u) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨tP, hP⟩ := hv P (by simp)
  obtain ⟨tQ, hQ⟩ := hv Q (by simp)
  obtain ⟨tR, hR⟩ := hv R (by simp)
  have hPQ : P - Q = (tP - tQ) • v := by
    rw [hP, hQ]; simp only [vadd_eq_add]; module
  have hRQ : R - Q = (tR - tQ) • v := by
    rw [hR, hQ]; simp only [vadd_eq_add]; module
  have h1 : inner ℝ (P - B) u - inner ℝ (Q - B) u = (tP - tQ) * inner ℝ v u := by
    rw [← inner_sub_left, show (P - B) - (Q - B) = P - Q by abel, hPQ, inner_smul_left]
    simp
  have h2 : inner ℝ (P - B) (rot90 u) - inner ℝ (Q - B) (rot90 u) =
      (tP - tQ) * inner ℝ v (rot90 u) := by
    rw [← inner_sub_left, show (P - B) - (Q - B) = P - Q by abel, hPQ, inner_smul_left]
    simp
  have h3 : inner ℝ (R - B) u - inner ℝ (Q - B) u = (tR - tQ) * inner ℝ v u := by
    rw [← inner_sub_left, show (R - B) - (Q - B) = R - Q by abel, hRQ, inner_smul_left]
    simp
  have h4 : inner ℝ (R - B) (rot90 u) - inner ℝ (Q - B) (rot90 u) =
      (tR - tQ) * inner ℝ v (rot90 u) := by
    rw [← inner_sub_left, show (R - B) - (Q - B) = R - Q by abel, hRQ, inner_smul_left]
    simp
  rw [h1, h2, h3, h4]
  ring

private lemma collinear_mem_affineSpan {P Q R : ℝ²} (hQR : Q ≠ R)
    (hcol : Collinear ℝ ({P, Q, R} : Set ℝ²)) : P ∈ affineSpan ℝ {Q, R} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨tP, hP⟩ := hv P (by simp)
  obtain ⟨tQ, hQ⟩ := hv Q (by simp)
  obtain ⟨tR, hR⟩ := hv R (by simp)
  have htQR : tQ ≠ tR := by
    intro h
    apply hQR
    rw [hQ, hR, h]
  rw [mem_line_iff_exists_smul]
  refine ⟨(tP - tR) / (tQ - tR), ?_⟩
  have hPR : P - R = (tP - tR) • v := by rw [hP, hR]; simp only [vadd_eq_add]; module
  have hQR' : Q - R = (tQ - tR) • v := by rw [hQ, hR]; simp only [vadd_eq_add]; module
  rw [hPR, hQR', smul_smul]
  have hsub : tQ - tR ≠ 0 := sub_ne_zero.mpr htQR
  rw [div_mul_cancel₀ _ hsub]

private lemma reflection_singleton_eq (H₁ A : ℝ²) :
    reflection (affineSpan ℝ ({H₁} : Set ℝ²)) A = (2 : ℝ) • H₁ - A := by
  have hmem : (orthogonalProjection (affineSpan ℝ ({H₁} : Set ℝ²)) A : ℝ²) = H₁ := by
    have h : ∀ P : ℝ², P ∈ affineSpan ℝ ({H₁} : Set ℝ²) → P = H₁ := by
      intro P hP
      have hpair : ({H₁} : Set ℝ²) = {H₁, H₁} := by simp
      rw [hpair, mem_line_iff_exists_smul] at hP
      obtain ⟨t, ht⟩ := hP
      simp [sub_eq_zero] at ht
      exact ht
    exact h _ (orthogonalProjection_mem A)
  rw [EuclideanGeometry.reflection_apply', hmem]
  simp only [vsub_eq_sub, vadd_eq_add]
  module

private lemma key_power_identity (a h c l m : ℝ) :
    let Px := c + l * (a - c)
    let Py := l * h
    let dx_XG := 3 * (l * m * a + m * (1 - l) * c) - (a + c) * (l + m - l * m)
    let dy_XG := 3 * l * m - (l + m - l * m)
    let dx_OG := c - 2 * a
    let dy_OG := 3 * a ^ 2 + h ^ 2 - 3 * a * c
    let E_OG := dx_XG * dy_OG - dy_XG * dx_OG * h ^ 2
    let c2 := a ^ 2 + h ^ 2
    let dotPA := a * Px + h * Py
    let kc2 := 2 * dotPA - c2
    let numP := c2 * (Px ^ 2 + Py ^ 2) - (kc2 + m * c2) * dotPA + kc2 * m * c2
    let F1_S := (1 - l) * c * (c2 * (a * c) ^ 2 - (kc2 + m * c2) * a * (a * c) * (2 * a - c) +
                  kc2 * m * c2 * (2 * a - c) ^ 2) - numP * a * c * (2 * a - c)
    let F2_S := (1 - l) * c * c2 * (-a * c ^ 2 * (a - c))
    3 * (F1_S - F2_S) = c * c2 * (2 * a - c) * (1 - l) * E_OG := by
  dsimp only
  ring

-- Pure real-number algebraic core: fast and isolated from EuclideanSpace elaboration
private lemma pb010_algebra_core
    (a h c l m xX yX x₁ y₁ p₁ x₂ y₂ p₂ xT yT : ℝ)
    (hc : c ≠ 0) (hh : h ≠ 0) (h2ac : 2 * a - c ≠ 0)
    (hl0 : l ≠ 0) (h1l : 1 - l ≠ 0) (hm0 : m ≠ 0)
    (hPBX : (c + l * (a - c)) * yX - (l * h) * xX = 0)
    (hQCX : (m * a - c) * yX - (m * h) * (xX - c) = 0)
    (hXOG : (xX - (a + c) / 3) * ((a ^ 2 + h ^ 2 - a * c) / (2 * h) - h / 3) -
            (yX - h / 3) * (c / 2 - (a + c) / 3) = 0)
    (k : ℝ) (hk : k = 2 * ((a * (c + l * (a - c)) + h * (l * h)) / (a ^ 2 + h ^ 2)) - 1)
    (hkm : k ≠ m)
    (hK1 : (k * a) ^ 2 + (k * h) ^ 2 - 2 * x₁ * (k * a) - 2 * y₁ * (k * h) + p₁ = 0)
    (hQ1 : (m * a) ^ 2 + (m * h) ^ 2 - 2 * x₁ * (m * a) - 2 * y₁ * (m * h) + p₁ = 0)
    (hP1 : (c + l * (a - c)) ^ 2 + (l * h) ^ 2 - 2 * x₁ * (c + l * (a - c)) - 2 * y₁ * (l * h) + p₁ = 0)
    (hT1 : xT ^ 2 + yT ^ 2 - 2 * x₁ * xT - 2 * y₁ * yT + p₁ = 0)
    (hH2 : a ^ 2 - 2 * x₂ * a + p₂ = 0)
    (hM2 : (c / 2) ^ 2 - 2 * x₂ * (c / 2) + p₂ = 0)
    (hP2 : (c + l * (a - c)) ^ 2 + (l * h) ^ 2 - 2 * x₂ * (c + l * (a - c)) - 2 * y₂ * (l * h) + p₂ = 0)
    (hT2 : xT ^ 2 + yT ^ 2 - 2 * x₂ * xT - 2 * y₂ * yT + p₂ = 0)
    (hO_ne : x₂ - x₁ ≠ 0 ∨ y₂ - y₁ ≠ 0)
    (hT_ne_P : xT ≠ c + l * (a - c) ∨ yT ≠ l * h) :
    let xD := a * c / (2 * a - c)
    let yD := a * c * (a - c) / (h * (2 * a - c))
    xT ^ 2 + yT ^ 2 - xD * xT - yD * yT = 0 := by
  have hc2_pos : 0 < a ^ 2 + h ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hh)
  have hc2_ne : a ^ 2 + h ^ 2 ≠ 0 := ne_of_gt hc2_pos
  set xP := c + l * (a - c)
  set yP := l * h
  set D := l + m - l * m
  have hD_yX : c * D * yX = l * m * c * h := by
    dsimp [D]
    linear_combination m * hPBX - l * hQCX
  have hD_ne : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hD_yX
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl0 hm0) hc) hh hD_yX.symm
  have hyX_eq : yX = l * m * h / D := by
    field_simp
    have : c * (yX * D - l * m * h) = 0 := by linear_combination hD_yX
    linarith only [(mul_eq_zero.mp this).resolve_left hc]
  have hxX_eq : xX = (l * m * a + m * (1 - l) * c) / D := by
    rw [hyX_eq] at hPBX
    field_simp at hPBX ⊢
    have hlh : l * h ≠ 0 := mul_ne_zero hl0 hh
    have : (l * h) * (xX * D - (l * m * a + m * (1 - l) * c)) = 0 := by
      linear_combination -hPBX
    linarith only [(mul_eq_zero.mp this).resolve_left hlh]
  have hE_OG : (3 * (l * m * a + m * (1 - l) * c) - (a + c) * (l + m - l * m)) *
      (3 * a ^ 2 + h ^ 2 - 3 * a * c) -
      (3 * l * m - (l + m - l * m)) * (c - 2 * a) * h ^ 2 = 0 := by
    rw [hxX_eq, hyX_eq] at hXOG
    field_simp at hXOG
    dsimp [D] at hXOG
    linear_combination hXOG
  have hx₂_eq : 2 * x₂ = a + c / 2 := by
    have hdiff : (2 * a - c) * (a + c / 2 - 2 * x₂) = 0 := by
      linear_combination 2 * hH2 - 2 * hM2
    linarith only [(mul_eq_zero.mp hdiff).resolve_left h2ac]
  have hp₂_eq : p₂ = a * c / 2 := by
    linear_combination hH2 + a * hx₂_eq
  -- Explicit Φ₁ for circle (KPQ)
  set τ : ℝ := -(xP ^ 2 + yP ^ 2 - (k + m) * (a * xP + h * yP) +
    k * m * (a ^ 2 + h ^ 2)) / ((1 - l) * c * h)
  let Φ₁ : ℝ → ℝ → ℝ := fun x y =>
    x ^ 2 + y ^ 2 - (k + m) * (a * x + h * y) + k * m * (a ^ 2 + h ^ 2) + τ * (h * x - a * y)
  have hΦ₁_K : Φ₁ (k * a) (k * h) = 0 := by dsimp [Φ₁]; ring
  have hΦ₁_Q : Φ₁ (m * a) (m * h) = 0 := by dsimp [Φ₁]; ring
  have hΦ₁_P : Φ₁ xP yP = 0 := by
    have hdetPA : h * xP - a * yP = (1 - l) * c * h := by dsimp [xP, yP]; ring
    have hden_ne : (1 - l) * c * h ≠ 0 := mul_ne_zero (mul_ne_zero h1l hc) hh
    dsimp [Φ₁, τ]
    rw [hdetPA]
    field_simp
    ring
  set A₁ : ℝ := 2 * x₁ - (k + m) * a + τ * h
  set B₁ : ℝ := 2 * y₁ - (k + m) * h - τ * a
  set C₁ : ℝ := k * m * (a ^ 2 + h ^ 2) - p₁
  have hL_eq : ∀ x y : ℝ,
      Φ₁ x y - (x ^ 2 + y ^ 2 - 2 * x₁ * x - 2 * y₁ * y + p₁) = A₁ * x + B₁ * y + C₁ := by
    intro x y; dsimp [Φ₁, A₁, B₁, C₁]; ring
  have hLK : A₁ * (k * a) + B₁ * (k * h) + C₁ = 0 := by
    rw [← hL_eq, hΦ₁_K, hK1, sub_self]
  have hLQ : A₁ * (m * a) + B₁ * (m * h) + C₁ = 0 := by
    rw [← hL_eq, hΦ₁_Q, hQ1, sub_self]
  have hLP : A₁ * xP + B₁ * yP + C₁ = 0 := by
    rw [← hL_eq, hΦ₁_P, hP1, sub_self]
  have hA₁B₁ : A₁ * a + B₁ * h = 0 := by
    have hfac : (k - m) * (A₁ * a + B₁ * h) = 0 := by linear_combination hLK - hLQ
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hkm)
  have hC₁ : C₁ = 0 := by linear_combination hLK - k * hA₁B₁
  have hA₁ : A₁ = 0 := by
    rw [hC₁] at hLP
    have hfac : (1 - l) * c * h * A₁ = 0 := by
      dsimp [xP, yP] at hLP
      linear_combination h * hLP - (l * h) * hA₁B₁
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero h1l hc) hh)
  have hB₁ : B₁ = 0 := by
    rw [hA₁] at hA₁B₁
    have : h * B₁ = 0 := by linarith only [hA₁B₁]
    exact (mul_eq_zero.mp this).resolve_left hh
  set xD := a * c / (2 * a - c)
  set yD := a * c * (a - c) / (h * (2 * a - c))
  have hxD_mul : (2 * a - c) * xD = a * c := mul_div_cancel₀ _ h2ac
  have hyD_mul : h * (2 * a - c) * yD = a * c * (a - c) :=
    mul_div_cancel₀ _ (mul_ne_zero hh h2ac)
  have hpow_S : xD ^ 2 - 2 * x₁ * xD + p₁ = xD ^ 2 - 2 * x₂ * xD + p₂ := by
    have h1 : xD ^ 2 - 2 * x₁ * xD + p₁ = Φ₁ xD 0 := by
      have := hL_eq xD 0
      rw [hA₁, hB₁, hC₁] at this
      linarith only [this]
    have h2 : xD ^ 2 - 2 * x₂ * xD + p₂ = (xD - a) * (xD - c / 2) := by
      rw [hx₂_eq, hp₂_eq]; ring
    rw [h1, h2]
    have hid := key_power_identity a h c l m
    dsimp only at hid
    rw [hE_OG, mul_zero] at hid
    have hF_eq :
        (1 - l) * c * ((a ^ 2 + h ^ 2) * (a * c) ^ 2 -
          (2 * (a * xP + h * yP) - (a ^ 2 + h ^ 2) + m * (a ^ 2 + h ^ 2)) *
            a * (a * c) * (2 * a - c) +
          (2 * (a * xP + h * yP) - (a ^ 2 + h ^ 2)) * m * (a ^ 2 + h ^ 2) *
            (2 * a - c) ^ 2) -
        ((a ^ 2 + h ^ 2) * (xP ^ 2 + yP ^ 2) -
          (2 * (a * xP + h * yP) - (a ^ 2 + h ^ 2) + m * (a ^ 2 + h ^ 2)) *
            (a * xP + h * yP) +
          (2 * (a * xP + h * yP) - (a ^ 2 + h ^ 2)) * m * (a ^ 2 + h ^ 2)) *
          a * c * (2 * a - c) =
        (1 - l) * c * (a ^ 2 + h ^ 2) * (-a * c ^ 2 * (a - c)) := by
      dsimp only [xP, yP]; linarith only [hid]
    have hk_mul : (a ^ 2 + h ^ 2) * k = 2 * (a * xP + h * yP) - (a ^ 2 + h ^ 2) := by
      have hdiv : (a ^ 2 + h ^ 2) * ((a * xP + h * yP) / (a ^ 2 + h ^ 2)) = a * xP + h * yP :=
        mul_div_cancel₀ _ hc2_ne
      rw [hk]
      linear_combination 2 * hdiv
    have hτ_mul : (1 - l) * c * h * τ =
        -(xP ^ 2 + yP ^ 2 - (k + m) * (a * xP + h * yP) + k * m * (a ^ 2 + h ^ 2)) := by
      dsimp only [τ]
      exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero h1l hc) hh)
    have hstep1 : (2 * a - c) * (Φ₁ xD 0 - (xD - a) * (xD - c / 2)) =
        (a + c / 2 - (k + m) * a + τ * h) * (a * c) +
        (k * m * (a ^ 2 + h ^ 2) - a * c / 2) * (2 * a - c) := by
      dsimp only [Φ₁]
      linear_combination (a + c / 2 - (k + m) * a + τ * h) * hxD_mul
    have hstep2 : (1 - l) * c * (2 * a - c) * (Φ₁ xD 0 - (xD - a) * (xD - c / 2)) =
        (1 - l) * c * ((a + c / 2 - (k + m) * a) * (a * c) +
          (k * m * (a ^ 2 + h ^ 2) - a * c / 2) * (2 * a - c)) -
        (xP ^ 2 + yP ^ 2 - (k + m) * (a * xP + h * yP) + k * m * (a ^ 2 + h ^ 2)) * (a * c) := by
      linear_combination (1 - l) * c * hstep1 + (a * c) * hτ_mul
    have hdenom_ne : (1 - l) * c * (a ^ 2 + h ^ 2) * (2 * a - c) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h1l hc) hc2_ne) (pow_ne_zero 2 h2ac)
    have hmul_eq : (1 - l) * c * (a ^ 2 + h ^ 2) * (2 * a - c) ^ 2 *
        (Φ₁ xD 0 - (xD - a) * (xD - c / 2)) = 0 := by
      linear_combination
        (a ^ 2 + h ^ 2) * (2 * a - c) * hstep2 + hF_eq
        + ((1 - l) * c * (2 * a - c) * (m * (a ^ 2 + h ^ 2) * (2 * a - c) - a * (a * c))
           - a * c * (2 * a - c) * (m * (a ^ 2 + h ^ 2) - (a * xP + h * yP))) * hk_mul
    linarith only [(mul_eq_zero.mp hmul_eq).resolve_left hdenom_ne]
  -- Radical axis gives S, P, T collinear
  have hrad_PS : (x₂ - x₁) * (xP - xD) + (y₂ - y₁) * yP = 0 := by
    linear_combination (hP1 - hP2 - hpow_S) / 2
  have hrad_TS : (x₂ - x₁) * (xT - xD) + (y₂ - y₁) * yT = 0 := by
    linear_combination (hT1 - hT2 - hpow_S) / 2
  have hSPT : (xT - xD) * yP - yT * (xP - xD) = 0 := by
    rcases hO_ne with hx_ne | hy_ne
    · have : (x₂ - x₁) * ((xT - xD) * yP - yT * (xP - xD)) = 0 := by
        linear_combination yP * hrad_TS - yT * hrad_PS
      exact (mul_eq_zero.mp this).resolve_left hx_ne
    · have : (y₂ - y₁) * ((xT - xD) * yP - yT * (xP - xD)) = 0 := by
        linear_combination (xT - xD) * hrad_PS - (xP - xD) * hrad_TS
      exact (mul_eq_zero.mp this).resolve_left hy_ne
  -- Inversion at S sends P ∈ AC to T ∈ ω
  have hyP_ne : yP ≠ 0 := mul_ne_zero hl0 hh
  set ρ : ℝ := yT / yP
  have hyT_eq : yT = ρ * yP := by dsimp [ρ]; rw [div_mul_cancel₀ _ hyP_ne]
  have hxT_eq : xT = xD + ρ * (xP - xD) := by
    have : yP * (xT - (xD + ρ * (xP - xD))) = 0 := by
      rw [hyT_eq] at hSPT; linear_combination hSPT
    linarith only [(mul_eq_zero.mp this).resolve_left hyP_ne]
  have hρ_ne1 : ρ ≠ 1 := by
    intro h1
    rcases hT_ne_P with hx | hy
    · exact hx (by rw [hxT_eq, h1]; ring)
    · exact hy (by rw [hyT_eq, h1]; ring)
  have hvieta : (ρ - 1) * (ρ * ((xP - xD) ^ 2 + yP ^ 2) - (xD - a) * (xD - c / 2)) = 0 := by
    rw [hxT_eq, hyT_eq] at hT2
    linear_combination hT2 - ρ * hP2 - (ρ - 1) * xD * hx₂_eq + (ρ - 1) * hp₂_eq
  have hinv : ρ * ((xP - xD) ^ 2 + yP ^ 2) = (xD - a) * (xD - c / 2) := by
    linarith only [(mul_eq_zero.mp hvieta).resolve_left (sub_ne_zero.mpr hρ_ne1)]
  dsimp only
  have hstep1 : xT ^ 2 + yT ^ 2 - xD * xT - yD * yT =
      ρ * (ρ * ((xP - xD) ^ 2 + yP ^ 2) + xD * (xP - xD) - yD * yP) := by
    rw [hxT_eq, hyT_eq]; ring
  rw [hstep1, hinv]
  have hconst : (xD - a) * (xD - c / 2) + xD * (xP - xD) - yD * yP = 0 := by
    have hmul : (2 * a - c) * ((xD - a) * (xD - c / 2) + xD * (xP - xD) - yD * yP) = 0 := by
      dsimp only [xP, yP]
      linear_combination (c / 2 - a + l * (a - c)) * hxD_mul - l * hyD_mul
    exact (mul_eq_zero.mp hmul).resolve_left h2ac
  rw [hconst, mul_zero]

end Helpers

theorem PBAdvanced010
    -- a triangle ABC
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    -- ABC is non-isosceles
    (n_isosceles : [dist A B, dist A C, dist B C].Nodup )
    (O : ℝ²) (hO : O = circumcenter ⟨![A, B, C], tri⟩) -- O is the circumcenter
    (G : ℝ²) (hG : G = Finset.centroid ℝ .univ ![A, B, C]) -- G is the centroid
    (H : ℝ²) (hH : H = altitudeFoot ⟨![A, B, C], tri⟩ 0) -- H is the foot from A
    (M : ℝ²) (hM : M = midpoint ℝ B C) : -- $M$ is the midpoint of $B C$
    -- There is a sphere ω independent of the point `X`
    ∃ ω : Sphere ℝ²,
    -- For a point $X$ on the line $OG$, not on any side line,
    ∀ (X : ℝ²) (hX : Collinear ℝ {X, O, G} ∧ X ∉ (affineSpan ℝ {A, B} : Set ℝ²) ∪ (affineSpan ℝ {A, C} : Set ℝ²) ∪ (affineSpan ℝ {B, C} : Set ℝ²))
    -- let the line $BX$ intersect $AC$ at $P$,
    (P : ℝ²) (hP : Collinear ℝ {P, B, X} ∧ Collinear ℝ {P, A, C})
    -- let the line $CX$ intersect $AB$ at $Q$.
    (Q : ℝ²) (hQ : Collinear ℝ {Q, C, X} ∧ Collinear ℝ {Q, A, B})
    -- Let $H_1$ be the foot of the perpendicular from $P$ to the line $AB$,
    (H₁ : ℝ²) (hH₁ : H₁ = orthogonalProjection (affineSpan ℝ {A, B}) P)
    -- let $K$ be the reflection of $A$ about $H_1$.
    (K : ℝ²) (hK : K = reflection (affineSpan ℝ {H₁}) A)
    -- K ≠ Q (non-degeneracy: prevents 3-point trivial cosphericality)
    (hK_ne_Q : K ≠ Q)
    -- The two circumcircles are distinct (non-degeneracy: prevents coincidence at X = G)
    (hCircles_ne : ¬ Cospherical ({K, P, Q, H, M} : Set ℝ²))
    -- Let $T$ be the second intersection of the circumcircle of triangle $KPQ$ and the circumcircle of triangle $PHM$.
    (T : ℝ²) (hT : T ≠ P ∧ Cospherical {T, K, P, Q} ∧ Cospherical {T, P, H, M}),
    -- Prove that as $X$ moves along the line $OG$, $T$ moves along a fixed circle.
    T ∈ ω := by
  let s : Affine.Simplex ℝ ℝ² 2 := ⟨![A, B, C], tri⟩
  have hAB_ne : A ≠ B := by
    have := tri.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    simpa using this
  have hAC_ne : A ≠ C := by
    have := tri.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    simpa using this
  have hBC_ne : B ≠ C := by
    have := tri.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    simpa using this
  -- Orthonormal frame (u, v) centered at B with C - B = c • u
  let c : ℝ := dist C B
  have hc_pos : 0 < c := dist_pos.mpr hBC_ne.symm
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  let u : ℝ² := c⁻¹ • (C - B)
  let v : ℝ² := rot90 u
  have hu : inner ℝ u u = 1 := by
    dsimp [u]
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm]
    simp only [RCLike.conj_to_real]
    change c⁻¹ * (c⁻¹ * c ^ 2) = 1
    field_simp
  have hv : inner ℝ v v = 1 := inner_rot90_self u hu
  have huv : inner ℝ u v = 0 := inner_u_rot90 u
  let cx : ℝ² → ℝ := fun Z => inner ℝ (Z - B) u
  let cy : ℝ² → ℝ := fun Z => inner ℝ (Z - B) v
  have hdist_sq : ∀ Z₁ Z₂ : ℝ², dist Z₁ Z₂ ^ 2 = (cx Z₁ - cx Z₂) ^ 2 + (cy Z₁ - cy Z₂) ^ 2 := by
    intro Z₁ Z₂
    rw [dist_sq_onb u Z₁ Z₂ hu]
    have h1 : inner ℝ (Z₁ - Z₂) u = cx Z₁ - cx Z₂ := by
      dsimp [cx]; rw [← inner_sub_left]; congr 1; abel
    have h2 : inner ℝ (Z₁ - Z₂) v = cy Z₁ - cy Z₂ := by
      dsimp [cy]; rw [← inner_sub_left]; congr 1; abel
    rw [h1, h2]
  have hpt_ext : ∀ Z₁ Z₂ : ℝ², cx Z₁ = cx Z₂ → cy Z₁ = cy Z₂ → Z₁ = Z₂ := by
    intro Z₁ Z₂ hx hy
    have hsq : dist Z₁ Z₂ ^ 2 = 0 := by rw [hdist_sq, hx, hy]; ring
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hcxB : cx B = 0 := by simp [cx]
  have hcyB : cy B = 0 := by simp [cy]
  have hCB : C - B = c • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  have hcxC : cx C = c := by
    change inner ℝ (C - B) u = c
    rw [hCB, inner_smul_left, hu]; simp
  have hcyC : cy C = 0 := by
    change inner ℝ (C - B) v = 0
    rw [hCB, inner_smul_left, huv]; simp
  let a : ℝ := cx A
  let h : ℝ := cy A
  have hAB_decomp : A - B = a • u + h • v := decomp_onb u (A - B) hu
  have hh_ne : h ≠ 0 := by
    intro hh0
    have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] (1 : Fin 3)).mp tri
    have h1 : A - B = (a / c) • (C - B) := by
      calc A - B = a • u + h • v := hAB_decomp
        _ = a • u := by rw [hh0, zero_smul, add_zero]
        _ = (a / c) • (c • u) := by conv_rhs => rw [smul_smul, div_mul_cancel₀ _ hc_ne]
        _ = (a / c) • (C - B) := by rw [← hCB]
    let g : {i : Fin 3 // i ≠ 1} → ℝ := fun i => if i.1 = 0 then 1 else -(a / c)
    have hsum : ∑ i : {i : Fin 3 // i ≠ 1}, g i • (![A, B, C] i.1 -ᵥ ![A, B, C] 1) = 0 := by
      have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 1}) =
          {⟨0, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        fin_cases i
        · left; rfl
        · exact absurd rfl hi
        · right; rfl
      rw [huniv, Finset.sum_pair (by decide)]
      simp only [g, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        vsub_eq_sub, one_smul]
      rw [h1]
      module
    have hzero := (Fintype.linearIndependent_iff.mp hlin g hsum) ⟨0, by decide⟩
    simp [g] at hzero
  have h2ac_ne : 2 * a - c ≠ 0 := by
    have hAB_ne_AC : dist A B ≠ dist A C := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n_isosceles
      exact n_isosceles.1.1
    intro h0
    apply hAB_ne_AC
    apply eq_of_sq_eq_sq_of_nonneg dist_nonneg dist_nonneg
    rw [hdist_sq A B, hdist_sq A C, hcxB, hcyB, hcxC, hcyC]
    change (a - 0) ^ 2 + (h - 0) ^ 2 = (a - c) ^ 2 + (h - 0) ^ 2
    linear_combination c * h0
  -- Coordinates of M, G, O, H
  have hcxM : cx M = c / 2 := by
    change inner ℝ (M - B) u = c / 2
    rw [hM, show midpoint ℝ B C - B = (1 / 2 : ℝ) • (C - B) by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module]
    rw [hCB, smul_smul, inner_smul_left, hu]
    simp; ring
  have hcyM : cy M = 0 := by
    change inner ℝ (M - B) v = 0
    rw [hM, show midpoint ℝ B C - B = (1 / 2 : ℝ) • (C - B) by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module]
    rw [hCB, smul_smul, inner_smul_left, huv]
    simp
  have hGB : G - B = (1 / 3 : ℝ) • (A - B) + (1 / 3 : ℝ) • (C - B) := by
    rw [hG, Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ .univ (by simp))]
    simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    module
  have hcxG : cx G = (a + c) / 3 := by
    change inner ℝ (G - B) u = (a + c) / 3
    rw [hGB, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    change (1 / 3 : ℝ) * a + (1 / 3 : ℝ) * cx C = (a + c) / 3
    rw [hcxC]; ring
  have hcyG : cy G = h / 3 := by
    change inner ℝ (G - B) v = h / 3
    rw [hGB, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    change (1 / 3 : ℝ) * h + (1 / 3 : ℝ) * cy C = h / 3
    rw [hcyC]; ring
  have hdistO_AB : dist A O ^ 2 = dist B O ^ 2 := by
    have hA : dist A O = s.circumradius := by
      rw [hO]; simpa [s] using s.dist_circumcenter_eq_circumradius 0
    have hB : dist B O = s.circumradius := by
      rw [hO]; simpa [s] using s.dist_circumcenter_eq_circumradius 1
    rw [hA, hB]
  have hdistO_CB : dist C O ^ 2 = dist B O ^ 2 := by
    have hC : dist C O = s.circumradius := by
      rw [hO]; simpa [s] using s.dist_circumcenter_eq_circumradius 2
    have hB : dist B O = s.circumradius := by
      rw [hO]; simpa [s] using s.dist_circumcenter_eq_circumradius 1
    rw [hC, hB]
  have hcxO : cx O = c / 2 := by
    rw [hdist_sq C O, hdist_sq B O, hcxC, hcyC, hcxB, hcyB] at hdistO_CB
    have : c * (c - 2 * cx O) = 0 := by linear_combination hdistO_CB
    linarith only [(mul_eq_zero.mp this).resolve_left hc_ne]
  have hcyO : cy O = (a ^ 2 + h ^ 2 - a * c) / (2 * h) := by
    rw [hdist_sq A O, hdist_sq B O, hcxO, hcxB, hcyB] at hdistO_AB
    have hlin : 2 * h * cy O = a ^ 2 + h ^ 2 - a * c := by
      change (a - c / 2) ^ 2 + (h - cy O) ^ 2 = (0 - c / 2) ^ 2 + (0 - cy O) ^ 2 at hdistO_AB
      linarith only [hdistO_AB]
    field_simp
    linarith only [hlin]
  have himg_face0 : s.points '' ({0}ᶜ : Set (Fin 3)) = ({B, C} : Set ℝ²) := by
    ext Z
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
  have hrange_face0 : Set.range (s.faceOpposite 0).points = ({B, C} : Set ℝ²) := by
    rw [s.range_faceOpposite_points 0, himg_face0]
  have hH_on_BC : H ∈ affineSpan ℝ ({B, C} : Set ℝ²) := by
    rw [hH, ← hrange_face0]
    exact s.altitudeFoot_mem_affineSpan_faceOpposite 0
  have hH_orth : inner ℝ (C - B) (H - A) = 0 := by
    have hmem_alt : H ∈ s.altitude 0 := by rw [hH]; exact s.altitudeFoot_mem_altitude 0
    have hA_alt : A ∈ s.altitude 0 := by simpa [s] using s.mem_altitude 0
    have hdir : H - A ∈ (s.altitude 0).direction := by
      change H -ᵥ A ∈ (s.altitude 0).direction
      exact AffineSubspace.vsub_mem_direction hmem_alt hA_alt
    rw [Affine.Simplex.direction_altitude, himg_face0] at hdir
    have hCB_mem : C - B ∈ vectorSpan ℝ ({B, C} : Set ℝ²) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    exact (Submodule.mem_orthogonal _ _).mp hdir.1 (C - B) hCB_mem
  have hcyH : cy H = 0 := by
    rw [Set.pair_comm, mem_line_iff_exists_smul] at hH_on_BC
    obtain ⟨t, ht⟩ := hH_on_BC
    change inner ℝ (H - B) v = 0
    rw [ht, hCB, smul_smul, inner_smul_left, huv]
    simp
  have hcxH : cx H = a := by
    rw [hCB, inner_smul_left, RCLike.conj_to_real] at hH_orth
    have h0 : inner ℝ u (H - A) = 0 := (mul_eq_zero.mp hH_orth).resolve_left hc_ne
    rw [real_inner_comm] at h0
    have hsub : inner ℝ (H - B) u - inner ℝ (A - B) u = 0 := by
      rw [← inner_sub_left, show (H - B) - (A - B) = H - A by abel]; exact h0
    change cx H - a = 0 at hsub
    linarith only [hsub]
  -- Construct the fixed circle ω
  let xD : ℝ := a * c / (2 * a - c)
  let yD : ℝ := a * c * (a - c) / (h * (2 * a - c))
  let Cω : ℝ² := B + (xD / 2) • u + (yD / 2) • v
  let rω : ℝ := dist Cω B
  refine ⟨⟨Cω, rω⟩, ?_⟩
  have hcxCω : cx Cω = xD / 2 := by
    change inner ℝ ((B + (xD / 2) • u + (yD / 2) • v) - B) u = xD / 2
    rw [show B + (xD / 2) • u + (yD / 2) • v - B = (xD / 2) • u + (yD / 2) • rot90 u by abel]
    exact inner_lincomb_u hu (xD / 2) (yD / 2)
  have hcyCω : cy Cω = yD / 2 := by
    change inner ℝ ((B + (xD / 2) • u + (yD / 2) • v) - B) (rot90 u) = yD / 2
    rw [show B + (xD / 2) • u + (yD / 2) • v - B = (xD / 2) • u + (yD / 2) • rot90 u by abel]
    exact inner_lincomb_v hu (xD / 2) (yD / 2)
  have hrω_sq : rω ^ 2 = (xD / 2) ^ 2 + (yD / 2) ^ 2 := by
    change dist Cω B ^ 2 = (xD / 2) ^ 2 + (yD / 2) ^ 2
    rw [hdist_sq Cω B, hcxCω, hcyCω, hcxB, hcyB]
    ring
  -- Now prove T ∈ ⟨Cω, rω⟩
  intro X hX P hP Q hQ H₁ hH₁ K hK hK_ne_Q hCircles_ne T hT
  have hX_not_AB : X ∉ (affineSpan ℝ ({A, B} : Set ℝ²) : Set ℝ²) :=
    fun hmem => hX.2 (Or.inl (Or.inl hmem))
  have hX_not_BC : X ∉ (affineSpan ℝ ({B, C} : Set ℝ²) : Set ℝ²) :=
    fun hmem => hX.2 (Or.inr hmem)
  have hcyX_ne : cy X ≠ 0 := by
    intro h0
    apply hX_not_BC
    rw [SetLike.mem_coe, Set.pair_comm, mem_line_iff_exists_smul]
    refine ⟨cx X / c, ?_⟩
    calc X - B = cx X • u + cy X • v := decomp_onb u (X - B) hu
      _ = cx X • u := by rw [h0, zero_smul, add_zero]
      _ = (cx X / c) • (c • u) := by conv_rhs => rw [smul_smul, div_mul_cancel₀ _ hc_ne]
      _ = (cx X / c) • (C - B) := by rw [← hCB]
  have hX_off_AB : h * cx X - a * cy X ≠ 0 := by
    intro h0
    apply hX_not_AB
    rw [SetLike.mem_coe, mem_line_iff_exists_smul]
    refine ⟨cy X / h, ?_⟩
    have hEq : X = (cy X / h) • (A - B) + B := by
      apply hpt_ext
      · change cx X = inner ℝ (((cy X / h) • (A - B) + B) - B) u
        rw [show (cy X / h) • (A - B) + B - B = (cy X / h) • (A - B) by abel,
          inner_smul_left, RCLike.conj_to_real]
        change cx X = (cy X / h) * a
        field_simp; linarith only [h0]
      · change cy X = inner ℝ (((cy X / h) • (A - B) + B) - B) v
        rw [show (cy X / h) • (A - B) + B - B = (cy X / h) • (A - B) by abel,
          inner_smul_left, RCLike.conj_to_real]
        change cy X = (cy X / h) * h
        field_simp
    exact sub_eq_iff_eq_add.mpr hEq
  -- Parameterize P on AC and Q on AB
  have hP_mem_AC : P ∈ affineSpan ℝ ({A, C} : Set ℝ²) := collinear_mem_affineSpan hAC_ne hP.2
  obtain ⟨l, hl⟩ := mem_line_iff_exists_smul.mp hP_mem_AC
  have hcxP : cx P = c + l * (a - c) := by
    have hPB : P - B = (C - B) + l • ((A - B) - (C - B)) := by
      rw [show P - B = (C - B) + (P - C) by abel, hl, show A - C = (A - B) - (C - B) by abel]
    change inner ℝ (P - B) u = c + l * (a - c)
    rw [hPB, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hsub : inner ℝ ((A - B) - (C - B)) u = a - cx C := inner_sub_left _ _ _
    rw [hsub]
    change cx C + l * (a - cx C) = c + l * (a - c)
    rw [hcxC]
  have hcyP : cy P = l * h := by
    have hPB : P - B = (C - B) + l • ((A - B) - (C - B)) := by
      rw [show P - B = (C - B) + (P - C) by abel, hl, show A - C = (A - B) - (C - B) by abel]
    change inner ℝ (P - B) v = l * h
    rw [hPB, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hsub : inner ℝ ((A - B) - (C - B)) v = h - cy C := inner_sub_left _ _ _
    rw [hsub]
    change cy C + l * (h - cy C) = l * h
    rw [hcyC]; ring
  have hQ_mem_AB : Q ∈ affineSpan ℝ ({A, B} : Set ℝ²) := collinear_mem_affineSpan hAB_ne hQ.2
  obtain ⟨m, hm⟩ := mem_line_iff_exists_smul.mp hQ_mem_AB
  have hcxQ : cx Q = m * a := by
    change inner ℝ (Q - B) u = m * a
    rw [hm, inner_smul_left, RCLike.conj_to_real]
  have hcyQ : cy Q = m * h := by
    change inner ℝ (Q - B) v = m * h
    rw [hm, inner_smul_left, RCLike.conj_to_real]
  -- Collinearity equations
  have hPBX : (c + l * (a - c)) * cy X - (l * h) * cx X = 0 := by
    have h1 := collinear_det_zero (u := u) (B := B) hP.1
    change (cx P - cx B) * (cy X - cy B) - (cy P - cy B) * (cx X - cx B) = 0 at h1
    rw [hcxB, hcyB, hcxP, hcyP] at h1
    linarith only [h1]
  have hQCX : (m * a - c) * cy X - (m * h) * (cx X - c) = 0 := by
    have h1 := collinear_det_zero (u := u) (B := B) hQ.1
    change (cx Q - cx C) * (cy X - cy C) - (cy Q - cy C) * (cx X - cx C) = 0 at h1
    rw [hcxC, hcyC, hcxQ, hcyQ] at h1
    linarith only [h1]
  have hXOG : (cx X - (a + c) / 3) * ((a ^ 2 + h ^ 2 - a * c) / (2 * h) - h / 3) -
      (cy X - h / 3) * (c / 2 - (a + c) / 3) = 0 := by
    have h1 := collinear_det_zero (u := u) (B := B) hX.1
    change (cx X - cx O) * (cy G - cy O) - (cy X - cy O) * (cx G - cx O) = 0 at h1
    rw [hcxG, hcyG, hcxO, hcyO] at h1
    linear_combination -h1
  have hl_ne0 : l ≠ 0 := by
    intro h0
    rw [h0] at hPBX
    have : c * cy X = 0 := by linarith only [hPBX]
    exact (mul_eq_zero.mp this).elim hc_ne hcyX_ne
  have h1l_ne0 : 1 - l ≠ 0 := by
    intro h0
    have hl1 : l = 1 := by linarith only [h0]
    rw [hl1] at hPBX
    apply hX_off_AB
    linarith only [hPBX]
  have hm_ne0 : m ≠ 0 := by
    intro h0
    rw [h0] at hQCX
    have : c * cy X = 0 := by linarith only [hQCX]
    exact (mul_eq_zero.mp this).elim hc_ne hcyX_ne
  -- Coordinates of H₁ and K
  have hH₁_mem : H₁ ∈ affineSpan ℝ ({A, B} : Set ℝ²) := by
    rw [hH₁]; exact orthogonalProjection_mem P
  obtain ⟨α, hα⟩ := mem_line_iff_exists_smul.mp hH₁_mem
  have hH₁_orth : inner ℝ (A - B) (P - H₁) = 0 := by
    have h1 : P - H₁ ∈ (affineSpan ℝ ({A, B} : Set ℝ²)).directionᗮ := by
      rw [hH₁]
      change P -ᵥ (orthogonalProjection (affineSpan ℝ ({A, B} : Set ℝ²)) P : ℝ²) ∈ _
      exact vsub_orthogonalProjection_mem_direction_orthogonal _ P
    exact mem_direction_pair_orth_iff.mp h1
  have hcxH₁ : cx H₁ = α * a := by
    change inner ℝ (H₁ - B) u = α * a
    rw [hα, inner_smul_left, RCLike.conj_to_real]
  have hcyH₁ : cy H₁ = α * h := by
    change inner ℝ (H₁ - B) v = α * h
    rw [hα, inner_smul_left, RCLike.conj_to_real]
  have hα_eq : α = (a * (c + l * (a - c)) + h * (l * h)) / (a ^ 2 + h ^ 2) := by
    rw [inner_onb u (A - B) (P - H₁) hu] at hH₁_orth
    have h1 : inner ℝ (P - H₁) u = cx P - cx H₁ := by
      dsimp [cx]; rw [← inner_sub_left]; congr 1; abel
    have h2 : inner ℝ (P - H₁) v = cy P - cy H₁ := by
      dsimp [cy]; rw [← inner_sub_left]; congr 1; abel
    rw [h1, h2, hcxH₁, hcyH₁, hcxP, hcyP] at hH₁_orth
    change a * (c + l * (a - c) - α * a) + h * (l * h - α * h) = 0 at hH₁_orth
    have hc2_ne : a ^ 2 + h ^ 2 ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hh_ne))
    field_simp
    linarith only [hH₁_orth]
  have hK_eq : K = (2 : ℝ) • H₁ - A := by
    rw [hK]; exact reflection_singleton_eq H₁ A
  let k : ℝ := 2 * α - 1
  have hcxK : cx K = k * a := by
    change inner ℝ (K - B) u = k * a
    rw [hK_eq, show (2 : ℝ) • H₁ - A - B = (2 : ℝ) • (H₁ - B) - (A - B) by module,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    change 2 * cx H₁ - a = (2 * α - 1) * a
    rw [hcxH₁]; ring
  have hcyK : cy K = k * h := by
    change inner ℝ (K - B) v = k * h
    rw [hK_eq, show (2 : ℝ) • H₁ - A - B = (2 : ℝ) • (H₁ - B) - (A - B) by module,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    change 2 * cy H₁ - h = (2 * α - 1) * h
    rw [hcyH₁]; ring
  have hk_ne_m : k ≠ m := by
    intro hkm
    apply hK_ne_Q
    exact hpt_ext K Q (by rw [hcxK, hcxQ, hkm]) (by rw [hcyK, hcyQ, hkm])
  -- Extract the two circles Γ₁ and Γ₂
  obtain ⟨O₁, r₁, hO₁⟩ := hT.2.1
  obtain ⟨O₂, r₂, hO₂⟩ := hT.2.2
  let x₁ := cx O₁; let y₁ := cy O₁; let p₁ := x₁ ^ 2 + y₁ ^ 2 - r₁ ^ 2
  let x₂ := cx O₂; let y₂ := cy O₂; let p₂ := x₂ ^ 2 + y₂ ^ 2 - r₂ ^ 2
  have hcirc₁ : ∀ Z ∈ ({T, K, P, Q} : Set ℝ²),
      cx Z ^ 2 + cy Z ^ 2 - 2 * x₁ * cx Z - 2 * y₁ * cy Z + p₁ = 0 := by
    intro Z hZ
    have hd : dist Z O₁ ^ 2 = r₁ ^ 2 := by rw [hO₁ Z hZ]
    rw [hdist_sq Z O₁] at hd
    change (cx Z - x₁) ^ 2 + (cy Z - y₁) ^ 2 = r₁ ^ 2 at hd
    dsimp only [p₁]; linarith only [hd]
  have hcirc₂ : ∀ Z ∈ ({T, P, H, M} : Set ℝ²),
      cx Z ^ 2 + cy Z ^ 2 - 2 * x₂ * cx Z - 2 * y₂ * cy Z + p₂ = 0 := by
    intro Z hZ
    have hd : dist Z O₂ ^ 2 = r₂ ^ 2 := by rw [hO₂ Z hZ]
    rw [hdist_sq Z O₂] at hd
    change (cx Z - x₂) ^ 2 + (cy Z - y₂) ^ 2 = r₂ ^ 2 at hd
    dsimp only [p₂]; linarith only [hd]
  have hO₁_ne_O₂ : x₂ - x₁ ≠ 0 ∨ y₂ - y₁ ≠ 0 := by
    by_contra hsame
    push_neg at hsame
    have hOeq : O₁ = O₂ := hpt_ext O₁ O₂ (by linarith only [hsame.1]) (by linarith only [hsame.2])
    have hreq : r₁ = r₂ := by
      have h1 := hO₁ P (by simp)
      have h2 := hO₂ P (by simp)
      rw [← h1, ← h2, hOeq]
    apply hCircles_ne
    refine ⟨O₁, r₁, ?_⟩
    intro Z hZ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with h | h | h | h | h <;> rw [h]
    · exact hO₁ K (by simp)
    · exact hO₁ P (by simp)
    · exact hO₁ Q (by simp)
    · rw [hOeq, hreq]; exact hO₂ H (by simp)
    · rw [hOeq, hreq]; exact hO₂ M (by simp)
  have hT_ne_P : cx T ≠ c + l * (a - c) ∨ cy T ≠ l * h := by
    by_contra hsame
    push_neg at hsame
    exact hT.1 (hpt_ext T P (by rw [hcxP]; exact hsame.1) (by rw [hcyP]; exact hsame.2))
  -- Invoke the isolated real algebraic core!
  have hW_zero : cx T ^ 2 + cy T ^ 2 - xD * cx T - yD * cy T = 0 := by
    refine pb010_algebra_core a h c l m (cx X) (cy X) x₁ y₁ p₁ x₂ y₂ p₂ (cx T) (cy T)
      hc_ne hh_ne h2ac_ne hl_ne0 h1l_ne0 hm_ne0 hPBX hQCX hXOG k (by dsimp [k]; rw [hα_eq]) hk_ne_m
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hO₁_ne_O₂ hT_ne_P
    · have := hcirc₁ K (by simp); rwa [hcxK, hcyK] at this
    · have := hcirc₁ Q (by simp); rwa [hcxQ, hcyQ] at this
    · have := hcirc₁ P (by simp); rwa [hcxP, hcyP] at this
    · exact hcirc₁ T (by simp)
    · have := hcirc₂ H (by simp); rw [hcxH, hcyH] at this; linarith only [this]
    · have := hcirc₂ M (by simp); rw [hcxM, hcyM] at this; linarith only [this]
    · have := hcirc₂ P (by simp); rwa [hcxP, hcyP] at this
    · exact hcirc₂ T (by simp)
  change dist T Cω = rω
  apply eq_of_sq_eq_sq_of_nonneg dist_nonneg dist_nonneg
  rw [hdist_sq T Cω, hcxCω, hcyCω, hrω_sq]
  linarith only [hW_zero]
