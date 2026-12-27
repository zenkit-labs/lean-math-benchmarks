import Mathlib

/-
Let $\angle XYZ$ be an acute angle with $\angle XYZ \ne 60^\circ$, and let $A$ be a point inside $\angle XYZ$. Prove that there exists $D\ne A$ inside $\angle XYZ$ and $\theta\in (0,2\pi )$ satisfying the following condition:

For points $B$ and $C$ on the rays $\overrightarrow{YX}$ and $\overrightarrow{YZ}$ respectively, then
\[
\angle BAC = \angle XYZ \quad \implies \quad \angle BDC = \theta.
\]
-/

open EuclideanGeometry Real

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation degrees "ᵒ" => (degrees * π / 180)

-- Points involved in the problem are now of type `Point`
variable (X Y Z A : ℝ²)

/-- The set of points forming the ray $\overrightarrow{p₁ p₂}$. -/
def raySet (p₁ p₂ : ℝ²) : Set ℝ² :=
  { AffineMap.lineMap p₁ p₂ t | (t : ℝ) (_ : t ≥ 0) }

/-- A point `A` is in the interior of $\angle XYZ$ if it satisfies the angle addition property
and is not on the boundary. -/
def InsideAngle (A X Y Z : ℝ²) : Prop :=
  A ∉ raySet Y X ∧ A ∉ raySet Y Z ∧
  ∠ X Y A + ∠ A Y Z = ∠ X Y Z

section PBAdvanced005Proof

private noncomputable def rot90 (u : ℝ²) : ℝ² := !₂[-u 1, u 0]

private lemma inner_r2_p5 (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inner_u_rot90_p5 (u : ℝ²) : inner ℝ u (rot90 u) = 0 := by
  rw [inner_r2_p5]
  simp only [rot90, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma inner_rot90_self_p5 (u : ℝ²) (hu : inner ℝ u u = 1) :
    inner ℝ (rot90 u) (rot90 u) = 1 := by
  rw [inner_r2_p5] at hu ⊢
  simp only [rot90, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

private lemma decomp_onb_p5 (u w : ℝ²) (hu : inner ℝ u u = 1) :
    w = (inner ℝ w u) • u + (inner ℝ w (rot90 u)) • rot90 u := by
  rw [inner_r2_p5] at hu
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2_p5, rot90,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -(w 0) * hu
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r2_p5, rot90,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -(w 1) * hu

private lemma inner_lincomb_p5 {u v : ℝ²} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (x₁ • u + y₁ • v) (x₂ • u + y₂ • v) = x₁ * x₂ + y₁ * y₂ := by
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hu, hv, huv, hvu]
  ring

private lemma norm_sq_lincomb_p5 {u v : ℝ²} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) (x y : ℝ) :
    ‖x • u + y • v‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lincomb_p5 hu hv huv]
  ring

private lemma norm_lincomb_p5 {u v : ℝ²} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) (x y : ℝ) :
    ‖x • u + y • v‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_lincomb_p5 hu hv huv]

private lemma angle_eq_of_cos_eq {P O Q : ℝ²} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π)
    (hP : P ≠ O) (hQ : Q ≠ O)
    (hcos : inner ℝ (P - O) (Q - O) = ‖P - O‖ * ‖Q - O‖ * Real.cos θ) :
    ∠ P O Q = θ := by
  have h1 : 0 < ‖P - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hP)
  have h2 : 0 < ‖Q - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hQ)
  have hcos_eq : Real.cos (∠ P O Q) = Real.cos θ := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle, hcos]
    field_simp
  exact Real.strictAntiOn_cos.injOn
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨hθ0, hθπ⟩ hcos_eq

private lemma mem_raySet_of_angle_zero {Y X A : ℝ²} (hxy : X ≠ Y) (hay : A ≠ Y)
    (h0 : ∠ X Y A = 0) : A ∈ raySet Y X := by
  have h1 : 0 < ‖X - Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have h2 : 0 < ‖A - Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hay)
  have hcos : inner ℝ (X - Y) (A - Y) = ‖X - Y‖ * ‖A - Y‖ := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (X - Y) (A - Y)
    have ha : InnerProductGeometry.angle (X - Y) (A - Y) = 0 := h0
    rw [ha, Real.cos_zero, one_mul] at h
    exact h.symm
  set t : ℝ := ‖A - Y‖ / ‖X - Y‖
  have ht0 : 0 ≤ t := by positivity
  have hsq : ‖(A - Y) - t • (X - Y)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [real_inner_comm (X - Y) (A - Y), hcos]
    simp only [t]
    field_simp
    ring
  have hzero : (A - Y) - t • (X - Y) = 0 := by
    have : ‖(A - Y) - t • (X - Y)‖ = 0 := by nlinarith [norm_nonneg ((A - Y) - t • (X - Y))]
    exact norm_eq_zero.mp this
  refine ⟨t, ht0, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have hsub : A - Y = t • (X - Y) := sub_eq_zero.mp hzero
  rw [← hsub]
  abel

-- Pure polynomial/trig core lemma for PB-Advanced-005
private lemma angle_BDC_algebra
    {β γ rA b c : ℝ}
    (hβ0 : 0 < β) (hγ0 : 0 < γ) (hα_lt : β + γ < π / 2)
    (hrA : 0 < rA) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hBneA : (b - rA * Real.cos β) ^ 2 + (-rA * Real.sin β) ^ 2 > 0)
    (hCneA : (c * Real.cos (β + γ) - rA * Real.cos β) ^ 2 +
      (c * Real.sin (β + γ) - rA * Real.sin β) ^ 2 > 0)
    (hIA_eq : (b - rA * Real.cos β) * (c * Real.cos (β + γ) - rA * Real.cos β) +
      (-rA * Real.sin β) * (c * Real.sin (β + γ) - rA * Real.sin β) =
      Real.sqrt ((b - rA * Real.cos β) ^ 2 + (-rA * Real.sin β) ^ 2) *
      Real.sqrt ((c * Real.cos (β + γ) - rA * Real.cos β) ^ 2 +
        (c * Real.sin (β + γ) - rA * Real.sin β) ^ 2) * Real.cos (β + γ)) :
    let α := β + γ
    let rD := rA / (2 * Real.cos α)
    (b - rD * Real.cos γ) * (c * Real.cos α - rD * Real.cos γ) +
      (-rD * Real.sin γ) * (c * Real.sin α - rD * Real.sin γ) =
    Real.sqrt ((b - rD * Real.cos γ) ^ 2 + (-rD * Real.sin γ) ^ 2) *
      Real.sqrt ((c * Real.cos α - rD * Real.cos γ) ^ 2 +
        (c * Real.sin α - rD * Real.sin γ) ^ 2) * Real.cos (π - 2 * α) := by
  intro α rD
  have hα0 : 0 < α := by linarith
  have hβ_lt : β < π / 2 := by linarith
  have hγ_lt : γ < π / 2 := by linarith
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hcβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ_lt⟩
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith)
  have hcγ : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ_lt⟩
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have hs2α : 0 < Real.sin (2 * α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2cα : 2 * Real.cos α ≠ 0 := by linarith
  have hrD : 0 < rD := div_pos hrA (by linarith)
  have hrD_mul : 2 * Real.cos α * rD = rA := by
    simp only [rD]; field_simp
  -- Trig identities
  have hsb2 : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  have hsg2 : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
  have hsinα : Real.sin α = Real.sin β * Real.cos γ + Real.cos β * Real.sin γ := Real.sin_add β γ
  have hcosα : Real.cos α = Real.cos β * Real.cos γ - Real.sin β * Real.sin γ := Real.cos_add β γ
  have hsin2α : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
  have hcos2α : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
  have hsinα2 : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hsin2α2 : Real.sin (2 * α) ^ 2 + Real.cos (2 * α) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * α)
  -- Key trig helper identities for α = β + γ
  have hsinβ_eq : Real.sin α * Real.cos γ - Real.cos α * Real.sin γ = Real.sin β := by
    have h := Real.sin_sub α γ
    rw [show α - γ = β by simp [α]] at h
    exact h.symm
  have hsinγ_eq : Real.sin α * Real.cos β - Real.cos α * Real.sin β = Real.sin γ := by
    have h := Real.sin_sub α β
    rw [show α - β = γ by simp [α]] at h
    exact h.symm
  set sαβ := Real.sin α * Real.cos β + Real.cos α * Real.sin β
  set sαγ := Real.sin α * Real.cos γ + Real.cos α * Real.sin γ
  have hsαβ_eq : sαβ = 2 * Real.cos α * Real.sin β + Real.sin γ := by
    simp only [sαβ]; linear_combination hsinγ_eq
  have hsαγ_eq : sαγ = 2 * Real.cos α * Real.sin γ + Real.sin β := by
    simp only [sαγ]; linear_combination hsinβ_eq
  have htrig_b : -Real.sin α ^ 2 - Real.sin γ ^ 2 + Real.sin β ^ 2 =
      -2 * Real.sin α * Real.cos β * Real.sin γ := by
    linear_combination -(Real.sin α - Real.cos β * Real.sin γ + Real.sin β * Real.cos γ) * hsinα
      + Real.sin γ ^ 2 * hsb2 - Real.sin β ^ 2 * hsg2
  have htrig_g : -Real.sin α ^ 2 - Real.sin β ^ 2 + Real.sin γ ^ 2 =
      -2 * Real.sin α * Real.sin β * Real.cos γ := by
    linear_combination -(Real.sin α - Real.sin β * Real.cos γ + Real.cos β * Real.sin γ) * hsinα
      + Real.sin β ^ 2 * hsg2 - Real.sin γ ^ 2 * hsb2
  -- Inner product and determinant at A
  set x1 := b - rA * Real.cos β
  set y1 := -rA * Real.sin β
  set x2 := c * Real.cos α - rA * Real.cos β
  set y2 := c * Real.sin α - rA * Real.sin β
  set IA := x1 * x2 + y1 * y2
  set DA := x1 * y2 - y1 * x2
  have hIA_form : IA = b * c * Real.cos α - b * rA * Real.cos β - c * rA * Real.cos γ + rA ^ 2 := by
    simp only [IA, x1, y1, x2, y2]
    linear_combination rA ^ 2 * hsb2 - c * rA * Real.cos γ * hsb2
      - c * rA * Real.cos β * hcosα - c * rA * Real.sin β * hsinα
  have hDA_form : DA = b * c * Real.sin α - b * rA * Real.sin β - c * rA * Real.sin γ := by
    simp only [DA, x1, y1, x2, y2]
    linear_combination -c * rA * Real.sin γ * hsb2
      - c * rA * Real.cos β * hsinα + c * rA * Real.sin β * hcosα
  have hIA_pos : 0 < IA := by
    rw [hIA_eq]
    have hs1 : 0 < Real.sqrt (x1 ^ 2 + y1 ^ 2) := Real.sqrt_pos.mpr hBneA
    have hs2 : 0 < Real.sqrt (x2 ^ 2 + y2 ^ 2) := Real.sqrt_pos.mpr hCneA
    positivity
  have hLag_A : IA ^ 2 + DA ^ 2 = (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) := by
    simp only [IA, DA]; ring
  have hIA_sq : IA ^ 2 = (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) * Real.cos α ^ 2 := by
    have h := congr_arg (· ^ 2) hIA_eq
    dsimp only at h
    rw [mul_pow, mul_pow, Real.sq_sqrt hBneA.le, Real.sq_sqrt hCneA.le] at h
    exact h
  have hDA_sq : DA ^ 2 = (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) * Real.sin α ^ 2 := by
    linear_combination hLag_A - hIA_sq - (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) * hsinα2
  have hlin_sq : (Real.sin α * IA - Real.cos α * DA) * (Real.sin α * IA + Real.cos α * DA) = 0 := by
    linear_combination Real.sin α ^ 2 * hIA_sq - Real.cos α ^ 2 * hDA_sq
  have hdiff_A : Real.sin α * IA - Real.cos α * DA =
      rA * (rA * Real.sin α - b * Real.sin γ - c * Real.sin β) := by
    rw [hIA_form, hDA_form]
    linear_combination -b * rA * hsinγ_eq - c * rA * hsinβ_eq
  -- Rule out sin α * IA = cos α * DA
  have hsign_A : Real.sin α * IA + Real.cos α * DA = 0 := by
    rcases mul_eq_zero.mp hlin_sq with hbad | hgood
    · exfalso
      have hsum_bc : rA * Real.sin α = b * Real.sin γ + c * Real.sin β := by
        rw [hdiff_A] at hbad
        have := (mul_eq_zero.mp hbad).resolve_left hrA.ne'
        linarith
      have hDA_pos : 0 < DA := by
        have : Real.cos α * DA = Real.sin α * IA := by linarith only [hbad]
        nlinarith only [this, hsα, hcα, hIA_pos]
      have hcβ_lt1 : Real.cos β < 1 := by
        have := Real.strictAntiOn_cos ⟨le_refl 0, by linarith only [pi_pos]⟩
          ⟨hβ0.le, by linarith only [hβ_lt, pi_pos]⟩ hβ0
        rwa [Real.cos_zero] at this
      have hcγ_lt1 : Real.cos γ < 1 := by
        have := Real.strictAntiOn_cos ⟨le_refl 0, by linarith only [pi_pos]⟩
          ⟨hγ0.le, by linarith only [hγ_lt, pi_pos]⟩ hγ0
        rwa [Real.cos_zero] at this
      have hsα_lt : Real.sin α < Real.sin β + Real.sin γ := by
        nlinarith only [hsinα, hsβ, hsγ, hcβ_lt1, hcγ_lt1]
      have hsα_sq_lt : Real.sin α ^ 2 < (Real.sin β + Real.sin γ) ^ 2 := by
        nlinarith only [hsα, hsβ, hsγ, hsα_lt]
      have hsinDA : Real.sin α * DA =
          b * c * (Real.sin α ^ 2 - (Real.sin β + Real.sin γ) ^ 2) -
            (b - c) ^ 2 * Real.sin β * Real.sin γ := by
        rw [hDA_form]
        linear_combination -(b * Real.sin β + c * Real.sin γ) * hsum_bc
      have hbc_ne : 0 < b ∨ 0 < c := by
        by_contra hnot
        push_neg at hnot
        have hb0 : b = 0 := le_antisymm hnot.1 hb
        have hc0 : c = 0 := le_antisymm hnot.2 hc
        rw [hb0, hc0] at hsum_bc
        nlinarith only [hsum_bc, hrA, hsα]
      have hsinDA_neg : Real.sin α * DA < 0 := by
        rw [hsinDA]
        rcases hbc_ne with hb_pos | hc_pos
        · rcases eq_or_lt_of_le hc with rfl | hc_pos
          · have : 0 < b ^ 2 * Real.sin β * Real.sin γ := by positivity
            nlinarith only [this]
          · have h1 : b * c * (Real.sin α ^ 2 - (Real.sin β + Real.sin γ) ^ 2) < 0 := by
              nlinarith only [mul_pos hb_pos hc_pos, hsα_sq_lt]
            have h2 : 0 ≤ (b - c) ^ 2 * Real.sin β * Real.sin γ := by positivity
            linarith only [h1, h2]
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have : 0 < c ^ 2 * Real.sin β * Real.sin γ := by positivity
            nlinarith only [this]
          · have h1 : b * c * (Real.sin α ^ 2 - (Real.sin β + Real.sin γ) ^ 2) < 0 := by
              nlinarith only [mul_pos hb_pos hc_pos, hsα_sq_lt]
            have h2 : 0 ≤ (b - c) ^ 2 * Real.sin β * Real.sin γ := by positivity
            linarith only [h1, h2]
      nlinarith only [hsinDA_neg, hsα, hDA_pos]
    · exact hgood
  -- Deduce RA > 0 and bilinear relation c * Q = rA * P
  have hRA_pos : 0 < rA * Real.sin α - b * Real.sin γ - c * Real.sin β := by
    have h2 : rA * (rA * Real.sin α - b * Real.sin γ - c * Real.sin β) = 2 * Real.sin α * IA := by
      linear_combination -hdiff_A - hsign_A
    nlinarith only [h2, hrA, mul_pos hsα hIA_pos]
  have hbilin : b * c * Real.sin (2 * α) - b * rA * sαβ - c * rA * sαγ + rA ^ 2 * Real.sin α = 0 := by
    rw [hIA_form, hDA_form] at hsign_A
    simp only [sαβ, sαγ]
    linear_combination hsign_A + b * c * hsin2α
  set Q := rA * sαγ - b * Real.sin (2 * α)
  set P := rA * Real.sin α - b * sαβ
  have hcQ : c * Q = rA * P := by
    simp only [Q, P]; linear_combination -hbilin
  -- Identity 1: Q * (rA * sin α - b * sin γ - c * sin β) = sin (2 * α) * sin γ * (x1^2 + y1^2)
  have hId1 : Q * (rA * Real.sin α - b * Real.sin γ - c * Real.sin β) =
      Real.sin (2 * α) * Real.sin γ * (x1 ^ 2 + y1 ^ 2) := by
    have h1 : Q * (rA * Real.sin α - b * Real.sin γ - c * Real.sin β) =
        Q * (rA * Real.sin α - b * Real.sin γ) - rA * P * Real.sin β := by
      linear_combination -Real.sin β * hcQ
    rw [h1]
    simp only [Q, P, x1, y1]
    linear_combination
      (rA ^ 2 * Real.sin α - rA * b * Real.sin γ) * hsαγ_eq
      + rA * b * Real.sin β * hsαβ_eq
      + (-rA * b * Real.sin α - rA ^ 2 * Real.sin γ + 2 * b * rA * Real.cos β * Real.sin γ) * hsin2α
      + 2 * Real.cos α * rA * b * htrig_b
      - Real.sin (2 * α) * Real.sin γ * rA ^ 2 * hsb2
  have hQ_pos : 0 < Q := by
    have hrhs_pos : 0 < Real.sin (2 * α) * Real.sin γ * (x1 ^ 2 + y1 ^ 2) := by positivity
    nlinarith only [hId1, hRA_pos, hrhs_pos]
  -- Identity 2: Q * (rA * sin α - 2 * cos α * (b * sin β + c * sin γ))
  --           = sin α * sin β * ((2 * cos α * b - rA * cos γ)^2 + (rA * sin γ)^2)
  have hId2 : Q * (rA * Real.sin α - 2 * Real.cos α * (b * Real.sin β + c * Real.sin γ)) =
      Real.sin α * Real.sin β * ((2 * Real.cos α * b - rA * Real.cos γ) ^ 2 + (rA * Real.sin γ) ^ 2) := by
    have h1 : Q * (rA * Real.sin α - 2 * Real.cos α * (b * Real.sin β + c * Real.sin γ)) =
        Q * (rA * Real.sin α - 2 * Real.cos α * b * Real.sin β) - 2 * Real.cos α * rA * P * Real.sin γ := by
      linear_combination -2 * Real.cos α * Real.sin γ * hcQ
    rw [h1]
    simp only [Q, P]
    linear_combination
      (rA ^ 2 * Real.sin α - 2 * Real.cos α * b * rA * Real.sin β) * hsαγ_eq
      + 2 * Real.cos α * rA * b * Real.sin γ * hsαβ_eq
      + (2 * Real.cos α * b ^ 2 * Real.sin β - b * rA * Real.sin α) * hsin2α
      + 2 * Real.cos α * rA * b * htrig_g
      - Real.sin α * Real.sin β * rA ^ 2 * hsg2
  have hRD_pos : 0 < rA * Real.sin α - 2 * Real.cos α * (b * Real.sin β + c * Real.sin γ) := by
    have hrhs_pos : 0 < Real.sin α * Real.sin β *
        ((2 * Real.cos α * b - rA * Real.cos γ) ^ 2 + (rA * Real.sin γ) ^ 2) := by
      have hsq : 0 < (2 * Real.cos α * b - rA * Real.cos γ) ^ 2 + (rA * Real.sin γ) ^ 2 := by
        have : 0 < (rA * Real.sin γ) ^ 2 := by positivity
        nlinarith only [this, sq_nonneg (2 * Real.cos α * b - rA * Real.cos γ)]
      positivity
    nlinarith only [hId2, hQ_pos, hrhs_pos]
  -- Now evaluate inner product ID and determinant DD at D
  set u1 := b - rD * Real.cos γ
  set v1 := -rD * Real.sin γ
  set u2 := c * Real.cos α - rD * Real.cos γ
  set v2 := c * Real.sin α - rD * Real.sin γ
  set ID := u1 * u2 + v1 * v2
  set DD := u1 * v2 - v1 * u2
  have hID_form : ID = b * c * Real.cos α - b * rD * Real.cos γ - c * rD * Real.cos β + rD ^ 2 := by
    simp only [ID, u1, v1, u2, v2]
    linear_combination rD ^ 2 * hsg2 - c * rD * Real.cos β * hsg2
      - c * rD * Real.cos γ * hcosα - c * rD * Real.sin γ * hsinα
  have hDD_form : DD = b * c * Real.sin α - b * rD * Real.sin γ - c * rD * Real.sin β := by
    simp only [DD, u1, v1, u2, v2]
    linear_combination -c * rD * Real.sin β * hsg2
      - c * rD * Real.cos γ * hsinα + c * rD * Real.sin γ * hcosα
  -- Show 2 * cos α * DD < 0, hence DD < 0
  have hDD_neg : DD < 0 := by
    have h2DD : 2 * Real.cos α * DD =
        rA * (2 * Real.cos α * (b * Real.sin β + c * Real.sin γ) - rA * Real.sin α) := by
      rw [hDD_form]
      linear_combination hbilin - b * c * hsin2α
        + (-b * Real.sin γ - c * Real.sin β) * hrD_mul
        + b * rA * hsαβ_eq + c * rA * hsαγ_eq
    nlinarith only [h2DD, hcα, mul_pos hrA hRD_pos]
  -- Show sin (2*α) * ID = cos (2*α) * DD
  have hID_DD : Real.sin (2 * α) * ID - Real.cos (2 * α) * DD = 0 := by
    have hsin2α_sub_g : Real.sin (2 * α) * Real.cos γ - Real.cos (2 * α) * Real.sin γ = sαβ := by
      have h1 : Real.sin (2 * α - γ) = Real.sin (2 * α) * Real.cos γ - Real.cos (2 * α) * Real.sin γ :=
        Real.sin_sub (2 * α) γ
      have h2 : Real.sin (α + β) = sαβ := Real.sin_add α β
      rw [show 2 * α - γ = α + β by simp [α]; ring] at h1
      linarith
    have hsin2α_sub_b : Real.sin (2 * α) * Real.cos β - Real.cos (2 * α) * Real.sin β = sαγ := by
      have h1 : Real.sin (2 * α - β) = Real.sin (2 * α) * Real.cos β - Real.cos (2 * α) * Real.sin β :=
        Real.sin_sub (2 * α) β
      have h2 : Real.sin (α + γ) = sαγ := Real.sin_add α γ
      rw [show 2 * α - β = α + γ by simp [α]; ring] at h1
      linarith
    have h2c : 2 * Real.cos α * (Real.sin (2 * α) * ID - Real.cos (2 * α) * DD) = 0 := by
      rw [hID_form, hDD_form]
      have hsc : Real.sin (2 * α) * Real.cos α - Real.cos (2 * α) * Real.sin α = Real.sin α := by
        linear_combination Real.cos α * hsin2α - Real.sin α * hcos2α
      have h4rD : 2 * Real.cos α * Real.sin (2 * α) * rD ^ 2 = rA ^ 2 * Real.sin α := by
        linear_combination 2 * Real.cos α * rD ^ 2 * hsin2α
          + Real.sin α * (2 * Real.cos α * rD + rA) * hrD_mul
      linear_combination hbilin + 2 * Real.cos α * b * c * hsc - b * c * hsin2α
        + (-b * (Real.sin (2 * α) * Real.cos γ - Real.cos (2 * α) * Real.sin γ)
           - c * (Real.sin (2 * α) * Real.cos β - Real.cos (2 * α) * Real.sin β)) * hrD_mul
        - b * rA * hsin2α_sub_g - c * rA * hsin2α_sub_b + h4rD
    exact (mul_eq_zero.mp h2c).resolve_left h2cα
  -- Conclude ID = sqrt(u1^2+v1^2) * sqrt(u2^2+v2^2) * cos(π - 2*α)
  set R := -DD / Real.sin (2 * α)
  have hR_pos : 0 < R := div_pos (by linarith) hs2α
  have hDD_R : DD = -R * Real.sin (2 * α) := by
    simp only [R]; field_simp
  have hID_R : ID = -R * Real.cos (2 * α) := by
    have h1 : Real.sin (2 * α) * ID = Real.sin (2 * α) * (-R * Real.cos (2 * α)) := by
      linear_combination hID_DD + Real.cos (2 * α) * hDD_R
    exact mul_left_cancel₀ hs2α.ne' h1
  have hLag_D : ID ^ 2 + DD ^ 2 = (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) := by
    simp only [ID, DD]; ring
  have hR_sq : R ^ 2 = (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) := by
    rw [hID_R, hDD_R] at hLag_D
    linear_combination hLag_D - R ^ 2 * hsin2α2
  have hsq1 : 0 ≤ u1 ^ 2 + v1 ^ 2 := by positivity
  have hsq2 : 0 ≤ u2 ^ 2 + v2 ^ 2 := by positivity
  have hR_eq : R = Real.sqrt (u1 ^ 2 + v1 ^ 2) * Real.sqrt (u2 ^ 2 + v2 ^ 2) := by
    have hsq_eq : R ^ 2 = (Real.sqrt (u1 ^ 2 + v1 ^ 2) * Real.sqrt (u2 ^ 2 + v2 ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsq1, Real.sq_sqrt hsq2, hR_sq]
    have hnonneg : 0 ≤ Real.sqrt (u1 ^ 2 + v1 ^ 2) * Real.sqrt (u2 ^ 2 + v2 ^ 2) := by positivity
    nlinarith only [hsq_eq, hR_pos, hnonneg,
      sq_nonneg (R - Real.sqrt (u1 ^ 2 + v1 ^ 2) * Real.sqrt (u2 ^ 2 + v2 ^ 2))]
  rw [Real.cos_pi_sub]
  change ID = Real.sqrt (u1 ^ 2 + v1 ^ 2) * Real.sqrt (u2 ^ 2 + v2 ^ 2) * (-Real.cos (2 * α))
  rw [hID_R, hR_eq]
  ring

end PBAdvanced005Proof

/--
The formal statement of the geometric problem (PB-Advanced-005).
-/
theorem PBAdvanced005
    (hxy : X ≠ Y) (hzy : Z ≠ Y)
    (h_acute : ∠ X Y Z < 90ᵒ)
    (h_not_60 : ∠ X Y Z ≠ 60ᵒ)
    (hA_interior : InsideAngle A X Y Z) :
    ∃ D : ℝ², D ≠ A ∧ InsideAngle D X Y Z ∧
    ∃ θ : ℝ, 0 < θ ∧ θ < 2 * π ∧
    ∀ B C : ℝ²,
      (B ∈ raySet Y X) →
      (C ∈ raySet Y Z) →
      (∠ B A C = ∠ X Y Z) →
      (∠ B D C = θ) := by
  obtain ⟨hAnX, hAnZ, hsum⟩ := hA_interior
  have hay : A ≠ Y := by
    intro h
    apply hAnX
    exact ⟨0, le_refl 0, by simp [h]⟩
  set α := ∠ X Y Z
  set β := ∠ X Y A
  set γ := ∠ A Y Z
  have hα_lt : α < π / 2 := by
    have : 90ᵒ = π / 2 := by ring
    linarith [h_acute]
  have hα_ne60 : α ≠ π / 3 := by
    have : 60ᵒ = π / 3 := by ring
    intro h; exact h_not_60 (by linarith)
  have hβ_nonneg : 0 ≤ β := InnerProductGeometry.angle_nonneg _ _
  have hγ_nonneg : 0 ≤ γ := InnerProductGeometry.angle_nonneg _ _
  have hβ_pos : 0 < β := by
    rcases eq_or_lt_of_le hβ_nonneg with h0 | hpos
    · exfalso; exact hAnX (mem_raySet_of_angle_zero hxy hay h0.symm)
    · exact hpos
  have hγ_pos : 0 < γ := by
    rcases eq_or_lt_of_le hγ_nonneg with h0 | hpos
    · exfalso
      have h0' : ∠ Z Y A = 0 := by rw [EuclideanGeometry.angle_comm]; exact h0.symm
      exact hAnZ (mem_raySet_of_angle_zero hzy hay h0')
    · exact hpos
  have hα_pos : 0 < α := by linarith
  have hα_eq : α = β + γ := hsum.symm
  have hβ_lt : β < π / 2 := by linarith
  have hγ_lt : γ < π / 2 := by linarith
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith)
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos (by linarith)
  -- Build orthonormal frame (u, v) at Y with X - Y along +u and Z - Y in upper half-plane (v ≥ 0)
  have hnx : 0 < ‖X - Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnz : 0 < ‖Z - Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have hna : 0 < ‖A - Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hay)
  set u : ℝ² := ‖X - Y‖⁻¹ • (X - Y)
  have hu : inner ℝ u u = 1 := by
    simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp
  set v₀ : ℝ² := rot90 u
  set v : ℝ² := if 0 ≤ inner ℝ (Z - Y) v₀ then v₀ else -v₀
  have hv : inner ℝ v v = 1 := by
    simp only [v]
    split_ifs
    · exact inner_rot90_self_p5 u hu
    · rw [inner_neg_left, inner_neg_right, neg_neg]; exact inner_rot90_self_p5 u hu
  have huv : inner ℝ u v = 0 := by
    simp only [v]
    split_ifs
    · exact inner_u_rot90_p5 u
    · rw [inner_neg_right, inner_u_rot90_p5 u, neg_zero]
  have hdecomp : ∀ w : ℝ², w = (inner ℝ w u) • u + (inner ℝ w v) • v := by
    intro w
    have h0 := decomp_onb_p5 u w hu
    simp only [v]
    split_ifs
    · exact h0
    · rw [inner_neg_right, neg_smul, smul_neg, neg_neg]; exact h0
  have hZv_nonneg : 0 ≤ inner ℝ (Z - Y) v := by
    simp only [v]
    split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  -- Coordinates of X - Y, Z - Y, A - Y in (u, v)
  have hXY : X - Y = ‖X - Y‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  have hZu : inner ℝ (Z - Y) u = ‖Z - Y‖ * Real.cos α := by
    have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (X - Y) (Z - Y)
    have hα_def : InnerProductGeometry.angle (X - Y) (Z - Y) = α := rfl
    rw [hα_def] at hcos
    simp only [u, inner_smul_right]
    rw [real_inner_comm (X - Y) (Z - Y), ← hcos]
    field_simp
  have hZv : inner ℝ (Z - Y) v = ‖Z - Y‖ * Real.sin α := by
    have hnorm : ‖Z - Y‖ ^ 2 = (inner ℝ (Z - Y) u) ^ 2 + (inner ℝ (Z - Y) v) ^ 2 := by
      have hd := hdecomp (Z - Y)
      conv_lhs => rw [hd]
      exact norm_sq_lincomb_p5 hu hv huv _ _
    have hsq : (inner ℝ (Z - Y) v) ^ 2 = (‖Z - Y‖ * Real.sin α) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      rw [hZu] at hnorm
      linear_combination -hnorm - ‖Z - Y‖ ^ 2 * hsc
    have hrhs_nn : 0 ≤ ‖Z - Y‖ * Real.sin α := by positivity
    nlinarith only [hsq, hZv_nonneg, hrhs_nn, sq_nonneg (inner ℝ (Z - Y) v - ‖Z - Y‖ * Real.sin α)]
  have hZY : Z - Y = (‖Z - Y‖ * Real.cos α) • u + (‖Z - Y‖ * Real.sin α) • v := by
    conv_lhs => rw [hdecomp (Z - Y)]
    rw [hZu, hZv]
  set rA := ‖A - Y‖
  have hAu : inner ℝ (A - Y) u = rA * Real.cos β := by
    have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (X - Y) (A - Y)
    have hβ_def : InnerProductGeometry.angle (X - Y) (A - Y) = β := rfl
    rw [hβ_def] at hcos
    simp only [u, inner_smul_right]
    rw [real_inner_comm (X - Y) (A - Y), ← hcos]
    simp only [rA]
    field_simp
  have hAv : inner ℝ (A - Y) v = rA * Real.sin β := by
    have hnorm : rA ^ 2 = (inner ℝ (A - Y) u) ^ 2 + (inner ℝ (A - Y) v) ^ 2 := by
      have hd := hdecomp (A - Y)
      conv_lhs => rw [show rA = ‖A - Y‖ from rfl, hd]
      exact norm_sq_lincomb_p5 hu hv huv _ _
    have hsq : (inner ℝ (A - Y) v - rA * Real.sin β) * (inner ℝ (A - Y) v + rA * Real.sin β) = 0 := by
      have hsc := Real.sin_sq_add_cos_sq β
      rw [hAu] at hnorm
      linear_combination -hnorm - rA ^ 2 * hsc
    rcases mul_eq_zero.mp hsq with hpos | hneg
    · linarith only [hpos]
    · exfalso
      have hAv_neg : inner ℝ (A - Y) v = -(rA * Real.sin β) := by linarith only [hneg]
      have hAZ_in : inner ℝ (A - Y) (Z - Y) = rA * ‖Z - Y‖ * Real.cos (α + β) := by
        have hdA := hdecomp (A - Y)
        rw [hAu, hAv_neg] at hdA
        conv_lhs => rw [hdA, hZY]
        rw [inner_lincomb_p5 hu hv huv, Real.cos_add]
        ring
      have hAZ_cos : inner ℝ (A - Y) (Z - Y) = rA * ‖Z - Y‖ * Real.cos γ := by
        have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - Y) (Z - Y)
        have hγ_def : InnerProductGeometry.angle (A - Y) (Z - Y) = γ := rfl
        rw [hγ_def] at hcos
        linarith only [hcos]
      have hcos_eq : Real.cos γ = Real.cos (α + β) := by
        have hpos_m : 0 < rA * ‖Z - Y‖ := by positivity
        nlinarith only [hAZ_in, hAZ_cos, hpos_m]
      have heq := Real.strictAntiOn_cos.injOn
        ⟨hγ_pos.le, by linarith only [hγ_lt, pi_pos]⟩
        ⟨by linarith only [hα_pos, hβ_pos], by linarith only [hα_lt, hβ_lt]⟩ hcos_eq
      linarith only [heq, hα_eq, hβ_pos]
  have hAY : A - Y = (rA * Real.cos β) • u + (rA * Real.sin β) • v := by
    conv_lhs => rw [hdecomp (A - Y)]
    rw [hAu, hAv]
  -- Define D and θ
  set rD := rA / (2 * Real.cos α)
  have hrD : 0 < rD := div_pos hna (by linarith)
  set D : ℝ² := Y + (rD * Real.cos γ) • u + (rD * Real.sin γ) • v
  have hDY : D - Y = (rD * Real.cos γ) • u + (rD * Real.sin γ) • v := by
    simp only [D]; abel
  have hDnorm : ‖D - Y‖ = rD := by
    rw [hDY, norm_lincomb_p5 hu hv huv]
    have h1 : (rD * Real.cos γ) ^ 2 + (rD * Real.sin γ) ^ 2 = rD ^ 2 := by
      linear_combination rD ^ 2 * Real.sin_sq_add_cos_sq γ
    rw [h1, Real.sqrt_sq hrD.le]
  have hDneY : D ≠ Y := by
    intro h; rw [h, sub_self, norm_zero] at hDnorm; linarith
  -- Prove D ≠ A (via norms: 2 * cos α ≠ 1)
  have hDneA : D ≠ A := by
    intro h
    have hnorm_eq : rD = rA := by rw [← hDnorm, h]
    have h2c1 : 2 * Real.cos α = 1 := by
      have : rA / (2 * Real.cos α) = rA := hnorm_eq
      have h2ne : 2 * Real.cos α ≠ 0 := by linarith only [hcα]
      rw [div_eq_iff h2ne] at this
      nlinarith only [this, hna]
    have hcos_eq : Real.cos α = Real.cos (π / 3) := by
      rw [Real.cos_pi_div_three]; linarith only [h2c1]
    have heq := Real.strictAntiOn_cos.injOn
      ⟨hα_pos.le, by linarith only [hα_lt, pi_pos]⟩
      ⟨by positivity, by linarith only [pi_pos]⟩ hcos_eq
    exact hα_ne60 heq
  -- Prove InsideAngle D X Y Z
  have hDnX : D ∉ raySet Y X := by
    rintro ⟨t, ht0, hDt⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hDt
    have hsub : D - Y = (t * ‖X - Y‖) • u := by
      conv_lhs => rw [← hDt, add_sub_cancel_right, hXY]
      rw [smul_smul]
    have hin : inner ℝ (D - Y) v = 0 := by
      rw [hsub, inner_smul_left, RCLike.conj_to_real, huv, mul_zero]
    have hin2 : inner ℝ (D - Y) v = rD * Real.sin γ := by
      rw [hDY]
      have := inner_lincomb_p5 hu hv huv (rD * Real.cos γ) (rD * Real.sin γ) 0 1
      simpa using this
    linarith only [hin, hin2, mul_pos hrD hsγ]
  have hDnZ : D ∉ raySet Y Z := by
    rintro ⟨t, ht0, hDt⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hDt
    have hsub : D - Y = (t * ‖Z - Y‖ * Real.cos α) • u + (t * ‖Z - Y‖ * Real.sin α) • v := by
      conv_lhs => rw [← hDt, add_sub_cancel_right, hZY]
      module
    have hin1 : inner ℝ (D - Y) ((-Real.sin α) • u + (Real.cos α) • v) = 0 := by
      rw [hsub, inner_lincomb_p5 hu hv huv]
      ring
    have hin2 : inner ℝ (D - Y) ((-Real.sin α) • u + (Real.cos α) • v) = -rD * Real.sin β := by
      rw [hDY, inner_lincomb_p5 hu hv huv]
      have hsub_s := Real.sin_sub α γ
      rw [show α - γ = β by linarith only [hα_eq]] at hsub_s
      linear_combination rD * hsub_s
    linarith only [hin1, hin2, mul_pos hrD hsβ]
  have hXYD : ∠ X Y D = γ := by
    refine angle_eq_of_cos_eq hγ_pos.le (by linarith only [hγ_lt, pi_pos]) hxy hDneY ?_
    conv_lhs => rw [hXY, hDY]
    rw [hDnorm]
    have h1 : inner ℝ (‖X - Y‖ • u) ((rD * Real.cos γ) • u + (rD * Real.sin γ) • v) =
        ‖X - Y‖ * (rD * Real.cos γ) := by
      have := inner_lincomb_p5 hu hv huv ‖X - Y‖ 0 (rD * Real.cos γ) (rD * Real.sin γ)
      simpa using this
    rw [h1, mul_assoc]
  have hDYZ : ∠ D Y Z = β := by
    refine angle_eq_of_cos_eq hβ_pos.le (by linarith only [hβ_lt, pi_pos]) hDneY hzy ?_
    conv_lhs => rw [hDY, hZY]
    rw [hDnorm]
    rw [inner_lincomb_p5 hu hv huv]
    have hsub_c := Real.cos_sub α γ
    rw [show α - γ = β by linarith only [hα_eq]] at hsub_c
    linear_combination -rD * ‖Z - Y‖ * hsub_c
  have hD_inside : InsideAngle D X Y Z := ⟨hDnX, hDnZ, by linarith only [hXYD, hDYZ, hα_eq]⟩
  -- Return D and θ = π - 2 * α
  refine ⟨D, hDneA, hD_inside, π - 2 * α, by linarith only [hα_lt], by linarith only [hα_pos, pi_pos], ?_⟩
  intro B C hB_ray hC_ray hBAC
  obtain ⟨tB, htB0, hBt⟩ := hB_ray
  obtain ⟨tC, htC0, hCt⟩ := hC_ray
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hBt hCt
  set b := tB * ‖X - Y‖
  set c := tC * ‖Z - Y‖
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have hBY : B - Y = b • u := by
    conv_lhs => rw [← hBt, add_sub_cancel_right, hXY]
    rw [smul_smul]
  have hCY : C - Y = (c * Real.cos α) • u + (c * Real.sin α) • v := by
    conv_lhs => rw [← hCt, add_sub_cancel_right, hZY]
    simp only [c]
    module
  have hBA : B - A = (b - rA * Real.cos β) • u + (-rA * Real.sin β) • v := by
    have h : B - A = (B - Y) - (A - Y) := by abel
    rw [h, hBY, hAY]; module
  have hCA : C - A = (c * Real.cos α - rA * Real.cos β) • u + (c * Real.sin α - rA * Real.sin β) • v := by
    have h : C - A = (C - Y) - (A - Y) := by abel
    rw [h, hCY, hAY]; module
  have hBD : B - D = (b - rD * Real.cos γ) • u + (-rD * Real.sin γ) • v := by
    have h : B - D = (B - Y) - (D - Y) := by abel
    rw [h, hBY, hDY]; module
  have hCD : C - D = (c * Real.cos α - rD * Real.cos γ) • u + (c * Real.sin α - rD * Real.sin γ) • v := by
    have h : C - D = (C - Y) - (D - Y) := by abel
    rw [h, hCY, hDY]; module
  have hBneA : B ≠ A := fun h => hAnX ⟨tB, htB0, by rw [← h, ← hBt]; simp [AffineMap.lineMap_apply]⟩
  have hCneA : C ≠ A := fun h => hAnZ ⟨tC, htC0, by rw [← h, ← hCt]; simp [AffineMap.lineMap_apply]⟩
  have hBneD : B ≠ D := fun h => hDnX ⟨tB, htB0, by rw [← h, ← hBt]; simp [AffineMap.lineMap_apply]⟩
  have hCneD : C ≠ D := fun h => hDnZ ⟨tC, htC0, by rw [← h, ← hCt]; simp [AffineMap.lineMap_apply]⟩
  have hBA_pos : (b - rA * Real.cos β) ^ 2 + (-rA * Real.sin β) ^ 2 > 0 := by
    rw [← norm_sq_lincomb_p5 hu hv huv, ← hBA]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBneA))
  have hCA_pos : (c * Real.cos α - rA * Real.cos β) ^ 2 + (c * Real.sin α - rA * Real.sin β) ^ 2 > 0 := by
    rw [← norm_sq_lincomb_p5 hu hv huv, ← hCA]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hCneA))
  have hIA_eq : (b - rA * Real.cos β) * (c * Real.cos α - rA * Real.cos β) +
      (-rA * Real.sin β) * (c * Real.sin α - rA * Real.sin β) =
      Real.sqrt ((b - rA * Real.cos β) ^ 2 + (-rA * Real.sin β) ^ 2) *
      Real.sqrt ((c * Real.cos α - rA * Real.cos β) ^ 2 + (c * Real.sin α - rA * Real.sin β) ^ 2) *
      Real.cos α := by
    have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (B - A) (C - A)
    have hBAC' : InnerProductGeometry.angle (B - A) (C - A) = α := hBAC
    rw [hBAC', hBA, hCA, inner_lincomb_p5 hu hv huv, norm_lincomb_p5 hu hv huv,
      norm_lincomb_p5 hu hv huv] at hcos
    linarith
  have halg := angle_BDC_algebra hβ_pos hγ_pos (by linarith) hna hb hc
    hBA_pos (by rwa [← hα_eq]) (by rwa [← hα_eq])
  rw [← hα_eq] at halg
  refine angle_eq_of_cos_eq (by linarith) (by linarith) hBneD hCneD ?_
  rw [hBD, hCD, inner_lincomb_p5 hu hv huv, norm_lincomb_p5 hu hv huv, norm_lincomb_p5 hu hv huv]
  exact halg
