import Mathlib

/-
Let $\triangle ABC$ be an inscribed triangle in $(O)$ and circumscribed
around $(I)$. The incircle $(I)$ touches $BC,CA,AB$ at $D,E,F$,
respectively. Construct the circle $(W_{a})$ passing through $B,C$
and tangent to $(I)$ at $X$, and let $D'$ be the reflection of
$D$ across $AI$. Define $Y,Z,E',F'$ similarly. Prove that the lines
$D'X,E'Y,F'Z$ are concurrent on the line $OI$.
-/
open Real Affine Simplex EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

-- We start by defining the auxiliary construction.
-- Given points A, B, C, we define a predicate that a given line
-- was constructed as the line `D'X`.
def isLineDX (A B C : ℝ²) (dx : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ (tri : AffineIndependent ℝ ![A, B, C]) (W : Sphere ℝ²) (X : ℝ²),
  B ∈ W ∧ C ∈ W ∧
  let I := incenter ⟨![A, B, C], tri⟩
  let D := touchpoint ⟨![A, B, C], tri⟩ ∅ 0
  (insphere ⟨![A, B, C], tri⟩).IsIntTangentAt W X ∧
  let D' := reflection (affineSpan ℝ {A, I}) D
  dx = affineSpan ℝ {D', X}

section PBBasic026Proof

private noncomputable def toC (v : ℝ²) : ℂ := ⟨v 0, v 1⟩
private noncomputable def ofC (z : ℂ) : ℝ² := !₂[z.re, z.im]

private lemma toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC, ofC]

private lemma ofC_toC (v : ℝ²) : ofC (toC v) = v := by
  ext i
  fin_cases i <;> simp [toC, ofC]

private lemma toC_injective : Function.Injective toC := by
  intro u v h
  rw [← ofC_toC u, ← ofC_toC v, h]

private lemma toC_add (u v : ℝ²) : toC (u + v) = toC u + toC v := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub (u v : ℝ²) : toC (u - v) = toC u - toC v := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (t : ℝ) (u : ℝ²) : toC (t • u) = (t : ℂ) * toC u := by
  apply Complex.ext <;> simp [toC]

private lemma inner_r2_eq (u v : ℝ²) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inner_eq_re_mul_conj (u v : ℝ²) :
    inner ℝ u v = (toC u * starRingEnd ℂ (toC v)).re := by
  rw [inner_r2_eq]
  simp [toC, Complex.mul_re]

private lemma dist_sq_eq_re_mul_conj (P Q : ℝ²) :
    dist P Q ^ 2 = (toC (P - Q) * starRingEnd ℂ (toC (P - Q))).re := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_eq_re_mul_conj]

private lemma mul_conj_eq_dist_sq (P Q : ℝ²) :
    toC (P - Q) * starRingEnd ℂ (toC (P - Q)) = ((dist P Q ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [dist_sq_eq_re_mul_conj]
  · rw [Complex.ofReal_im]
    simp [toC, Complex.mul_im]
    ring

private lemma unit_ne_zero {z : ℂ} (hz : z * starRingEnd ℂ z = 1) : z ≠ 0 := by
  intro h
  rw [h, zero_mul] at hz
  exact zero_ne_one hz

private lemma conj_eq_inv_of_unit {z : ℂ} (hz : z * starRingEnd ℂ z = 1) :
    starRingEnd ℂ z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right hz

private lemma re_le_one_of_unit {z : ℂ} (hz : z * starRingEnd ℂ z = 1) : z.re ≤ 1 := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hre := congr_arg Complex.re hz
    simp [Complex.mul_re] at hre
    linarith
  nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]

private lemma re_lt_one_of_unit_ne_one {z : ℂ} (hz : z * starRingEnd ℂ z = 1) (hne : z ≠ 1) :
    z.re < 1 := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hre := congr_arg Complex.re hz
    simp [Complex.mul_re] at hre
    linarith
  have hle : z.re ≤ 1 := re_le_one_of_unit hz
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have him : z.im = 0 := by nlinarith
    apply hne
    apply Complex.ext <;> simp [heq, him]

private lemma unit_mul {u v : ℂ} (hu : u * starRingEnd ℂ u = 1) (hv : v * starRingEnd ℂ v = 1) :
    (u * v) * starRingEnd ℂ (u * v) = 1 := by
  rw [map_mul]
  calc (u * v) * (starRingEnd ℂ u * starRingEnd ℂ v)
      = (u * starRingEnd ℂ u) * (v * starRingEnd ℂ v) := by ring
    _ = 1 * 1 := by rw [hu, hv]
    _ = 1 := one_mul 1

private lemma unit_div {u v : ℂ} (hu : u * starRingEnd ℂ u = 1) (hv : v * starRingEnd ℂ v = 1) :
    (u / v) * starRingEnd ℂ (u / v) = 1 := by
  have hv0 : v ≠ 0 := unit_ne_zero hv
  have hu0 : u ≠ 0 := unit_ne_zero hu
  rw [map_div₀, conj_eq_inv_of_unit hu, conj_eq_inv_of_unit hv]
  field_simp

private lemma eq_ofReal_re_of_conj_eq {z : ℂ} (h : starRingEnd ℂ z = z) :
    z = (z.re : ℂ) := by
  have him := congr_arg Complex.im h
  simp at him
  have him0 : z.im = 0 := by linarith
  apply Complex.ext <;> simp [him0]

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

private lemma unit_denom_ne_zero {d e f : ℂ}
    (hd : d * starRingEnd ℂ d = 1) (he : e * starRingEnd ℂ e = 1) (hf : f * starRingEnd ℂ f = 1)
    (hde : d ≠ e) (hdf : d ≠ f) :
    d * e + d * f + e * f - 3 * d ^ 2 ≠ 0 := by
  have hd0 := unit_ne_zero hd
  have h1 : (e / d).re < 1 := re_lt_one_of_unit_ne_one (unit_div he hd) (by
    intro h; apply hde; rw [div_eq_one_iff_eq hd0] at h; exact h.symm)
  have h2 : (f / d).re < 1 := re_lt_one_of_unit_ne_one (unit_div hf hd) (by
    intro h; apply hdf; rw [div_eq_one_iff_eq hd0] at h; exact h.symm)
  have h3 : (e * f / d ^ 2).re ≤ 1 := by
    have hsq : d ^ 2 * starRingEnd ℂ (d ^ 2) = 1 := by
      rw [sq]; exact unit_mul hd hd
    exact re_le_one_of_unit (unit_div (unit_mul he hf) hsq)
  intro h0
  have hq : (d * e + d * f + e * f - 3 * d ^ 2) / d ^ 2 = 0 := by rw [h0, zero_div]
  have hsplit : (d * e + d * f + e * f - 3 * d ^ 2) / d ^ 2 =
      e / d + f / d + e * f / d ^ 2 - 3 := by
    field_simp
  rw [hsplit] at hq
  have hre := congr_arg Complex.re hq
  simp at hre
  linarith

private lemma dprime_ne_x_aux {d e f : ℂ}
    (hd : d * starRingEnd ℂ d = 1) (he : e * starRingEnd ℂ e = 1) (hf : f * starRingEnd ℂ f = 1)
    (hde : d ≠ e) (hdf : d ≠ f) :
    d ^ 4 + d ^ 3 * (e + f) - 6 * d ^ 2 * e * f + d * e * f * (e + f) + e ^ 2 * f ^ 2 ≠ 0 := by
  have hd0 := unit_ne_zero hd
  have he0 := unit_ne_zero he
  have hf0 := unit_ne_zero hf
  have h1 : (d / f).re < 1 := re_lt_one_of_unit_ne_one (unit_div hd hf) (by
    intro h; apply hdf; exact (div_eq_one_iff_eq hf0).1 h)
  have h2 : (d / e).re < 1 := re_lt_one_of_unit_ne_one (unit_div hd he) (by
    intro h; apply hde; exact (div_eq_one_iff_eq he0).1 h)
  have h3 : (d ^ 2 / (e * f)).re ≤ 1 := by
    have hsq : d ^ 2 * starRingEnd ℂ (d ^ 2) = 1 := by rw [sq]; exact unit_mul hd hd
    exact re_le_one_of_unit (unit_div hsq (unit_mul he hf))
  have hconj1 : (f / d).re = (d / f).re := by
    have : f / d = starRingEnd ℂ (d / f) := by
      rw [map_div₀, conj_eq_inv_of_unit hd, conj_eq_inv_of_unit hf]; field_simp
    rw [this, Complex.conj_re]
  have hconj2 : (e / d).re = (d / e).re := by
    have : e / d = starRingEnd ℂ (d / e) := by
      rw [map_div₀, conj_eq_inv_of_unit hd, conj_eq_inv_of_unit he]; field_simp
    rw [this, Complex.conj_re]
  have hconj3 : (e * f / d ^ 2).re = (d ^ 2 / (e * f)).re := by
    have : e * f / d ^ 2 = starRingEnd ℂ (d ^ 2 / (e * f)) := by
      rw [map_div₀, map_pow, map_mul, conj_eq_inv_of_unit hd, conj_eq_inv_of_unit he,
        conj_eq_inv_of_unit hf]
      field_simp
    rw [this, Complex.conj_re]
  intro h0
  have hq : (d ^ 4 + d ^ 3 * (e + f) - 6 * d ^ 2 * e * f + d * e * f * (e + f) + e ^ 2 * f ^ 2) /
      (d ^ 2 * e * f) = 0 := by rw [h0, zero_div]
  have hsplit : (d ^ 4 + d ^ 3 * (e + f) - 6 * d ^ 2 * e * f + d * e * f * (e + f) + e ^ 2 * f ^ 2) /
      (d ^ 2 * e * f) =
      d ^ 2 / (e * f) + e * f / d ^ 2 + d / f + f / d + d / e + e / d - 6 := by
    field_simp
    ring
  rw [hsplit] at hq
  have hre := congr_arg Complex.re hq
  simp at hre
  linarith

private lemma conj_tangent_vertex {u v : ℂ}
    (hu : u * starRingEnd ℂ u = 1) (hv : v * starRingEnd ℂ v = 1) (huv : u + v ≠ 0) :
    starRingEnd ℂ (2 * u * v / (u + v)) = 2 / (u + v) := by
  have hu0 := unit_ne_zero hu
  have hv0 := unit_ne_zero hv
  have hcu := conj_eq_inv_of_unit hu
  have hcv := conj_eq_inv_of_unit hv
  rw [map_div₀, map_mul, map_mul, map_add, hcu, hcv]
  simp only [map_ofNat]
  have hinv_ne : u⁻¹ + v⁻¹ ≠ 0 := by
    intro h0
    apply huv
    have hmul := congr_arg (· * (u * v)) h0
    dsimp only at hmul
    have hl : (u⁻¹ + v⁻¹) * (u * v) = u + v := by field_simp; ring
    rw [hl, zero_mul] at hmul
    exact hmul
  rw [div_eq_div_iff hinv_ne huv]
  field_simp
  ring

private lemma line_DX_contains_centroid
    (A B C I D : ℝ²) (r : ℝ) (hr : 0 < r)
    (W : Sphere ℝ²) (X : ℝ²)
    (d e f a b c : ℂ)
    (hBW : B ∈ W) (hCW : C ∈ W)
    (hT : (Sphere.mk I r).IsIntTangentAt W X)
    (hD_c : toC (D - I) = (r : ℂ) * d)
    (hA_c : toC (A - I) = (r : ℂ) * a)
    (hB_c : toC (B - I) = (r : ℂ) * b)
    (hC_c : toC (C - I) = (r : ℂ) * c)
    (hd : d * starRingEnd ℂ d = 1)
    (he : e * starRingEnd ℂ e = 1)
    (hf : f * starRingEnd ℂ f = 1)
    (hde : d ≠ e) (hef : e ≠ f) (hfd : f ≠ d)
    (h_epf : e + f ≠ 0) (h_fpd : f + d ≠ 0) (h_dpe : d + e ≠ 0)
    (ha : a = 2 * e * f / (e + f))
    (hb : b = 2 * f * d / (f + d))
    (hc : c = 2 * d * e / (d + e)) :
    let P := I + ofC ((r : ℂ) * ((d + e + f) / 3))
    let D' := reflection (affineSpan ℝ {A, I}) D
    P ∈ affineSpan ℝ {D', X} := by
  intro P D'
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd0 := unit_ne_zero hd
  have he0 := unit_ne_zero he
  have hf0 := unit_ne_zero hf
  have hcd := conj_eq_inv_of_unit hd
  have hce := conj_eq_inv_of_unit he
  have hcf := conj_eq_inv_of_unit hf
  -- Define x explicitly via obtain so it is a free variable (not a let)
  obtain ⟨x, hX_c⟩ : ∃ x : ℂ, toC (X - I) = (r : ℂ) * x :=
    ⟨(r⁻¹ : ℂ) * toC (X - I), by field_simp⟩
  -- Step 1: x is on the unit circle
  have hXmemI : dist X I = r := hT.mem_left
  have hXmemW : dist X W.center = W.radius := hT.mem_right
  have hx : x * starRingEnd ℂ x = 1 := by
    have h1 := mul_conj_eq_dist_sq X I
    rw [hXmemI, hX_c, map_mul, Complex.conj_ofReal] at h1
    have h2 : (r : ℂ) ^ 2 * (x * starRingEnd ℂ x) = (r : ℂ) ^ 2 * 1 := by
      push_cast at h1
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hrne) h2
  have hx0 := unit_ne_zero hx
  have hcx := conj_eq_inv_of_unit hx
  -- Step 2: W.center - I = -k • (X - I) with k ≥ 0 and W.radius = (1 + k) * r
  have hW_param : ∃ k : ℝ, 0 ≤ k ∧ W.center - I = (-k) • (X - I) ∧ W.radius = (1 + k) * r := by
    rcases hT.wbtw with ⟨t, ⟨ht0, ht1⟩, hIt⟩
    dsimp only at hIt
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hIt
    have hline : I - W.center = t • (X - W.center) := by
      rw [← hIt]; abel
    have htne1 : t ≠ 1 := by
      intro h1
      rw [h1, one_smul] at hline
      have hXI : X = I := (sub_left_inj.mp hline).symm
      rw [hXI, dist_self] at hXmemI
      linarith
    have h1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 htne1)
    have hrel : (1 - t) • (I - W.center) = t • (X - I) := by
      have hsub : X - W.center = (X - I) + (I - W.center) := by abel
      rw [hsub, smul_add] at hline
      rw [sub_smul, one_smul]
      nth_rw 1 [hline]
      abel
    have hIW : I - W.center = (t / (1 - t)) • (X - I) := by
      have h1 : (1 - t)⁻¹ • ((1 - t) • (I - W.center)) = (1 - t)⁻¹ • (t • (X - I)) :=
        congr_arg ((1 - t)⁻¹ • ·) hrel
      rw [smul_smul, inv_mul_cancel₀ h1mt.ne', one_smul, smul_smul] at h1
      rw [h1, div_eq_inv_mul]
    refine ⟨t / (1 - t), div_nonneg ht0 h1mt.le, ?_, ?_⟩
    · have hWI : W.center - I = -(I - W.center) := by abel
      rw [hWI, hIW, neg_smul]
    · have hXW : X - W.center = (1 + t / (1 - t)) • (X - I) := by
        calc X - W.center = (X - I) + (I - W.center) := by abel
          _ = (1 : ℝ) • (X - I) + (t / (1 - t)) • (X - I) := by rw [one_smul, hIW]
          _ = (1 + t / (1 - t)) • (X - I) := by rw [add_smul]
      have hpos : 0 ≤ 1 + t / (1 - t) := by positivity
      rw [← hXmemW, dist_eq_norm, hXW, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos,
        ← dist_eq_norm, hXmemI]
  obtain ⟨k, hk0, hWc, hWr⟩ := hW_param
  -- Step 3: For any Q ∈ W, dist Q I ^ 2 - r ^ 2 = 2 * k * (r ^ 2 - inner (Q - I) (X - I))
  have hW_eq : ∀ Q : ℝ², Q ∈ W →
      dist Q I ^ 2 - r ^ 2 = 2 * k * (r ^ 2 - inner ℝ (Q - I) (X - I)) := by
    intro Q hQW
    have hQW' : dist Q W.center = W.radius := hQW
    have hQW_vec : Q - W.center = (Q - I) + k • (X - I) := by
      have : Q - W.center = (Q - I) - (W.center - I) := by abel
      rw [this, hWc, neg_smul, sub_neg_eq_add]
    have hsq : ‖(Q - I) + k • (X - I)‖ ^ 2 = ((1 + k) * r) ^ 2 := by
      rw [← hQW_vec, ← dist_eq_norm, hQW', hWr]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← dist_eq_norm Q I, ← dist_eq_norm X I, hXmemI] at hsq
    linarith
  have hB_eq := hW_eq B hBW
  have hC_eq := hW_eq C hCW
  -- Convert hB_eq, hC_eq to complex identities
  have hnorm_c : ∀ (Q : ℝ²) (q : ℂ), toC (Q - I) = (r : ℂ) * q →
      ((dist Q I ^ 2 - r ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 * (q * starRingEnd ℂ q - 1) := by
    intro Q q hQ_c
    have h1 := mul_conj_eq_dist_sq Q I
    rw [hQ_c, map_mul, Complex.conj_ofReal] at h1
    push_cast at h1 ⊢
    linear_combination -h1
  have hin_c : ∀ (Q : ℝ²) (q : ℂ), toC (Q - I) = (r : ℂ) * q →
      ((r ^ 2 - inner ℝ (Q - I) (X - I) : ℝ) : ℂ) =
        (r : ℂ) ^ 2 * (1 - (q * starRingEnd ℂ x + starRingEnd ℂ q * x) / 2) := by
    intro Q q hQ_c
    rw [inner_eq_re_mul_conj]
    have hre : ((toC (Q - I) * starRingEnd ℂ (toC (X - I))).re : ℂ) =
        (toC (Q - I) * starRingEnd ℂ (toC (X - I)) +
          starRingEnd ℂ (toC (Q - I) * starRingEnd ℂ (toC (X - I)))) / 2 := by
      rw [Complex.add_conj]
      push_cast
      ring
    rw [Complex.ofReal_sub, hre, map_mul, Complex.conj_conj, hQ_c, hX_c,
      map_mul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hB_norm := hnorm_c B b hB_c
  have hC_norm := hnorm_c C c hC_c
  have hB_in := hin_c B b hB_c
  have hC_in := hin_c C c hC_c
  have hcb : starRingEnd ℂ b = 2 / (f + d) := by rw [hb]; exact conj_tangent_vertex hf hd h_fpd
  have hcc : starRingEnd ℂ c = 2 / (d + e) := by rw [hc]; exact conj_tangent_vertex hd he h_dpe
  have hca : starRingEnd ℂ a = 2 / (e + f) := by rw [ha]; exact conj_tangent_vertex he hf h_epf
  have hB_norm_alg : b * starRingEnd ℂ b - 1 = -((f - d) ^ 2) / (f + d) ^ 2 := by
    rw [hcb, hb]; field_simp; ring
  have hC_norm_alg : c * starRingEnd ℂ c - 1 = -((d - e) ^ 2) / (d + e) ^ 2 := by
    rw [hcc, hc]; field_simp; ring
  have hB_in_alg : 1 - (b * starRingEnd ℂ x + starRingEnd ℂ b * x) / 2 =
      -((x - f) * (x - d)) / (x * (f + d)) := by
    rw [hcb, hb, hcx]; field_simp; ring
  have hC_in_alg : 1 - (c * starRingEnd ℂ x + starRingEnd ℂ c * x) / 2 =
      -((x - d) * (x - e)) / (x * (d + e)) := by
    rw [hcc, hc, hcx]; field_simp; ring
  -- Check x ≠ d
  have hxd : x ≠ d := by
    intro hxd_eq
    have hB_lhs_ne : b * starRingEnd ℂ b - 1 ≠ 0 := by
      rw [hB_norm_alg]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hfd))) (pow_ne_zero 2 h_fpd)
    have hB_rhs_eq : 1 - (b * starRingEnd ℂ x + starRingEnd ℂ b * x) / 2 = 0 := by
      rw [hB_in_alg, hxd_eq]; simp
    have hB_c_eq : ((dist B I ^ 2 - r ^ 2 : ℝ) : ℂ) =
        ((2 * k : ℝ) : ℂ) * ((r ^ 2 - inner ℝ (B - I) (X - I) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hB_eq]
    rw [hB_norm, hB_in, hB_rhs_eq, mul_zero, mul_zero] at hB_c_eq
    exact hB_lhs_ne ((mul_eq_zero.mp hB_c_eq).resolve_left (pow_ne_zero 2 hrne))
  -- Cross-multiply hB_eq and hC_eq
  have hcross_real : (dist B I ^ 2 - r ^ 2) * (r ^ 2 - inner ℝ (C - I) (X - I)) =
      (dist C I ^ 2 - r ^ 2) * (r ^ 2 - inner ℝ (B - I) (X - I)) := by
    rw [hB_eq, hC_eq]; ring
  have hcross_c : (b * starRingEnd ℂ b - 1) * (1 - (c * starRingEnd ℂ x + starRingEnd ℂ c * x) / 2) =
      (c * starRingEnd ℂ c - 1) * (1 - (b * starRingEnd ℂ x + starRingEnd ℂ b * x) / 2) := by
    have h1 : (((dist B I ^ 2 - r ^ 2) * (r ^ 2 - inner ℝ (C - I) (X - I)) : ℝ) : ℂ) =
        (((dist C I ^ 2 - r ^ 2) * (r ^ 2 - inner ℝ (B - I) (X - I)) : ℝ) : ℂ) := by
      rw [hcross_real]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hB_norm, hC_in, hC_norm, hB_in] at h1
    have h2 : (r : ℂ) ^ 4 * ((b * starRingEnd ℂ b - 1) * (1 - (c * starRingEnd ℂ x + starRingEnd ℂ c * x) / 2)) =
        (r : ℂ) ^ 4 * ((c * starRingEnd ℂ c - 1) * (1 - (b * starRingEnd ℂ x + starRingEnd ℂ b * x) / 2)) := by
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 4 hrne) h2
  rw [hB_norm_alg, hC_norm_alg, hB_in_alg, hC_in_alg] at hcross_c
  -- Solve for x
  have hlin : (f - e) * ((d * e + d * f + e * f - 3 * d ^ 2) * x -
      d * (3 * e * f - d * (d + e + f))) = 0 := by
    have hxd' : x - d ≠ 0 := sub_ne_zero.mpr hxd
    have hclear : (f - d) ^ 2 * (x - d) * (x - e) * (d + e) =
        (d - e) ^ 2 * (x - f) * (x - d) * (f + d) := by
      have h_mul := congr_arg (fun z => z * ((f + d) ^ 2 * (d + e) ^ 2 * x)) hcross_c
      dsimp only at h_mul
      have hlhs : -((f - d) ^ 2) / (f + d) ^ 2 * (-((x - d) * (x - e)) / (x * (d + e))) *
          ((f + d) ^ 2 * (d + e) ^ 2 * x) = (f - d) ^ 2 * (x - d) * (x - e) * (d + e) := by
        field_simp
      have hrhs : -((d - e) ^ 2) / (d + e) ^ 2 * (-((x - f) * (x - d)) / (x * (f + d))) *
          ((f + d) ^ 2 * (d + e) ^ 2 * x) = (d - e) ^ 2 * (x - f) * (x - d) * (f + d) := by
        field_simp
      rw [hlhs, hrhs] at h_mul
      exact h_mul
    have hcancel : (f - d) ^ 2 * (x - e) * (d + e) = (d - e) ^ 2 * (x - f) * (f + d) := by
      apply mul_right_cancel₀ hxd'
      linear_combination hclear
    linear_combination hcancel
  have hfe : f - e ≠ 0 := sub_ne_zero.mpr hef.symm
  have hden_ne : d * e + d * f + e * f - 3 * d ^ 2 ≠ 0 :=
    unit_denom_ne_zero hd he hf hde hfd.symm
  have hx_formula : x = d * (3 * e * f - d * (d + e + f)) / (d * e + d * f + e * f - 3 * d ^ 2) := by
    have h0 : (d * e + d * f + e * f - 3 * d ^ 2) * x - d * (3 * e * f - d * (d + e + f)) = 0 :=
      (mul_eq_zero.mp hlin).resolve_left hfe
    rw [eq_div_iff hden_ne]
    linear_combination h0
  -- Step 4: Compute D' via reflection_orthogonal_vadd
  set D_cand : ℝ² := I + ofC ((r : ℂ) * (e * f / d))
  have hD'_eq : D' = D_cand := by
    set M : ℝ² := (1 / 2 : ℝ) • (D + D_cand)
    have ha0 : a ≠ 0 := by
      rw [ha]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero he0) hf0) h_epf
    have hDcand_c : toC (D_cand - I) = (r : ℂ) * (e * f / d) := by
      simp [D_cand, toC_ofC]
    have hM_c : toC (M - I) = (r : ℂ) * ((d + e * f / d) / 2) := by
      have hMI : M - I = (1 / 2 : ℝ) • ((D - I) + (D_cand - I)) := by
        simp only [M]; module
      rw [hMI, toC_smul, toC_add, hD_c, hDcand_c]
      push_cast; ring
    have hDM_c : toC (D - M) = (r : ℂ) * ((d - e * f / d) / 2) := by
      have hDM : D - M = (1 / 2 : ℝ) • ((D - I) - (D_cand - I)) := by
        simp only [M]; module
      rw [hDM, toC_smul, toC_sub, hD_c, hDcand_c]
      push_cast; ring
    have hM_mem : M ∈ affineSpan ℝ {A, I} := by
      rw [mem_line_iff_exists_smul]
      set q : ℂ := ((d + e * f / d) / 2) / a
      have hq_real : starRingEnd ℂ q = q := by
        simp only [q]
        rw [map_div₀, map_div₀, map_add, map_div₀, map_mul, hca, ha, hcd, hce, hcf]
        simp only [map_ofNat]
        field_simp
        ring
      refine ⟨q.re, ?_⟩
      apply toC_injective
      rw [toC_smul, hM_c, hA_c, ← eq_ofReal_re_of_conj_eq hq_real]
      simp only [q]
      field_simp
    have hDM_orth : D - M ∈ (affineSpan ℝ {A, I}).directionᗮ := by
      rw [mem_direction_pair_orth_iff, inner_eq_re_mul_conj]
      have hzero : toC (A - I) * starRingEnd ℂ (toC (D - M)) +
          starRingEnd ℂ (toC (A - I) * starRingEnd ℂ (toC (D - M))) = 0 := by
        rw [map_mul, Complex.conj_conj, hA_c, hDM_c, map_mul, map_mul, Complex.conj_ofReal,
          hca, ha, map_div₀, map_sub, map_div₀, map_mul, hcd, hce, hcf]
        simp only [map_ofNat]
        field_simp
        ring
      have hre := congr_arg Complex.re hzero
      simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
      linarith
    haveI : Nonempty (affineSpan ℝ {A, I}) := ⟨⟨A, left_mem_affineSpan_pair _ _ _⟩⟩
    have hD_decomp : D = (D - M) +ᵥ M := by simp [vadd_eq_add]
    have href := reflection_orthogonal_vadd hM_mem hDM_orth
    change reflection (affineSpan ℝ {A, I}) D = D_cand
    rw [hD_decomp, href, vadd_eq_add]
    simp only [M]
    module
  -- Step 5: Show P ∈ affineSpan ℝ {D', X} using complex chord equation
  set d' : ℂ := e * f / d
  set p : ℂ := (d + e + f) / 3
  have hd'_unit : d' * starRingEnd ℂ d' = 1 := unit_div (unit_mul he hf) hd
  have hcd' := conj_eq_inv_of_unit hd'_unit
  have hd'_ne_x : d' ≠ x := by
    intro heq
    rw [hx_formula] at heq
    have hpoly : d ^ 4 + d ^ 3 * (e + f) - 6 * d ^ 2 * e * f + d * e * f * (e + f) + e ^ 2 * f ^ 2 = 0 := by
      have h1 : e * f * (d * e + d * f + e * f - 3 * d ^ 2) =
          d * (d * (3 * e * f - d * (d + e + f))) := by
        have hmul := congr_arg (fun z => z * (d * (d * e + d * f + e * f - 3 * d ^ 2))) heq
        dsimp only [d'] at hmul
        have hl : e * f / d * (d * (d * e + d * f + e * f - 3 * d ^ 2)) =
            e * f * (d * e + d * f + e * f - 3 * d ^ 2) := by field_simp
        have hr' : d * (3 * e * f - d * (d + e + f)) / (d * e + d * f + e * f - 3 * d ^ 2) *
            (d * (d * e + d * f + e * f - 3 * d ^ 2)) =
            d * (d * (3 * e * f - d * (d + e + f))) := by
          calc d * (3 * e * f - d * (d + e + f)) / (d * e + d * f + e * f - 3 * d ^ 2) *
                (d * (d * e + d * f + e * f - 3 * d ^ 2))
              = d * (d * (3 * e * f - d * (d + e + f))) *
                ((d * e + d * f + e * f - 3 * d ^ 2) / (d * e + d * f + e * f - 3 * d ^ 2)) := by ring
            _ = d * (d * (3 * e * f - d * (d + e + f))) := by rw [div_self hden_ne, mul_one]
        rw [hl, hr'] at hmul
        exact hmul
      linear_combination h1
    exact dprime_ne_x_aux hd he hf hde hfd.symm hpoly
  have hchord : p + d' * x * starRingEnd ℂ p = d' + x := by
    have hcp : starRingEnd ℂ p = (d⁻¹ + e⁻¹ + f⁻¹) / 3 := by
      simp only [p]
      rw [map_div₀, map_add, map_add, hcd, hce, hcf]
      simp only [map_ofNat]
    have hx_mul : (d * e + d * f + e * f - 3 * d ^ 2) * x = d * (3 * e * f - d * (d + e + f)) := by
      rw [hx_formula, mul_div_cancel₀ _ hden_ne]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd0) he0) hf0) hden_ne)
    rw [hcp]
    simp only [p, d']
    have hL : d ^ 2 * e * f * (d * e + d * f + e * f - 3 * d ^ 2) *
        ((d + e + f) / 3 + e * f / d * x * ((d⁻¹ + e⁻¹ + f⁻¹) / 3)) =
        (d ^ 2 * e * f * (d + e + f) * (d * e + d * f + e * f - 3 * d ^ 2) +
          e * f * (e * f + d * f + d * e) * ((d * e + d * f + e * f - 3 * d ^ 2) * x)) / 3 := by
      field_simp
    have hR : d ^ 2 * e * f * (d * e + d * f + e * f - 3 * d ^ 2) * (e * f / d + x) =
        d * e ^ 2 * f ^ 2 * (d * e + d * f + e * f - 3 * d ^ 2) +
          d ^ 2 * e * f * ((d * e + d * f + e * f - 3 * d ^ 2) * x) := by
      field_simp
    rw [hL, hR, hx_mul]
    ring
  rw [mem_line_iff_exists_smul]
  set t_c : ℂ := (p - x) / (d' - x)
  have ht_real : starRingEnd ℂ t_c = t_c := by
    simp only [t_c]
    rw [map_div₀, map_sub, map_sub, hcd', hcx]
    have hd'x : d' - x ≠ 0 := sub_ne_zero.mpr hd'_ne_x
    have hd'0 : d' ≠ 0 := unit_ne_zero hd'_unit
    have hinv_ne : d'⁻¹ - x⁻¹ ≠ 0 := by
      intro h0
      apply hd'x
      have : x - d' = 0 := by
        have := congr_arg (fun z => z * (d' * x)) h0
        dsimp only at this
        have h1 : (d'⁻¹ - x⁻¹) * (d' * x) = x - d' := by field_simp
        rw [h1, zero_mul] at this
        exact this
      linear_combination -this
    rw [div_eq_div_iff hinv_ne hd'x]
    have h1 : (starRingEnd ℂ p - x⁻¹) * (d' - x) * (d' * x) =
        (p - x) * (d'⁻¹ - x⁻¹) * (d' * x) := by
      have hstep : d' * x * starRingEnd ℂ p = d' + x - p := by linear_combination hchord
      have hl : (starRingEnd ℂ p - x⁻¹) * (d' - x) * (d' * x) =
          (d' * x * starRingEnd ℂ p - d') * (d' - x) := by field_simp
      have hr' : (p - x) * (d'⁻¹ - x⁻¹) * (d' * x) = (p - x) * (x - d') := by field_simp
      rw [hl, hr', hstep]
      ring
    exact mul_right_cancel₀ (mul_ne_zero hd'0 hx0) h1
  refine ⟨t_c.re, ?_⟩
  apply toC_injective
  rw [toC_smul, hD'_eq]
  have hP_c : toC (P - I) = (r : ℂ) * p := by simp [P, p, toC_ofC]
  have hDc_c : toC (D_cand - I) = (r : ℂ) * d' := by simp [D_cand, d', toC_ofC]
  have hPX : toC (P - X) = (r : ℂ) * (p - x) := by
    have : P - X = (P - I) - (X - I) := by abel
    rw [this, toC_sub, hP_c, hX_c]; ring
  have hDX : toC (D_cand - X) = (r : ℂ) * (d' - x) := by
    have : D_cand - X = (D_cand - I) - (X - I) := by abel
    rw [this, toC_sub, hDc_c, hX_c]; ring
  rw [hPX, hDX, ← eq_ofReal_re_of_conj_eq ht_real]
  simp only [t_c]
  have hd'x : d' - x ≠ 0 := sub_ne_zero.mpr hd'_ne_x
  field_simp

private lemma vertex_formula_of_touchpoints
    {a e f : ℂ}
    (he : e * starRingEnd ℂ e = 1) (hf : f * starRingEnd ℂ f = 1)
    (hef : e ≠ f)
    (hAe : (a * starRingEnd ℂ e).re = 1)
    (hAf : (a * starRingEnd ℂ f).re = 1) :
    e + f ≠ 0 ∧ a = 2 * e * f / (e + f) := by
  have he0 := unit_ne_zero he
  have hf0 := unit_ne_zero hf
  have hce := conj_eq_inv_of_unit he
  have hcf := conj_eq_inv_of_unit hf
  have h1 : a * e⁻¹ + starRingEnd ℂ a * e = 2 := by
    have hsum : a * starRingEnd ℂ e + starRingEnd ℂ (a * starRingEnd ℂ e) =
        ((2 * (a * starRingEnd ℂ e).re : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul] using Complex.add_conj (a * starRingEnd ℂ e)
    rw [hAe, map_mul, Complex.conj_conj, hce] at hsum
    simpa using hsum
  have h2 : a * f⁻¹ + starRingEnd ℂ a * f = 2 := by
    have hsum : a * starRingEnd ℂ f + starRingEnd ℂ (a * starRingEnd ℂ f) =
        ((2 * (a * starRingEnd ℂ f).re : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul] using Complex.add_conj (a * starRingEnd ℂ f)
    rw [hAf, map_mul, Complex.conj_conj, hcf] at hsum
    simpa using hsum
  have h1' : a + starRingEnd ℂ a * e ^ 2 = 2 * e := by
    have := congr_arg (· * e) h1
    dsimp only at this
    have hl : (a * e⁻¹ + starRingEnd ℂ a * e) * e = a + starRingEnd ℂ a * e ^ 2 := by field_simp
    rw [hl] at this
    exact this
  have h2' : a + starRingEnd ℂ a * f ^ 2 = 2 * f := by
    have := congr_arg (· * f) h2
    dsimp only at this
    have hl : (a * f⁻¹ + starRingEnd ℂ a * f) * f = a + starRingEnd ℂ a * f ^ 2 := by field_simp
    rw [hl] at this
    exact this
  have hfac : (f - e) * ((e + f) * a - 2 * e * f) = 0 := by
    linear_combination f ^ 2 * h1' - e ^ 2 * h2'
  have hmul : (e + f) * a = 2 * e * f := by
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hef.symm)
    linear_combination h0
  have hne : e + f ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact mul_ne_zero (mul_ne_zero two_ne_zero he0) hf0 hmul.symm
  exact ⟨hne, (eq_div_iff hne).mpr (by linear_combination hmul)⟩

private lemma eq_of_sq_eq_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  have hfac : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith only [h1]
  · linarith only [h2, hx, hy]

private lemma centroid_mem_OI
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (I : ℝ²) (r : ℝ) (hr : 0 < r)
    (d e f a b c : ℂ)
    (hA_c : toC (A - I) = (r : ℂ) * a)
    (hB_c : toC (B - I) = (r : ℂ) * b)
    (hC_c : toC (C - I) = (r : ℂ) * c)
    (hd : d * starRingEnd ℂ d = 1)
    (he : e * starRingEnd ℂ e = 1)
    (hf : f * starRingEnd ℂ f = 1)
    (h_epf : e + f ≠ 0) (h_fpd : f + d ≠ 0) (h_dpe : d + e ≠ 0)
    (ha : a = 2 * e * f / (e + f))
    (hb : b = 2 * f * d / (f + d))
    (hc : c = 2 * d * e / (d + e)) :
    let P := I + ofC ((r : ℂ) * ((d + e + f) / 3))
    let O := circumcenter ⟨![A, B, C], tri⟩
    P ∈ affineSpan ℝ {O, I} := by
  intro P O
  have hd0 := unit_ne_zero hd
  have he0 := unit_ne_zero he
  have hf0 := unit_ne_zero hf
  have hcd := conj_eq_inv_of_unit hd
  have hce := conj_eq_inv_of_unit he
  have hcf := conj_eq_inv_of_unit hf
  set T : Simplex ℝ ℝ² 2 := ⟨![A, B, C], tri⟩
  set Δ : ℂ := (d + e) * (e + f) * (f + d)
  have hΔ0 : Δ ≠ 0 := mul_ne_zero (mul_ne_zero h_dpe h_epf) h_fpd
  set o_cand : ℂ := 2 * d * e * f * (d + e + f) / Δ
  set O_cand : ℝ² := I + ofC ((r : ℂ) * o_cand)
  have hO_eq : O_cand = O := by
    have hspan_top : affineSpan ℝ (Set.range T.points) = ⊤ := by
      rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
      simp
    refine T.eq_circumcenter_of_dist_eq (r := r * (2 / ‖Δ‖)) (by rw [hspan_top]; trivial) ?_
    have hdist_calc : ∀ (Q : ℝ²) (q u : ℂ),
        toC (Q - I) = (r : ℂ) * q →
        q - o_cand = 2 * u / Δ →
        u * starRingEnd ℂ u = 1 →
        dist Q O_cand = r * (2 / ‖Δ‖) := by
      intro Q q u hq hdiff hu
      have hQO : toC (Q - O_cand) = (r : ℂ) * (2 * u / Δ) := by
        have h1 : Q - O_cand = (Q - I) - (O_cand - I) := by abel
        have h2 : O_cand - I = ofC ((r : ℂ) * o_cand) := by simp [O_cand]
        rw [h1, toC_sub, h2, toC_ofC, hq, ← mul_sub, hdiff]
      have hsq : dist Q O_cand ^ 2 = (r * (2 / ‖Δ‖)) ^ 2 := by
        have hm := mul_conj_eq_dist_sq Q O_cand
        have hre := congr_arg Complex.re hm
        simp only [Complex.ofReal_re] at hre
        rw [← hre, hQO, map_mul, Complex.conj_ofReal, map_div₀, map_mul]
        simp only [map_ofNat]
        have hΔnorm : Δ * starRingEnd ℂ Δ = ((‖Δ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hcalc : (r : ℂ) * (2 * u / Δ) * ((r : ℂ) * (2 * starRingEnd ℂ u / starRingEnd ℂ Δ)) =
            ((r * (2 / ‖Δ‖)) ^ 2 : ℝ) := by
          have hstep : (r : ℂ) * (2 * u / Δ) * ((r : ℂ) * (2 * starRingEnd ℂ u / starRingEnd ℂ Δ)) =
              (r : ℂ) ^ 2 * 4 * (u * starRingEnd ℂ u) / (Δ * starRingEnd ℂ Δ) := by ring
          rw [hstep, hu, hΔnorm]
          push_cast
          have hnorm_ne : ‖Δ‖ ≠ 0 := norm_ne_zero_iff.mpr hΔ0
          field_simp
          ring
        rw [hcalc, Complex.ofReal_re]
      exact eq_of_sq_eq_sq_of_nonneg dist_nonneg (by positivity) hsq
    intro i
    fin_cases i
    · exact hdist_calc A a (e ^ 2 * f ^ 2) hA_c
        (by simp only [ha, o_cand, Δ]; field_simp; ring)
        (unit_mul (by rw [sq]; exact unit_mul he he) (by rw [sq]; exact unit_mul hf hf))
    · exact hdist_calc B b (f ^ 2 * d ^ 2) hB_c
        (by simp only [hb, o_cand, Δ]; field_simp; ring)
        (unit_mul (by rw [sq]; exact unit_mul hf hf) (by rw [sq]; exact unit_mul hd hd))
    · exact hdist_calc C c (d ^ 2 * e ^ 2) hC_c
        (by simp only [hc, o_cand, Δ]; field_simp; ring)
        (unit_mul (by rw [sq]; exact unit_mul hd hd) (by rw [sq]; exact unit_mul he he))
  rw [mem_line_iff_exists_smul]
  set lam : ℂ := Δ / (6 * d * e * f)
  have hlam_real : starRingEnd ℂ lam = lam := by
    simp only [lam, Δ]
    rw [map_div₀, map_mul, map_mul, map_mul, map_mul, map_mul, map_add, map_add, map_add,
      hcd, hce, hcf]
    simp only [map_ofNat]
    field_simp
    ring
  refine ⟨lam.re, ?_⟩
  apply toC_injective
  rw [toC_smul, ← hO_eq]
  have hP_c : toC (P - I) = (r : ℂ) * ((d + e + f) / 3) := by simp [P, toC_ofC]
  have hO_c : toC (O_cand - I) = (r : ℂ) * o_cand := by simp [O_cand, toC_ofC]
  rw [hP_c, hO_c, ← eq_ofReal_re_of_conj_eq hlam_real]
  simp only [lam, o_cand]
  field_simp
  ring

end PBBasic026Proof

-- The main problem does this construction 3-times, and claims the result
-- is on the line O I
theorem PBBasic026
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (l1 l2 l3 : AffineSubspace ℝ ℝ²) :
    isLineDX A B C l1 →
    isLineDX B C A l2 →
    isLineDX C A B l3 →
    let O := circumcenter ⟨![A, B, C], tri⟩
    let I := incenter ⟨![A, B, C], tri⟩
    ∃ p : ℝ², p ∈ l1 ∧ p ∈ l2 ∧ p ∈ l3 ∧ p ∈ affineSpan ℝ {O, I} := by
  rintro ⟨tri₁, W₁, X₁, hB₁, hC₁, hT₁, hdx₁⟩
      ⟨tri₂, W₂, X₂, hC₂, hA₂, hT₂, hdx₂⟩
      ⟨tri₃, W₃, X₃, hA₃, hB₃, hT₃, hdx₃⟩
  have hsub : tri₁ = tri := Subsingleton.elim _ _
  subst hsub
  dsimp only at hT₁ hT₂ hT₃ hdx₁ hdx₂ hdx₃ ⊢
  set T : Simplex ℝ ℝ² 2 := ⟨![A, B, C], tri₁⟩
  set T₂ : Simplex ℝ ℝ² 2 := ⟨![B, C, A], tri₂⟩
  set T₃ : Simplex ℝ ℝ² 2 := ⟨![C, A, B], tri₃⟩
  let σ₂ : Fin 3 ≃ Fin 3 :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by decide
      right_inv := by decide }
  let σ₃ : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  have hT₂_eq : T₂ = T.reindex σ₂ := by
    ext i
    fin_cases i <;> rfl
  have hT₃_eq : T₃ = T.reindex σ₃ := by
    ext i
    fin_cases i <;> rfl
  set I : ℝ² := T.incenter
  set O : ℝ² := T.circumcenter
  set r : ℝ := T.inradius
  have hr : 0 < r := T.inradius_pos
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set D : ℝ² := T.touchpoint ∅ 0
  set E : ℝ² := T.touchpoint ∅ 1
  set F : ℝ² := T.touchpoint ∅ 2
  have hI₂ : T₂.incenter = I := by rw [hT₂_eq, Simplex.incenter_reindex]
  have hI₃ : T₃.incenter = I := by rw [hT₃_eq, Simplex.incenter_reindex]
  have hins₂ : T₂.insphere = T.insphere := by rw [hT₂_eq, Simplex.insphere_reindex]
  have hins₃ : T₃.insphere = T.insphere := by rw [hT₃_eq, Simplex.insphere_reindex]
  have hE_eq : T₂.touchpoint ∅ 0 = E := by
    rw [hT₂_eq, Simplex.touchpoint_reindex]
    simp [E, σ₂]
  have hF_eq : T₃.touchpoint ∅ 0 = F := by
    rw [hT₃_eq, Simplex.touchpoint_reindex]
    simp [F, σ₃]
  have hins_mk : T.insphere = Sphere.mk I r := by
    cases h : T.insphere
    have hc : T.insphere.center = I := rfl
    have hr' : T.insphere.radius = r := rfl
    rw [h] at hc hr'
    simp only at hc hr'
    rw [hc, hr']
  rw [hins_mk] at hT₁
  rw [hins₂, hins_mk] at hT₂
  rw [hins₃, hins_mk] at hT₃
  have hdx₂' : l2 = affineSpan ℝ {reflection (affineSpan ℝ {B, I}) E, X₂} := by
    rw [hdx₂]
    have h1 : T₂.incenter = I := hI₂
    have h2 : T₂.touchpoint ∅ 0 = E := hE_eq
    simp only [T₂] at h1 h2
    simp only [h1, h2]
  have hdx₃' : l3 = affineSpan ℝ {reflection (affineSpan ℝ {C, I}) F, X₃} := by
    rw [hdx₃]
    have h1 : T₃.incenter = I := hI₃
    have h2 : T₃.touchpoint ∅ 0 = F := hF_eq
    simp only [T₃] at h1 h2
    simp only [h1, h2]
  -- Introduce free variables d, e, f, a, b, c
  obtain ⟨d, hD_c⟩ : ∃ d : ℂ, toC (D - I) = (r : ℂ) * d := ⟨(r⁻¹ : ℂ) * toC (D - I), by field_simp⟩
  obtain ⟨e, hE_c⟩ : ∃ e : ℂ, toC (E - I) = (r : ℂ) * e := ⟨(r⁻¹ : ℂ) * toC (E - I), by field_simp⟩
  obtain ⟨f, hF_c⟩ : ∃ f : ℂ, toC (F - I) = (r : ℂ) * f := ⟨(r⁻¹ : ℂ) * toC (F - I), by field_simp⟩
  obtain ⟨a, hA_c⟩ : ∃ a : ℂ, toC (A - I) = (r : ℂ) * a := ⟨(r⁻¹ : ℂ) * toC (A - I), by field_simp⟩
  obtain ⟨b, hB_c⟩ : ∃ b : ℂ, toC (B - I) = (r : ℂ) * b := ⟨(r⁻¹ : ℂ) * toC (B - I), by field_simp⟩
  obtain ⟨c, hC_c⟩ : ∃ c : ℂ, toC (C - I) = (r : ℂ) * c := ⟨(r⁻¹ : ℂ) * toC (C - I), by field_simp⟩
  have hunit : ∀ (i : Fin 3) (u : ℂ), toC (T.touchpoint ∅ i - I) = (r : ℂ) * u →
      u * starRingEnd ℂ u = 1 := by
    intro i u hu
    have hdist : dist (T.touchpoint ∅ i) I = r := by
      rw [dist_comm]; exact T.dist_incenter i
    have h1 := mul_conj_eq_dist_sq (T.touchpoint ∅ i) I
    rw [hdist, hu, map_mul, Complex.conj_ofReal] at h1
    have h2 : (r : ℂ) ^ 2 * (u * starRingEnd ℂ u) = (r : ℂ) ^ 2 * 1 := by
      push_cast at h1
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hrne) h2
  have hd : d * starRingEnd ℂ d = 1 := hunit 0 d hD_c
  have he : e * starRingEnd ℂ e = 1 := hunit 1 e hE_c
  have hf : f * starRingEnd ℂ f = 1 := hunit 2 f hF_c
  have hne_tp : ∀ (i j : Fin 3) (u v : ℂ), i ≠ j →
      toC (T.touchpoint ∅ i - I) = (r : ℂ) * u →
      toC (T.touchpoint ∅ j - I) = (r : ℂ) * v → u ≠ v := by
    intro i j u v hij hu hv heq
    rw [heq, ← hv] at hu
    have h2 : T.touchpoint ∅ i - I = T.touchpoint ∅ j - I := toC_injective hu
    exact hij (T.touchpoint_empty_injective (sub_left_inj.mp h2))
  have hde : d ≠ e := hne_tp 0 1 d e (by decide) hD_c hE_c
  have hef : e ≠ f := hne_tp 1 2 e f (by decide) hE_c hF_c
  have hfd : f ≠ d := hne_tp 2 0 f d (by decide) hF_c hD_c
  have htang_re : ∀ (i j : Fin 3) (u v : ℂ), j ≠ i →
      toC (T.points j - I) = (r : ℂ) * u →
      toC (T.touchpoint ∅ i - I) = (r : ℂ) * v →
      (u * starRingEnd ℂ v).re = 1 := by
    intro i j u v hji hu hv
    have ht := T.isTangentAt_insphere_touchpoint i
    have hmem : T.points j ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) := by
      rw [Simplex.range_faceOpposite_points]
      exact mem_affineSpan ℝ (Set.mem_image_of_mem _ (by simp [hji]))
    have horth := ht.inner_left_eq_zero_of_mem hmem
    simp only [Simplex.insphere_center, vsub_eq_sub] at horth
    have hdist : dist (T.touchpoint ∅ i) I = r := by
      rw [dist_comm]; exact T.dist_incenter i
    have hinner : inner ℝ (T.points j - I) (T.touchpoint ∅ i - I) = r ^ 2 := by
      have hsplit : T.points j - I = (T.points j - T.touchpoint ∅ i) + (T.touchpoint ∅ i - I) := by abel
      rw [hsplit, inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq, ← dist_eq_norm, hdist]
    rw [inner_eq_re_mul_conj, hu, hv, map_mul, Complex.conj_ofReal] at hinner
    have hmul : (r : ℂ) * u * ((r : ℂ) * starRingEnd ℂ v) =
        ((r ^ 2 : ℝ) : ℂ) * (u * starRingEnd ℂ v) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul] at hinner
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    nlinarith
  obtain ⟨h_epf, ha⟩ := vertex_formula_of_touchpoints he hf hef
    (htang_re 1 0 a e (by decide) hA_c hE_c) (htang_re 2 0 a f (by decide) hA_c hF_c)
  obtain ⟨h_fpd, hb⟩ := vertex_formula_of_touchpoints hf hd hfd
    (htang_re 2 1 b f (by decide) hB_c hF_c) (htang_re 0 1 b d (by decide) hB_c hD_c)
  obtain ⟨h_dpe, hc⟩ := vertex_formula_of_touchpoints hd he hde
    (htang_re 0 2 c d (by decide) hC_c hD_c) (htang_re 1 2 c e (by decide) hC_c hE_c)
  -- Define concurrence point P
  set P : ℝ² := I + ofC ((r : ℂ) * ((d + e + f) / 3))
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · -- P ∈ l1
    rw [hdx₁]
    exact line_DX_contains_centroid A B C I D r hr W₁ X₁ d e f a b c hB₁ hC₁ hT₁
      hD_c hA_c hB_c hC_c hd he hf hde hef hfd h_epf h_fpd h_dpe ha hb hc
  · -- P ∈ l2
    rw [hdx₂']
    have hP2 : P = I + ofC ((r : ℂ) * ((e + f + d) / 3)) := by
      simp only [P]; congr 3; ring
    rw [hP2]
    exact line_DX_contains_centroid B C A I E r hr W₂ X₂ e f d b c a hC₂ hA₂ hT₂
      hE_c hB_c hC_c hA_c he hf hd hef hfd hde h_fpd h_dpe h_epf hb hc ha
  · -- P ∈ l3
    rw [hdx₃']
    have hP3 : P = I + ofC ((r : ℂ) * ((f + d + e) / 3)) := by
      simp only [P]; congr 3; ring
    rw [hP3]
    exact line_DX_contains_centroid C A B I F r hr W₃ X₃ f d e c a b hA₃ hB₃ hT₃
      hF_c hC_c hA_c hB_c hf hd he hfd hde hef h_dpe h_epf h_fpd hc ha hb
  · -- P ∈ affineSpan ℝ {O, I}
    exact centroid_mem_OI A B C tri₁ I r hr d e f a b c hA_c hB_c hC_c
      hd he hf h_epf h_fpd h_dpe ha hb hc
