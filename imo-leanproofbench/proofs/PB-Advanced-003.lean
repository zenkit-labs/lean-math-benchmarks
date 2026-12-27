import Mathlib

/-
Let $ ABC $ be an acute triangle which is not an isosceles.Let $ I $ be the incenter and let $ \omega $ be the circumcircle of $ABC$. Let the intersections of lines $ AI $, $ BI $, and $ CI $ with $ BC $, $ CA $, and $ AB $ be $ D $, $ E $, and $ F $ respectively. Also, let $ \omega_A $ be the circle that lies inside $\angle BAC$, tangent to lines $ AB $ and $ AC $, and internally tangent to the circumcircle $ \omega $ at $ T_A $. Similarly, define $ T_B $ and $ T_C $ for points $ B $ and $ C $ respectively. Prove that there exist two points $ X $ and $ Y $ such that the circumcircles of triangles $ ADT_A $, $ BET_B $, and $ CFT_C $ all pass through $ X $ and $ Y $.
-/

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
open EuclideanGeometry Real InnerProductSpace Set Affine Simplex

/--
A helper predicate to define the point of tangency `T` of the `A`-mixtilinear incircle
with the circumcircle `ω`.
The `A`-mixtilinear incircle is the circle lying inside angle `A`, tangent to sides `AB` and `AC`,
and internally tangent to the circumcircle `ω`.
-/
def IsMixtilinearTouchPoint (A B C T : ℝ²) (ω : Sphere ℝ²) : Prop :=
  ∃ (c : Sphere ℝ²),
    -- The circle c is tangent to lines AB and AC
    c.IsTangent (affineSpan ℝ {A, B}) ∧
    c.IsTangent (affineSpan ℝ {A, C}) ∧
    c.IsIntTangentAt ω T

section Helpers

private def det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private def rot90 (v : ℝ²) : ℝ² :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![-v 1, v 0]

private lemma inner_r2 (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma dist_sq_r2 (P Q : ℝ²) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_r2]
  change (P 0 - Q 0) * (P 0 - Q 0) + (P 1 - Q 1) * (P 1 - Q 1) = _
  ring

private lemma eq_of_sq_eq_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  have hfac : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith only [h1]
  · linarith only [h2, hx, hy]

private lemma lagrange_det2 (u v : ℝ²) :
    det2 u v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_r2, inner_r2, inner_r2]
  dsimp [det2]
  ring

private lemma det2_cyclic (A B C : ℝ²) :
    det2 (B - A) (C - A) = det2 (C - B) (A - B) := by
  dsimp [det2]
  change (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) =
    (C 0 - B 0) * (A 1 - B 1) - (C 1 - B 1) * (A 0 - B 0)
  ring

private lemma det2_ne_zero_of_tri {A B C : ℝ²} (tri : AffineIndependent ℝ ![A, B, C]) :
    det2 (B - A) (C - A) ≠ 0 := by
  intro hdet
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] (0 : Fin 3)).mp tri
  have hBA_ne : B - A ≠ 0 := by
    intro h
    have := tri.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
    exact this (sub_eq_zero.mp h)
  have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    fin_cases i
    · exact absurd rfl hi
    · left; rfl
    · right; rfl
  by_cases h0 : (B - A) 0 = 0
  · have h1 : (B - A) 1 ≠ 0 := by
      intro h1
      apply hBA_ne
      ext k; fin_cases k
      · exact h0
      · exact h1
    let g : {i : Fin 3 // i ≠ 0} → ℝ := fun i => if i.1 = 1 then -(C - A) 1 else (B - A) 1
    have hsum : ∑ i : {i : Fin 3 // i ≠ 0}, g i • (![A, B, C] i.1 -ᵥ ![A, B, C] 0) = 0 := by
      rw [huniv, Finset.sum_pair (by decide)]
      ext k; fin_cases k
      · simp only [g, ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, Fin.zero_eta, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vsub_eq_sub]
        dsimp [det2] at hdet
        change -(C 1 - A 1) * (B 0 - A 0) + (B 1 - A 1) * (C 0 - A 0) = 0
        linarith only [hdet]
      · simp only [g, ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, Fin.mk_one, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vsub_eq_sub]
        change -(C 1 - A 1) * (B 1 - A 1) + (B 1 - A 1) * (C 1 - A 1) = 0
        ring
    have h2 := (Fintype.linearIndependent_iff.mp hlin g hsum) ⟨2, by decide⟩
    simp only [g, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h2
    exact h1 h2
  · let g : {i : Fin 3 // i ≠ 0} → ℝ := fun i => if i.1 = 1 then -(C - A) 0 else (B - A) 0
    have hsum : ∑ i : {i : Fin 3 // i ≠ 0}, g i • (![A, B, C] i.1 -ᵥ ![A, B, C] 0) = 0 := by
      rw [huniv, Finset.sum_pair (by decide)]
      ext k; fin_cases k
      · simp only [g, ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, Fin.zero_eta, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vsub_eq_sub]
        change -(C 0 - A 0) * (B 0 - A 0) + (B 0 - A 0) * (C 0 - A 0) = 0
        ring
      · simp only [g, ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, Fin.mk_one, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vsub_eq_sub]
        dsimp [det2] at hdet
        change -(C 0 - A 0) * (B 1 - A 1) + (B 0 - A 0) * (C 1 - A 1) = 0
        linarith only [hdet]
    have h2 := (Fintype.linearIndependent_iff.mp hlin g hsum) ⟨2, by decide⟩
    simp only [g, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h2
    exact h0 h2

private lemma mem_line_iff_exists_smul {P Q R : ℝ²} :
    R ∈ affineSpan ℝ {P, Q} ↔ ∃ t : ℝ, R - Q = t • (P - Q) := by
  have h : R = (R - Q) +ᵥ Q := by simp [vadd_eq_add]
  conv_lhs => rw [h]
  rw [vadd_right_mem_affineSpan_pair]
  simp [vsub_eq_sub, eq_comm]

private noncomputable def baryB (A B C Z : ℝ²) : ℝ := det2 (Z - A) (C - A) / det2 (B - A) (C - A)
private noncomputable def baryC (A B C Z : ℝ²) : ℝ := det2 (B - A) (Z - A) / det2 (B - A) (C - A)
private noncomputable def baryA (A B C Z : ℝ²) : ℝ := 1 - baryB A B C Z - baryC A B C Z

private lemma bary_sum (A B C Z : ℝ²) :
    baryA A B C Z + baryB A B C Z + baryC A B C Z = 1 := by
  dsimp [baryA]; ring

private lemma bary_decomp {A B C : ℝ²} (hD : det2 (B - A) (C - A) ≠ 0) (Z : ℝ²) :
    Z = baryA A B C Z • A + baryB A B C Z • B + baryC A B C Z • C := by
  set D := det2 (B - A) (C - A)
  have hbB : D * baryB A B C Z = det2 (Z - A) (C - A) := mul_div_cancel₀ _ hD
  have hbC : D * baryC A B C Z = det2 (B - A) (Z - A) := mul_div_cancel₀ _ hD
  have hbA : baryA A B C Z = 1 - baryB A B C Z - baryC A B C Z := rfl
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hmul : D * (Z 0 - (baryA A B C Z * A 0 + baryB A B C Z * B 0 + baryC A B C Z * C 0)) = 0 := by
      rw [hbA]
      have h1 : D * (Z 0 - ((1 - baryB A B C Z - baryC A B C Z) * A 0 +
          baryB A B C Z * B 0 + baryC A B C Z * C 0)) =
          D * (Z 0 - A 0) - (D * baryB A B C Z) * (B 0 - A 0) -
          (D * baryC A B C Z) * (C 0 - A 0) := by ring
      rw [h1, hbB, hbC]
      dsimp [D, det2]
      change ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) * (Z 0 - A 0) -
        ((Z 0 - A 0) * (C 1 - A 1) - (Z 1 - A 1) * (C 0 - A 0)) * (B 0 - A 0) -
        ((B 0 - A 0) * (Z 1 - A 1) - (B 1 - A 1) * (Z 0 - A 0)) * (C 0 - A 0) = 0
      ring
    linarith only [(mul_eq_zero.mp hmul).resolve_left hD]
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hmul : D * (Z 1 - (baryA A B C Z * A 1 + baryB A B C Z * B 1 + baryC A B C Z * C 1)) = 0 := by
      rw [hbA]
      have h1 : D * (Z 1 - ((1 - baryB A B C Z - baryC A B C Z) * A 1 +
          baryB A B C Z * B 1 + baryC A B C Z * C 1)) =
          D * (Z 1 - A 1) - (D * baryB A B C Z) * (B 1 - A 1) -
          (D * baryC A B C Z) * (C 1 - A 1) := by ring
      rw [h1, hbB, hbC]
      dsimp [D, det2]
      change ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) * (Z 1 - A 1) -
        ((Z 0 - A 0) * (C 1 - A 1) - (Z 1 - A 1) * (C 0 - A 0)) * (B 1 - A 1) -
        ((B 0 - A 0) * (Z 1 - A 1) - (B 1 - A 1) * (Z 0 - A 0)) * (C 1 - A 1) = 0
      ring
    linarith only [(mul_eq_zero.mp hmul).resolve_left hD]

private lemma bary_unique {A B C Z : ℝ²} (hD : det2 (B - A) (C - A) ≠ 0)
    {u v w : ℝ} (hsum : u + v + w = 1) (hZ : Z = u • A + v • B + w • C) :
    baryA A B C Z = u ∧ baryB A B C Z = v ∧ baryC A B C Z = w := by
  have hZA : Z - A = v • (B - A) + w • (C - A) := by
    rw [hZ, show u = 1 - v - w by linarith]; module
  have hv : baryB A B C Z = v := by
    dsimp only [baryB]
    rw [div_eq_iff hD, hZA]
    dsimp [det2]
    change (v * (B 0 - A 0) + w * (C 0 - A 0)) * (C 1 - A 1) -
      (v * (B 1 - A 1) + w * (C 1 - A 1)) * (C 0 - A 0) =
      v * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0))
    ring
  have hw : baryC A B C Z = w := by
    dsimp only [baryC]
    rw [div_eq_iff hD, hZA]
    dsimp [det2]
    change (B 0 - A 0) * (v * (B 1 - A 1) + w * (C 1 - A 1)) -
      (B 1 - A 1) * (v * (B 0 - A 0) + w * (C 0 - A 0)) =
      w * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0))
    ring
  refine ⟨?_, hv, hw⟩
  dsimp [baryA]; linarith

private lemma bary_cyclic {A B C : ℝ²} (hD : det2 (B - A) (C - A) ≠ 0) (Z : ℝ²) :
    baryA B C A Z = baryB A B C Z ∧
    baryB B C A Z = baryC A B C Z ∧
    baryC B C A Z = baryA A B C Z := by
  have hD' : det2 (C - B) (A - B) ≠ 0 := by rw [← det2_cyclic]; exact hD
  have hZ := bary_decomp hD Z
  have hsum : baryB A B C Z + baryC A B C Z + baryA A B C Z = 1 := by
    linarith [bary_sum A B C Z]
  have hZ' : Z = baryB A B C Z • B + baryC A B C Z • C + baryA A B C Z • A := by
    conv_lhs => rw [hZ]
    abel
  exact bary_unique hD' hsum hZ'

private lemma bary_lineMap (A B C P Q : ℝ²) (t : ℝ) :
    let Z := (1 - t) • P + t • Q
    baryA A B C Z = (1 - t) * baryA A B C P + t * baryA A B C Q ∧
    baryB A B C Z = (1 - t) * baryB A B C P + t * baryB A B C Q ∧
    baryC A B C Z = (1 - t) * baryC A B C P + t * baryC A B C Q := by
  dsimp only
  have hB : baryB A B C ((1 - t) • P + t • Q) = (1 - t) * baryB A B C P + t * baryB A B C Q := by
    dsimp [baryB, det2]
    change (((1 - t) * P 0 + t * Q 0 - A 0) * (C 1 - A 1) -
      ((1 - t) * P 1 + t * Q 1 - A 1) * (C 0 - A 0)) /
      ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) =
      (1 - t) * (((P 0 - A 0) * (C 1 - A 1) - (P 1 - A 1) * (C 0 - A 0)) /
        ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0))) +
      t * (((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) /
        ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)))
    ring
  have hC : baryC A B C ((1 - t) • P + t • Q) = (1 - t) * baryC A B C P + t * baryC A B C Q := by
    dsimp [baryC, det2]
    change ((B 0 - A 0) * ((1 - t) * P 1 + t * Q 1 - A 1) -
      (B 1 - A 1) * ((1 - t) * P 0 + t * Q 0 - A 0)) /
      ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) =
      (1 - t) * (((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) /
        ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0))) +
      t * (((B 0 - A 0) * (Q 1 - A 1) - (B 1 - A 1) * (Q 0 - A 0)) /
        ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)))
    ring
  refine ⟨?_, hB, hC⟩
  dsimp [baryA]; linarith

-- Master barycentric distance-squared identity
private lemma dist_sq_bary {A B C : ℝ²} (hD : det2 (B - A) (C - A) ≠ 0) (Z O₀ : ℝ²) :
    let u := baryA A B C Z
    let v := baryB A B C Z
    let w := baryC A B C Z
    dist Z O₀ ^ 2 = u * dist A O₀ ^ 2 + v * dist B O₀ ^ 2 + w * dist C O₀ ^ 2 -
      (dist B C ^ 2 * v * w + dist C A ^ 2 * w * u + dist A B ^ 2 * u * v) := by
  dsimp only
  set u := baryA A B C Z
  set v := baryB A B C Z
  set w := baryC A B C Z
  have hsum : u + v + w = 1 := bary_sum A B C Z
  have hZ : Z = u • A + v • B + w • C := bary_decomp hD Z
  rw [dist_sq_r2 Z O₀, dist_sq_r2 A O₀, dist_sq_r2 B O₀, dist_sq_r2 C O₀,
    dist_sq_r2 B C, dist_sq_r2 C A, dist_sq_r2 A B]
  have hZ0 : Z 0 = u * A 0 + v * B 0 + w * C 0 := by
    simpa using congr_arg (fun p : ℝ² => p 0) hZ
  have hZ1 : Z 1 = u * A 1 + v * B 1 + w * C 1 := by
    simpa using congr_arg (fun p : ℝ² => p 1) hZ
  have hu : u = 1 - v - w := by linarith only [hsum]
  rw [hZ0, hZ1, hu]
  ring

private lemma heron_det2_sq (A B C : ℝ²) :
    4 * det2 (B - A) (C - A) ^ 2 =
      4 * dist A B ^ 2 * dist C A ^ 2 -
        (dist C A ^ 2 + dist A B ^ 2 - dist B C ^ 2) ^ 2 := by
  rw [dist_sq_r2 A B, dist_sq_r2 C A, dist_sq_r2 B C]
  dsimp [det2]
  ring

private lemma heron_semiperim (A B C : ℝ²) :
    let a := dist B C; let b := dist C A; let c := dist A B; let s := (a + b + c) / 2
    4 * det2 (B - A) (C - A) ^ 2 = 16 * s * (s - a) * (s - b) * (s - c) := by
  dsimp only
  rw [heron_det2_sq]
  ring

private lemma semiperim_sub_pos {A B C : ℝ²} (hD : det2 (B - A) (C - A) ≠ 0) :
    let a := dist B C; let b := dist C A; let c := dist A B; let s := (a + b + c) / 2
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < s - a ∧ 0 < s - b ∧ 0 < s - c := by
  dsimp only
  set a := dist B C; set b := dist C A; set c := dist A B; set s := (a + b + c) / 2
  have hH : 4 * det2 (B - A) (C - A) ^ 2 = 16 * s * (s - a) * (s - b) * (s - c) :=
    heron_semiperim A B C
  have hpos : 0 < 16 * s * (s - a) * (s - b) * (s - c) := by
    rw [← hH]; positivity
  have hsa : 0 ≤ s - a := by
    have := dist_triangle B A C
    rw [dist_comm B A, dist_comm A C] at this
    dsimp [s, a, b, c]; linarith
  have hsb : 0 ≤ s - b := by
    have := dist_triangle C B A
    rw [dist_comm C B, dist_comm B A] at this
    dsimp [s, a, b, c]; linarith
  have hsc : 0 ≤ s - c := by
    have := dist_triangle A C B
    rw [dist_comm A C, dist_comm C B] at this
    dsimp [s, a, b, c]; linarith
  have hs0 : 0 ≤ s := by dsimp [s, a, b, c]; positivity
  have hsa_pos : 0 < s - a := lt_of_le_of_ne hsa (fun h => by rw [← h] at hpos; norm_num at hpos)
  have hsb_pos : 0 < s - b := lt_of_le_of_ne hsb (fun h => by rw [← h] at hpos; norm_num at hpos)
  have hsc_pos : 0 < s - c := lt_of_le_of_ne hsc (fun h => by rw [← h] at hpos; norm_num at hpos)
  refine ⟨?_, ?_, ?_, hsa_pos, hsb_pos, hsc_pos⟩ <;> (dsimp [s] at *; linarith)

-- Circumcenter barycentric coordinates and circumradius formula
private lemma circumcircle_bary_and_radius {A B C : ℝ²} {ω : Sphere ℝ²}
    (hD : det2 (B - A) (C - A) ≠ 0) (hA : A ∈ ω) (hB : B ∈ ω) (hC : C ∈ ω) :
    let a := dist B C; let b := dist C A; let c := dist A B
    let D2 := det2 (B - A) (C - A) ^ 2
    4 * D2 * baryB A B C ω.center = b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2) ∧
    4 * D2 * baryC A B C ω.center = c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2) ∧
    4 * D2 * ω.radius ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by
  dsimp only
  set a := dist B C; set b := dist C A; set c := dist A B
  set O := ω.center; set R := ω.radius; set D2 := det2 (B - A) (C - A) ^ 2
  set vO := baryB A B C O; set wO := baryC A B C O
  have hR_A : dist A O ^ 2 = R ^ 2 := by rw [mem_sphere.mp hA]
  have hR_B : dist B O ^ 2 = R ^ 2 := by rw [mem_sphere.mp hB]
  have hR_C : dist C O ^ 2 = R ^ 2 := by rw [mem_sphere.mp hC]
  have hOA_decomp : O - A = vO • (B - A) + wO • (C - A) := by
    have hO := bary_decomp hD O
    have hsum := bary_sum A B C O
    rw [hO, show baryA A B C O = 1 - vO - wO by linarith]
    module
  have hdot_BC : 2 * inner ℝ (B - A) (C - A) = c ^ 2 + b ^ 2 - a ^ 2 := by
    rw [inner_r2, dist_sq_r2 A B, dist_sq_r2 C A, dist_sq_r2 B C]
    change 2 * ((B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1)) = _
    ring
  have hdot_BA : 2 * inner ℝ (B - A) (O - A) = c ^ 2 := by
    have h1 : dist B O ^ 2 = dist A O ^ 2 := by rw [hR_B, hR_A]
    rw [dist_sq_r2 B O, dist_sq_r2 A O] at h1
    rw [inner_r2, dist_sq_r2 A B]
    change 2 * ((B 0 - A 0) * (O 0 - A 0) + (B 1 - A 1) * (O 1 - A 1)) = _
    linear_combination -h1
  have hdot_CA : 2 * inner ℝ (C - A) (O - A) = b ^ 2 := by
    have h1 : dist C O ^ 2 = dist A O ^ 2 := by rw [hR_C, hR_A]
    rw [dist_sq_r2 C O, dist_sq_r2 A O] at h1
    rw [inner_r2, dist_sq_r2 C A]
    change 2 * ((C 0 - A 0) * (O 0 - A 0) + (C 1 - A 1) * (O 1 - A 1)) = _
    linear_combination -h1
  have hBB : inner ℝ (B - A) (B - A) = c ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm]
  have hCC : inner ℝ (C - A) (C - A) = b ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
  have heq1 : 2 * c ^ 2 * vO + (b ^ 2 + c ^ 2 - a ^ 2) * wO = c ^ 2 := by
    rw [hOA_decomp, inner_add_right, inner_smul_right, inner_smul_right, hBB] at hdot_BA
    linear_combination hdot_BA - wO * hdot_BC
  have heq2 : (b ^ 2 + c ^ 2 - a ^ 2) * vO + 2 * b ^ 2 * wO = b ^ 2 := by
    rw [hOA_decomp, inner_add_right, inner_smul_right, inner_smul_right, hCC,
      real_inner_comm] at hdot_CA
    linear_combination hdot_CA - vO * hdot_BC
  have hH : 4 * D2 = 4 * c ^ 2 * b ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
    have := heron_det2_sq A B C
    dsimp [D2, a, b, c] at this ⊢
    linear_combination this
  have hvO : 4 * D2 * vO = b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2) := by
    linear_combination 2 * b ^ 2 * heq1 - (b ^ 2 + c ^ 2 - a ^ 2) * heq2 + vO * hH
  have hwO : 4 * D2 * wO = c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2) := by
    linear_combination 2 * c ^ 2 * heq2 - (b ^ 2 + c ^ 2 - a ^ 2) * heq1 + wO * hH
  refine ⟨hvO, hwO, ?_⟩
  have hpowO := dist_sq_bary hD O O
  simp only [dist_self, zero_pow (by norm_num : 2 ≠ 0)] at hpowO
  rw [hR_A, hR_B, hR_C] at hpowO
  have hR_eq : R ^ 2 = a ^ 2 * vO * wO + b ^ 2 * wO * (1 - vO - wO) + c ^ 2 * (1 - vO - wO) * vO := by
    have hsum := bary_sum A B C O
    have hu : baryA A B C O = 1 - vO - wO := by linarith only [hsum]
    rw [hu] at hpowO
    dsimp [a, b, c, vO, wO] at hpowO ⊢
    linear_combination -hpowO
  have h4D2_ne : 4 * D2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hD)
  have hmul : (4 * D2) * (4 * D2 * R ^ 2 - a ^ 2 * b ^ 2 * c ^ 2) = 0 := by
    have h1 : (4 * D2) ^ 2 * (a ^ 2 * vO * wO + b ^ 2 * wO * (1 - vO - wO) +
        c ^ 2 * (1 - vO - wO) * vO) =
        a ^ 2 * (4 * D2 * vO) * (4 * D2 * wO) +
        b ^ 2 * (4 * D2 * wO) * (4 * D2 - 4 * D2 * vO - 4 * D2 * wO) +
        c ^ 2 * (4 * D2 - 4 * D2 * vO - 4 * D2 * wO) * (4 * D2 * vO) := by ring
    rw [hvO, hwO, hH] at h1
    have h2 : a ^ 2 * (b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2)) * (c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2)) +
        b ^ 2 * (c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2)) *
          (4 * c ^ 2 * b ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 -
            b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2) - c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2)) +
        c ^ 2 * (4 * c ^ 2 * b ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 -
            b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2) - c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2)) *
          (b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2)) =
        (4 * c ^ 2 * b ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2) * (a ^ 2 * b ^ 2 * c ^ 2) := by ring
    rw [h2, ← hH] at h1
    linear_combination (4 * D2) ^ 2 * hR_eq + h1
  linarith only [(mul_eq_zero.mp hmul).resolve_left h4D2_ne]

-- Key algebraic elimination of the 3 forbidden sign combinations for IsMixtilinearTouchPoint
private lemma mixtilinear_sign_excl
    (a b c x y z lam V W : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : a = y + z) (hb : b = z + x) (hc : c = x + y)
    (hlam : 0 < lam)
    (heq : lam * (b ^ 2 * W + c ^ 2 * V) = (b ^ 2 * W + c ^ 2 * V) * (V + W) - a ^ 2 * V * W) :
    ¬ ((V = 4 * b ^ 2 * x * z ∧ W = -4 * c ^ 2 * (x + y + z) * z) ∨
       (V = -4 * b ^ 2 * (x + y + z) * y ∧ W = 4 * c ^ 2 * x * y) ∨
       (V = -4 * b ^ 2 * (x + y + z) * y ∧ W = -4 * c ^ 2 * (x + y + z) * z)) := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · have hden : b ^ 2 * (-4 * c ^ 2 * (x + y + z) * z) + c ^ 2 * (4 * b ^ 2 * x * z) =
        -4 * a * b ^ 2 * c ^ 2 * z := by rw [ha]; ring
    have hnum : (b ^ 2 * (-4 * c ^ 2 * (x + y + z) * z) + c ^ 2 * (4 * b ^ 2 * x * z)) *
        (4 * b ^ 2 * x * z + -4 * c ^ 2 * (x + y + z) * z) -
        a ^ 2 * (4 * b ^ 2 * x * z) * (-4 * c ^ 2 * (x + y + z) * z) =
        16 * a * b ^ 2 * c ^ 2 * z ^ 2 * y * (4 * x ^ 2 + 4 * x * y + y ^ 2 + 4 * x * z + y * z) := by
      rw [ha, hb, hc]; ring
    rw [hnum, hden] at heq
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hc_pos : 0 < c := by linarith
    have hlhs : lam * (-4 * a * b ^ 2 * c ^ 2 * z) < 0 := by
      have : 0 < lam * (4 * a * b ^ 2 * c ^ 2 * z) := by positivity
      linarith
    have hrhs : 0 < 16 * a * b ^ 2 * c ^ 2 * z ^ 2 * y *
        (4 * x ^ 2 + 4 * x * y + y ^ 2 + 4 * x * z + y * z) := by positivity
    linarith
  · have hden : b ^ 2 * (4 * c ^ 2 * x * y) + c ^ 2 * (-4 * b ^ 2 * (x + y + z) * y) =
        -4 * a * b ^ 2 * c ^ 2 * y := by rw [ha]; ring
    have hnum : (b ^ 2 * (4 * c ^ 2 * x * y) + c ^ 2 * (-4 * b ^ 2 * (x + y + z) * y)) *
        (-4 * b ^ 2 * (x + y + z) * y + 4 * c ^ 2 * x * y) -
        a ^ 2 * (-4 * b ^ 2 * (x + y + z) * y) * (4 * c ^ 2 * x * y) =
        16 * a * b ^ 2 * c ^ 2 * y ^ 2 * z * (4 * x ^ 2 + 4 * x * z + z ^ 2 + 4 * x * y + y * z) := by
      rw [ha, hb, hc]; ring
    rw [hnum, hden] at heq
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hc_pos : 0 < c := by linarith
    have hlhs : lam * (-4 * a * b ^ 2 * c ^ 2 * y) < 0 := by
      have : 0 < lam * (4 * a * b ^ 2 * c ^ 2 * y) := by positivity
      linarith
    have hrhs : 0 < 16 * a * b ^ 2 * c ^ 2 * y ^ 2 * z *
        (4 * x ^ 2 + 4 * x * z + z ^ 2 + 4 * x * y + y * z) := by positivity
    linarith
  · have hden : b ^ 2 * (-4 * c ^ 2 * (x + y + z) * z) + c ^ 2 * (-4 * b ^ 2 * (x + y + z) * y) =
        -4 * a * b ^ 2 * c ^ 2 * (x + y + z) := by rw [ha]; ring
    have hnum : (b ^ 2 * (-4 * c ^ 2 * (x + y + z) * z) + c ^ 2 * (-4 * b ^ 2 * (x + y + z) * y)) *
        (-4 * b ^ 2 * (x + y + z) * y + -4 * c ^ 2 * (x + y + z) * z) -
        a ^ 2 * (-4 * b ^ 2 * (x + y + z) * y) * (-4 * c ^ 2 * (x + y + z) * z) =
        16 * a * b ^ 2 * c ^ 2 * (x + y + z) ^ 2 * x * (x * y + x * z + 4 * y * z) := by
      rw [ha, hb, hc]; ring
    rw [hnum, hden] at heq
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hc_pos : 0 < c := by linarith
    have hlhs : lam * (-4 * a * b ^ 2 * c ^ 2 * (x + y + z)) < 0 := by
      have : 0 < lam * (4 * a * b ^ 2 * c ^ 2 * (x + y + z)) := by positivity
      linarith
    have hrhs : 0 < 16 * a * b ^ 2 * c ^ 2 * (x + y + z) ^ 2 * x *
        (x * y + x * z + 4 * y * z) := by positivity
    linarith

-- Main mixtilinear characterization: every T satisfying IsMixtilinearTouchPoint lies on ω
-- and satisfies c^2*(s-b)*v_T = b^2*(s-c)*w_T (covers both true touchpoint and radius-0 T = A!).
private lemma mixtilinear_bary_eq {A B C T : ℝ²} {ω : Sphere ℝ²}
    (hD : det2 (B - A) (C - A) ≠ 0) (hA : A ∈ ω) (hB : B ∈ ω) (hC : C ∈ ω)
    (hT : IsMixtilinearTouchPoint A B C T ω) :
    let a := dist B C; let b := dist C A; let c := dist A B; let s := (a + b + c) / 2
    T ∈ ω ∧ c ^ 2 * (s - b) * baryB A B C T = b ^ 2 * (s - c) * baryC A B C T := by
  dsimp only
  set a := dist B C; set b := dist C A; set c := dist A B; set s := (a + b + c) / 2
  obtain ⟨ha_pos, hb_pos, hc_pos, hx_pos, hy_pos, hz_pos⟩ := semiperim_sub_pos hD
  rcases hT with ⟨cmix, htanAB, htanAC, hint⟩
  refine ⟨hint.mem_right, ?_⟩
  set O := ω.center; set R := ω.radius
  set K := cmix.center; set ρ := cmix.radius
  have hR_nonneg : 0 ≤ R := ω.radius_nonneg_of_mem hA
  have hρ_nonneg : 0 ≤ ρ := cmix.radius_nonneg_of_mem hint.mem_left
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hK_line⟩ := hint.wbtw
  rw [AffineMap.lineMap_apply_module] at hK_line
  change (1 - τ) • O + τ • T = K at hK_line
  have hρ_eq : ρ = (1 - τ) * R := by
    have hKT : T - K = (1 - τ) • (T - O) := by
      rw [← hK_line]; module
    have hd : dist T K = (1 - τ) * dist T O := by
      rw [dist_eq_norm, dist_eq_norm, hKT, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hTK_mem : dist T K = ρ := mem_sphere.mp hint.mem_left
    have hTO_mem : dist T O = R := mem_sphere.mp hint.mem_right
    rw [hTK_mem, hTO_mem] at hd
    exact hd
  -- Edge case 1: τ = 1 (radius-0 degenerate circle at A)
  by_cases hτ_one : τ = 1
  · have hρ0 : ρ = 0 := by rw [hρ_eq, hτ_one]; ring
    have hTK : T = K := by
      rw [← hK_line, hτ_one]; simp
    obtain ⟨PB, hPB⟩ := htanAB
    obtain ⟨PC, hPC⟩ := htanAC
    have hPB_eq : PB = K := by
      have hd : dist PB K = ρ := mem_sphere.mp hPB.mem_sphere
      rw [hρ0] at hd
      exact dist_eq_zero.mp hd
    have hPC_eq : PC = K := by
      have hd : dist PC K = ρ := mem_sphere.mp hPC.mem_sphere
      rw [hρ0] at hd
      exact dist_eq_zero.mp hd
    have hT_AB : T ∈ affineSpan ℝ ({B, A} : Set ℝ²) := by
      rw [Set.pair_comm, hTK, ← hPB_eq]; exact hPB.mem_space
    have hT_AC : T ∈ affineSpan ℝ ({C, A} : Set ℝ²) := by
      rw [Set.pair_comm, hTK, ← hPC_eq]; exact hPC.mem_space
    obtain ⟨t1, ht1⟩ := mem_line_iff_exists_smul.mp hT_AB
    obtain ⟨t2, ht2⟩ := mem_line_iff_exists_smul.mp hT_AC
    have hC0 : baryC A B C T = 0 := by
      dsimp only [baryC]; rw [ht1]; dsimp [det2]
      change ((B 0 - A 0) * (t1 * (B 1 - A 1)) - (B 1 - A 1) * (t1 * (B 0 - A 0))) / _ = 0
      ring
    have hB0 : baryB A B C T = 0 := by
      dsimp only [baryB]; rw [ht2]; dsimp [det2]
      change ((t2 * (C 0 - A 0)) * (C 1 - A 1) - (t2 * (C 1 - A 1)) * (C 0 - A 0)) / _ = 0
      ring
    rw [hB0, hC0]; ring
  -- Edge case 2: τ = 0 (cmix = ω, impossible since ω meets AB at two distinct points A ≠ B)
  by_cases hτ_zero : τ = 0
  · exfalso
    have hKO : K = O := by rw [← hK_line, hτ_zero]; simp
    have hρR : ρ = R := by rw [hρ_eq, hτ_zero]; ring
    have hcmix_eq : cmix = ω := by
      cases cmix; cases ω; dsimp [K, O, ρ, R] at hKO hρR; simp [hKO, hρR]
    rw [hcmix_eq] at htanAB
    obtain ⟨PB, hPB⟩ := htanAB
    have hA_eq := hPB.eq_of_mem_of_mem hA (subset_affineSpan ℝ _ (by simp))
    have hB_eq := hPB.eq_of_mem_of_mem hB (subset_affineSpan ℝ _ (by simp))
    have hAB : A = B := hA_eq.trans hB_eq.symm
    have hdist0 : dist A B = 0 := by rw [hAB, dist_self]
    linarith [hc_pos]
  -- Main case: 0 < τ < 1
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_zero)
  have hτ_lt1 : τ < 1 := lt_of_le_of_ne hτ1 hτ_one
  have h1τ_pos : 0 < 1 - τ := by linarith
  -- Tangency to AB gives (det2 (B - A) (K - A))^2 = c^2 * ρ^2
  obtain ⟨PB, hPB⟩ := htanAB
  have hPB_AB : PB ∈ affineSpan ℝ ({B, A} : Set ℝ²) := by
    rw [Set.pair_comm]; exact hPB.mem_space
  obtain ⟨tB, htB⟩ := mem_line_iff_exists_smul.mp hPB_AB
  have hdet_AB : det2 (B - A) (K - A) = det2 (B - A) (K - PB) := by
    have hsub : K - A = (K - PB) + tB • (B - A) := by
      rw [← htB]; abel
    rw [hsub]; dsimp [det2]
    change (B 0 - A 0) * ((K 1 - PB 1) + tB * (B 1 - A 1)) -
      (B 1 - A 1) * ((K 0 - PB 0) + tB * (B 0 - A 0)) =
      (B 0 - A 0) * (K 1 - PB 1) - (B 1 - A 1) * (K 0 - PB 0)
    ring
  have horth_AB : inner ℝ (B - A) (K - PB) = 0 := by
    have h1 := hPB.inner_left_eq_zero_of_mem (subset_affineSpan ℝ _ (by simp : B ∈ ({A, B} : Set ℝ²)))
    have h2 := hPB.inner_left_eq_zero_of_mem (subset_affineSpan ℝ _ (by simp : A ∈ ({A, B} : Set ℝ²)))
    have hsub : inner ℝ ((B -ᵥ PB) - (A -ᵥ PB)) (PB -ᵥ K) = 0 := by
      rw [inner_sub_left, h1, h2, sub_zero]
    rw [vsub_sub_vsub_cancel_right, vsub_eq_sub, vsub_eq_sub] at hsub
    have hneg : K - PB = -(PB - K) := by abel
    rw [hneg, inner_neg_right, hsub, neg_zero]
  have hsq_AB : det2 (B - A) (K - A) ^ 2 = c ^ 2 * ρ ^ 2 := by
    rw [hdet_AB]
    have hlag := lagrange_det2 (B - A) (K - PB)
    rw [horth_AB, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hlag
    rw [hlag, ← dist_eq_norm, ← dist_eq_norm, dist_comm B A, dist_comm K PB,
      mem_sphere.mp hPB.mem_sphere]
  -- Tangency to AC gives (det2 (K - A) (C - A))^2 = b^2 * ρ^2
  obtain ⟨PC, hPC⟩ := htanAC
  have hPC_AC : PC ∈ affineSpan ℝ ({C, A} : Set ℝ²) := by
    rw [Set.pair_comm]; exact hPC.mem_space
  obtain ⟨tC, htC⟩ := mem_line_iff_exists_smul.mp hPC_AC
  have hdet_AC : det2 (K - A) (C - A) = det2 (K - PC) (C - A) := by
    have hsub : K - A = (K - PC) + tC • (C - A) := by
      rw [← htC]; abel
    rw [hsub]; dsimp [det2]
    change ((K 0 - PC 0) + tC * (C 0 - A 0)) * (C 1 - A 1) -
      ((K 1 - PC 1) + tC * (C 1 - A 1)) * (C 0 - A 0) =
      (K 0 - PC 0) * (C 1 - A 1) - (K 1 - PC 1) * (C 0 - A 0)
    ring
  have horth_AC : inner ℝ (K - PC) (C - A) = 0 := by
    have h1 := hPC.inner_left_eq_zero_of_mem (subset_affineSpan ℝ _ (by simp : C ∈ ({A, C} : Set ℝ²)))
    have h2 := hPC.inner_left_eq_zero_of_mem (subset_affineSpan ℝ _ (by simp : A ∈ ({A, C} : Set ℝ²)))
    have hsub : inner ℝ ((C -ᵥ PC) - (A -ᵥ PC)) (PC -ᵥ K) = 0 := by
      rw [inner_sub_left, h1, h2, sub_zero]
    rw [vsub_sub_vsub_cancel_right, vsub_eq_sub, vsub_eq_sub] at hsub
    rw [real_inner_comm]
    have hneg : K - PC = -(PC - K) := by abel
    rw [hneg, inner_neg_right, hsub, neg_zero]
  have hsq_AC : det2 (K - A) (C - A) ^ 2 = b ^ 2 * ρ ^ 2 := by
    rw [hdet_AC]
    have hlag := lagrange_det2 (K - PC) (C - A)
    rw [horth_AC, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hlag
    rw [hlag, ← dist_eq_norm, ← dist_eq_norm, dist_comm K PC,
      mem_sphere.mp hPC.mem_sphere]
    ring
  -- Convert to 4 * D2 * baryB K and 4 * D2 * baryC K
  set D2 := det2 (B - A) (C - A) ^ 2
  have hD2_pos : 0 < D2 := sq_pos_of_ne_zero hD
  obtain ⟨hvO, hwO, hR2⟩ := circumcircle_bary_and_radius hD hA hB hC
  have hvK_sq : (4 * D2 * baryB A B C K) ^ 2 = ((1 - τ) * (2 * c * a * b ^ 2)) ^ 2 := by
    have h1 : baryB A B C K ^ 2 * D2 = b ^ 2 * ρ ^ 2 := by
      dsimp [baryB, D2]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]; exact hsq_AC
    calc (4 * D2 * baryB A B C K) ^ 2
        = 16 * D2 * (baryB A B C K ^ 2 * D2) := by ring
      _ = 16 * D2 * (b ^ 2 * ρ ^ 2) := by rw [h1]
      _ = 4 * b ^ 2 * (1 - τ) ^ 2 * (4 * D2 * R ^ 2) := by rw [hρ_eq]; ring
      _ = 4 * b ^ 2 * (1 - τ) ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) := by rw [hR2]
      _ = ((1 - τ) * (2 * c * a * b ^ 2)) ^ 2 := by ring
  have hwK_sq : (4 * D2 * baryC A B C K) ^ 2 = ((1 - τ) * (2 * a * b * c ^ 2)) ^ 2 := by
    have h1 : baryC A B C K ^ 2 * D2 = c ^ 2 * ρ ^ 2 := by
      dsimp [baryC, D2]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]; exact hsq_AB
    calc (4 * D2 * baryC A B C K) ^ 2
        = 16 * D2 * (baryC A B C K ^ 2 * D2) := by ring
      _ = 16 * D2 * (c ^ 2 * ρ ^ 2) := by rw [h1]
      _ = 4 * c ^ 2 * (1 - τ) ^ 2 * (4 * D2 * R ^ 2) := by rw [hρ_eq]; ring
      _ = 4 * c ^ 2 * (1 - τ) ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) := by rw [hR2]
      _ = ((1 - τ) * (2 * a * b * c ^ 2)) ^ 2 := by ring
  -- Relate bary(T) to bary(K) and bary(O) via K = (1 - τ) • O + τ • T
  have hbK := bary_lineMap A B C O T τ
  dsimp only at hbK
  rw [hK_line] at hbK
  set lam : ℝ := 4 * D2 * τ / (1 - τ)
  have hlam_pos : 0 < lam := div_pos (mul_pos (mul_pos (by norm_num) hD2_pos) hτ_pos) h1τ_pos
  have hlam_vT : (1 - τ) * (lam * baryB A B C T) = 4 * D2 * baryB A B C K - (1 - τ) * (4 * D2 * baryB A B C O) := by
    have h1 : (1 - τ) * (lam * baryB A B C T) = 4 * D2 * (τ * baryB A B C T) := by
      dsimp [lam]
      have h1τ_ne : 1 - τ ≠ 0 := ne_of_gt h1τ_pos
      calc (1 - τ) * (4 * D2 * τ / (1 - τ) * baryB A B C T)
          = (1 - τ) * (4 * D2 * τ / (1 - τ)) * baryB A B C T := by ring
        _ = (4 * D2 * τ) * baryB A B C T := by rw [mul_div_cancel₀ _ h1τ_ne]
        _ = 4 * D2 * (τ * baryB A B C T) := by ring
    rw [h1, hbK.2.1]
    ring
  have hlam_wT : (1 - τ) * (lam * baryC A B C T) = 4 * D2 * baryC A B C K - (1 - τ) * (4 * D2 * baryC A B C O) := by
    have h1 : (1 - τ) * (lam * baryC A B C T) = 4 * D2 * (τ * baryC A B C T) := by
      dsimp [lam]
      have h1τ_ne : 1 - τ ≠ 0 := ne_of_gt h1τ_pos
      calc (1 - τ) * (4 * D2 * τ / (1 - τ) * baryC A B C T)
          = (1 - τ) * (4 * D2 * τ / (1 - τ)) * baryC A B C T := by ring
        _ = (4 * D2 * τ) * baryC A B C T := by rw [mul_div_cancel₀ _ h1τ_ne]
        _ = 4 * D2 * (τ * baryC A B C T) := by ring
    rw [h1, hbK.2.2]
    ring
  -- T ∈ ω gives a^2 * vT * wT + b^2 * wT * uT + c^2 * uT * vT = 0
  have hT_circ : a ^ 2 * baryB A B C T * baryC A B C T +
      b ^ 2 * baryC A B C T * (1 - baryB A B C T - baryC A B C T) +
      c ^ 2 * (1 - baryB A B C T - baryC A B C T) * baryB A B C T = 0 := by
    have hpowT := dist_sq_bary hD T O
    dsimp only at hpowT
    have hTO : dist T O = R := mem_sphere.mp hint.mem_right
    have hAO : dist A O = R := mem_sphere.mp hA
    have hBO : dist B O = R := mem_sphere.mp hB
    have hCO : dist C O = R := mem_sphere.mp hC
    rw [hTO, hAO, hBO, hCO] at hpowT
    have hsum := bary_sum A B C T
    have hu : baryA A B C T = 1 - baryB A B C T - baryC A B C T := by linarith only [hsum]
    rw [hu] at hpowT
    change R ^ 2 = (1 - baryB A B C T - baryC A B C T) * R ^ 2 + baryB A B C T * R ^ 2 +
      baryC A B C T * R ^ 2 - (a ^ 2 * baryB A B C T * baryC A B C T +
        b ^ 2 * baryC A B C T * (1 - baryB A B C T - baryC A B C T) +
        c ^ 2 * (1 - baryB A B C T - baryC A B C T) * baryB A B C T) at hpowT
    linear_combination hpowT
  -- Case split on the 4 signs of (4*D2*baryB K, 4*D2*baryC K)
  have hV_cases : lam * baryB A B C T = 4 * b ^ 2 * (s - a) * (s - c) ∨
      lam * baryB A B C T = -4 * b ^ 2 * s * (s - b) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hvK_sq with hpos | hneg
    · left
      rw [hpos, hvO] at hlam_vT
      have h1 : (1 - τ) * (lam * baryB A B C T - 4 * b ^ 2 * (s - a) * (s - c)) = 0 := by
        dsimp [s]; linear_combination hlam_vT
      linarith only [(mul_eq_zero.mp h1).resolve_left (ne_of_gt h1τ_pos)]
    · right
      rw [hneg, hvO] at hlam_vT
      have h1 : (1 - τ) * (lam * baryB A B C T - (-4 * b ^ 2 * s * (s - b))) = 0 := by
        dsimp [s]; linear_combination hlam_vT
      linarith only [(mul_eq_zero.mp h1).resolve_left (ne_of_gt h1τ_pos)]
  have hW_cases : lam * baryC A B C T = 4 * c ^ 2 * (s - a) * (s - b) ∨
      lam * baryC A B C T = -4 * c ^ 2 * s * (s - c) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwK_sq with hpos | hneg
    · left
      rw [hpos, hwO] at hlam_wT
      have h1 : (1 - τ) * (lam * baryC A B C T - 4 * c ^ 2 * (s - a) * (s - b)) = 0 := by
        dsimp [s]; linear_combination hlam_wT
      linarith only [(mul_eq_zero.mp h1).resolve_left (ne_of_gt h1τ_pos)]
    · right
      rw [hneg, hwO] at hlam_wT
      have h1 : (1 - τ) * (lam * baryC A B C T - (-4 * c ^ 2 * s * (s - c))) = 0 := by
        dsimp [s]; linear_combination hlam_wT
      linarith only [(mul_eq_zero.mp h1).resolve_left (ne_of_gt h1τ_pos)]
  set V := lam * baryB A B C T
  set W := lam * baryC A B C T
  have hVW_eq : lam * (b ^ 2 * W + c ^ 2 * V) = (b ^ 2 * W + c ^ 2 * V) * (V + W) - a ^ 2 * V * W := by
    dsimp [V, W]
    linear_combination lam ^ 2 * hT_circ
  have hexcl := mixtilinear_sign_excl a b c (s - a) (s - b) (s - c) lam V W
    hx_pos hy_pos hz_pos (by dsimp [s]; ring) (by dsimp [s]; ring) (by dsimp [s]; ring)
    hlam_pos hVW_eq
  have hs_eq : (s - a) + (s - b) + (s - c) = s := by dsimp [s]; ring
  rw [hs_eq] at hexcl
  rcases hV_cases with hVp | hVn <;> rcases hW_cases with hWp | hWn
  · -- (+1, +1): exact desired identity!
    have hmul : lam * (c ^ 2 * (s - b) * baryB A B C T - b ^ 2 * (s - c) * baryC A B C T) = 0 := by
      linear_combination c ^ 2 * (s - b) * hVp - b ^ 2 * (s - c) * hWp
    linarith only [(mul_eq_zero.mp hmul).resolve_left (ne_of_gt hlam_pos)]
  · exact absurd (Or.inl ⟨hVp, hWn⟩) hexcl
  · exact absurd (Or.inr (Or.inl ⟨hVn, hWp⟩)) hexcl
  · exact absurd (Or.inr (Or.inr ⟨hVn, hWn⟩)) hexcl

-- Construct a circle with prescribed barycentric power linear form (p, q, r) vanishing at vertex V₀
private lemma exists_sphere_with_bary_power {A B C : ℝ²} {ω : Sphere ℝ²}
    (hD : det2 (B - A) (C - A) ≠ 0) (hA : A ∈ ω) (hB : B ∈ ω) (hC : C ∈ ω)
    (p q r : ℝ) (V₀ : ℝ²)
    (hV₀ : -(dist B C ^ 2 * baryB A B C V₀ * baryC A B C V₀ +
             dist C A ^ 2 * baryC A B C V₀ * baryA A B C V₀ +
             dist A B ^ 2 * baryA A B C V₀ * baryB A B C V₀) +
           p * baryA A B C V₀ + q * baryB A B C V₀ + r * baryC A B C V₀ = 0) :
    ∃ Γ : Sphere ℝ², 0 ≤ Γ.radius ∧ ∀ Z : ℝ²,
      dist Z Γ.center ^ 2 - Γ.radius ^ 2 =
        -(dist B C ^ 2 * baryB A B C Z * baryC A B C Z +
          dist C A ^ 2 * baryC A B C Z * baryA A B C Z +
          dist A B ^ 2 * baryA A B C Z * baryB A B C Z) +
        p * baryA A B C Z + q * baryB A B C Z + r * baryC A B C Z := by
  set D := det2 (B - A) (C - A)
  set O := ω.center; set R := ω.radius
  let nB : ℝ² := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![(C - A) 1, -(C - A) 0]
  let nC : ℝ² := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![-(B - A) 1, (B - A) 0]
  let OΓ : ℝ² := O - ((q - p) / (2 * D)) • nB - ((r - p) / (2 * D)) • nC
  refine ⟨⟨OΓ, dist V₀ OΓ⟩, dist_nonneg, ?_⟩
  have hlin : ∀ Z : ℝ²,
      dist Z OΓ ^ 2 - (dist A OΓ ^ 2 - p) =
        -(dist B C ^ 2 * baryB A B C Z * baryC A B C Z +
          dist C A ^ 2 * baryC A B C Z * baryA A B C Z +
          dist A B ^ 2 * baryA A B C Z * baryB A B C Z) +
        p * baryA A B C Z + q * baryB A B C Z + r * baryC A B C Z := by
    intro Z
    have hpowω := dist_sq_bary hD Z O
    dsimp only at hpowω
    have hAO_r : dist A O = R := mem_sphere.mp hA
    have hBO_r : dist B O = R := mem_sphere.mp hB
    have hCO_r : dist C O = R := mem_sphere.mp hC
    rw [hAO_r, hBO_r, hCO_r] at hpowω
    have hsum := bary_sum A B C Z
    have hω_Z : dist Z O ^ 2 - R ^ 2 =
        -(dist B C ^ 2 * baryB A B C Z * baryC A B C Z +
          dist C A ^ 2 * baryC A B C Z * baryA A B C Z +
          dist A B ^ 2 * baryA A B C Z * baryB A B C Z) := by
      linear_combination hpowω + R ^ 2 * hsum
    have hdiff : (dist Z OΓ ^ 2 - dist A OΓ ^ 2) - (dist Z O ^ 2 - dist A O ^ 2) =
        -2 * inner ℝ (Z - A) (OΓ - O) := by
      rw [dist_sq_r2 Z OΓ, dist_sq_r2 A OΓ, dist_sq_r2 Z O, dist_sq_r2 A O, inner_r2]
      change ((Z 0 - OΓ 0) ^ 2 + (Z 1 - OΓ 1) ^ 2 - ((A 0 - OΓ 0) ^ 2 + (A 1 - OΓ 1) ^ 2)) -
        ((Z 0 - O 0) ^ 2 + (Z 1 - O 1) ^ 2 - ((A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2)) =
        -2 * ((Z 0 - A 0) * (OΓ 0 - O 0) + (Z 1 - A 1) * (OΓ 1 - O 1))
      ring
    have hinner : -2 * inner ℝ (Z - A) (OΓ - O) =
        (q - p) * baryB A B C Z + (r - p) * baryC A B C Z := by
      have hOΓ_sub : OΓ - O = -((q - p) / (2 * D)) • nB - ((r - p) / (2 * D)) • nC := by
        dsimp [OΓ]; module
      rw [hOΓ_sub, inner_sub_right, inner_smul_right, inner_smul_right]
      have hnB : inner ℝ (Z - A) nB = det2 (Z - A) (C - A) := by
        rw [inner_r2]; dsimp [nB, det2]
        change (Z 0 - A 0) * (C 1 - A 1) + (Z 1 - A 1) * -(C 0 - A 0) = _
        ring
      have hnC : inner ℝ (Z - A) nC = det2 (B - A) (Z - A) := by
        rw [inner_r2]; dsimp [nC, det2]
        change (Z 0 - A 0) * -(B 1 - A 1) + (Z 1 - A 1) * (B 0 - A 0) = _
        ring
      rw [hnB, hnC]
      dsimp [baryB, baryC]
      change -2 * (-((q - p) / (2 * D)) * det2 (Z - A) (C - A) -
        (r - p) / (2 * D) * det2 (B - A) (Z - A)) =
        (q - p) * (det2 (Z - A) (C - A) / D) + (r - p) * (det2 (B - A) (Z - A) / D)
      field_simp [hD]
      ring
    have hAO : dist A O ^ 2 = R ^ 2 := by rw [hAO_r]
    linear_combination hdiff + hinner + hω_Z - hAO - p * hsum
  have hCΓ : dist V₀ OΓ ^ 2 = dist A OΓ ^ 2 - p := by
    have := hlin V₀
    rw [hV₀] at this
    linarith only [this]
  intro Z
  change dist Z OΓ ^ 2 - dist V₀ OΓ ^ 2 = _
  rw [hCΓ]
  exact hlin Z

-- Incenter barycentric coordinates: (a/(a+b+c), b/(a+b+c), c/(a+b+c))
private lemma height_mul_side {A B C : ℝ²} (tri : AffineIndependent ℝ ![A, B, C]) :
    let s : Affine.Simplex ℝ ℝ² 2 := ⟨![A, B, C], tri⟩
    s.height 0 * dist B C = |det2 (B - A) (C - A)| ∧
    s.height 1 * dist C A = |det2 (B - A) (C - A)| ∧
    s.height 2 * dist A B = |det2 (B - A) (C - A)| := by
  dsimp only
  set s : Affine.Simplex ℝ ℝ² 2 := ⟨![A, B, C], tri⟩
  have hgeneral : ∀ (i : Fin 3) (P Q R : ℝ²),
      s.points i = P → s.points '' ({i}ᶜ : Set (Fin 3)) = ({Q, R} : Set ℝ²) →
      s.height i * dist Q R = |det2 (R - Q) (P - Q)| := by
    intro i P Q R hPi himg
    have hH_mem : s.altitudeFoot i ∈ affineSpan ℝ ({Q, R} : Set ℝ²) := by
      have := s.altitudeFoot_mem_affineSpan_faceOpposite i
      rwa [s.range_faceOpposite_points i, himg] at this
    obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp (by rwa [Set.pair_comm] at hH_mem)
    have hH_orth : inner ℝ (R - Q) (P - s.altitudeFoot i) = 0 := by
      have h1 : s.altitudeFoot i ∈ s.altitude i := s.altitudeFoot_mem_altitude i
      have h2 : P ∈ s.altitude i := by rw [← hPi]; exact s.mem_altitude i
      have hdir : P - s.altitudeFoot i ∈ (s.altitude i).direction := by
        change P -ᵥ s.altitudeFoot i ∈ (s.altitude i).direction
        exact AffineSubspace.vsub_mem_direction h2 h1
      rw [Affine.Simplex.direction_altitude, himg] at hdir
      have hRQ : R - Q ∈ vectorSpan ℝ ({Q, R} : Set ℝ²) :=
        vsub_mem_vectorSpan ℝ (by simp) (by simp)
      exact (Submodule.mem_orthogonal _ _).mp hdir.1 (R - Q) hRQ
    have hdet : det2 (R - Q) (P - Q) = det2 (R - Q) (P - s.altitudeFoot i) := by
      have hsub : P - Q = (P - s.altitudeFoot i) + t • (R - Q) := by rw [← ht]; abel
      rw [hsub]; dsimp [det2]
      change (R 0 - Q 0) * ((P 1 - s.altitudeFoot i 1) + t * (R 1 - Q 1)) -
        (R 1 - Q 1) * ((P 0 - s.altitudeFoot i 0) + t * (R 0 - Q 0)) =
        (R 0 - Q 0) * (P 1 - s.altitudeFoot i 1) - (R 1 - Q 1) * (P 0 - s.altitudeFoot i 0)
      ring
    have hsq : (s.height i * dist Q R) ^ 2 = |det2 (R - Q) (P - Q)| ^ 2 := by
      rw [sq_abs, hdet]
      have hlag := lagrange_det2 (R - Q) (P - s.altitudeFoot i)
      rw [hH_orth, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hlag
      rw [hlag, ← dist_eq_norm, ← dist_eq_norm, dist_comm R Q]
      change (dist (s.points i) (s.altitudeFoot i) * dist Q R) ^ 2 = _
      rw [hPi]; ring
    exact eq_of_sq_eq_sq_of_nonneg (mul_nonneg (le_of_lt (s.height_pos i)) dist_nonneg)
      (abs_nonneg _) hsq
  have himg0 : s.points '' ({0}ᶜ : Set (Fin 3)) = ({B, C} : Set ℝ²) := by
    ext Z; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i
      · exact absurd rfl hi
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  have himg1 : s.points '' ({1}ᶜ : Set (Fin 3)) = ({C, A} : Set ℝ²) := by
    ext Z; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i
      · right; rfl
      · exact absurd rfl hi
      · left; rfl
    · rintro (rfl | rfl)
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
  have himg2 : s.points '' ({2}ᶜ : Set (Fin 3)) = ({A, B} : Set ℝ²) := by
    ext Z; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i
      · left; rfl
      · right; rfl
      · exact absurd rfl hi
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have := hgeneral 0 A B C rfl himg0
    rwa [← det2_cyclic A B C] at this
  · have := hgeneral 1 B C A rfl himg1
    rw [← det2_cyclic B C A, ← det2_cyclic A B C] at this
    exact this
  · exact hgeneral 2 C A B rfl himg2

private lemma bary_incenter {A B C : ℝ²} (tri : AffineIndependent ℝ ![A, B, C]) :
    let I := incenter ⟨![A, B, C], tri⟩
    let a := dist B C; let b := dist C A; let c := dist A B
    baryA A B C I = a / (a + b + c) ∧
    baryB A B C I = b / (a + b + c) ∧
    baryC A B C I = c / (a + b + c) := by
  dsimp only
  set s : Affine.Simplex ℝ ℝ² 2 := ⟨![A, B, C], tri⟩
  set a := dist B C; set b := dist C A; set c := dist A B
  have hD : det2 (B - A) (C - A) ≠ 0 := det2_ne_zero_of_tri tri
  obtain ⟨ha_pos, hb_pos, hc_pos, _, _, _⟩ := semiperim_sub_pos hD
  have habc_ne : a + b + c ≠ 0 := ne_of_gt (by linarith)
  have hDabs_pos : 0 < |det2 (B - A) (C - A)| := abs_pos.mpr hD
  have hDabs_ne : |det2 (B - A) (C - A)| ≠ 0 := ne_of_gt hDabs_pos
  obtain ⟨hh0, hh1, hh2⟩ := height_mul_side tri
  have hinv0 : (s.height 0)⁻¹ = a / |det2 (B - A) (C - A)| := by
    have hne : s.height 0 ≠ 0 := (s.height_pos 0).ne'
    field_simp [hne, hDabs_ne]; linarith
  have hinv1 : (s.height 1)⁻¹ = b / |det2 (B - A) (C - A)| := by
    have hne : s.height 1 ≠ 0 := (s.height_pos 1).ne'
    field_simp [hne, hDabs_ne]; linarith
  have hinv2 : (s.height 2)⁻¹ = c / |det2 (B - A) (C - A)| := by
    have hne : s.height 2 ≠ 0 := (s.height_pos 2).ne'
    field_simp [hne, hDabs_ne]; linarith
  have hsum_inv : ∑ i : Fin 3, s.excenterWeightsUnnorm ∅ i = (a + b + c) / |det2 (B - A) (C - A)| := by
    rw [Fin.sum_univ_three]
    simp only [Affine.Simplex.excenterWeightsUnnorm_empty_apply]
    rw [hinv0, hinv1, hinv2]; ring
  have hw0 : s.excenterWeights ∅ 0 = a / (a + b + c) := by
    rw [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_inv,
      Affine.Simplex.excenterWeightsUnnorm_empty_apply, hinv0]
    field_simp [habc_ne, hDabs_ne]
  have hw1 : s.excenterWeights ∅ 1 = b / (a + b + c) := by
    rw [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_inv,
      Affine.Simplex.excenterWeightsUnnorm_empty_apply, hinv1]
    field_simp [habc_ne, hDabs_ne]
  have hw2 : s.excenterWeights ∅ 2 = c / (a + b + c) := by
    rw [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_inv,
      Affine.Simplex.excenterWeightsUnnorm_empty_apply, hinv2]
    field_simp [habc_ne, hDabs_ne]
  have hI_eq : s.incenter = (a / (a + b + c)) • A + (b / (a + b + c)) • B + (c / (a + b + c)) • C := by
    rw [s.incenter_eq_affineCombination,
      Finset.affineCombination_eq_linear_combination _ _ _ s.excenterExists_empty.sum_excenterWeights_eq_one,
      Fin.sum_univ_three, hw0, hw1, hw2]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  have hsum1 : a / (a + b + c) + b / (a + b + c) + c / (a + b + c) = 1 := by
    field_simp [habc_ne]
  exact bary_unique hD hsum1 hI_eq

private lemma bary_bisector_foot {A B C I D : ℝ²}
    (hD : det2 (B - A) (C - A) ≠ 0)
    (hIb : baryB A B C I = dist C A / (dist B C + dist C A + dist A B))
    (hIc : baryC A B C I = dist A B / (dist B C + dist C A + dist A B))
    (hmem : D ∈ affineSegment ℝ B C ∩ affineSpan ℝ {A, I}) :
    baryA A B C D = 0 ∧
    baryB A B C D = dist C A / (dist C A + dist A B) ∧
    baryC A B C D = dist A B / (dist C A + dist A B) := by
  set a := dist B C; set b := dist C A; set c := dist A B
  obtain ⟨ha_pos, hb_pos, hc_pos, _, _, _⟩ := semiperim_sub_pos hD
  have hbc_ne : b + c ≠ 0 := ne_of_gt (by linarith)
  have habc_ne : a + b + c ≠ 0 := ne_of_gt (by linarith)
  have hD_BC : D ∈ affineSpan ℝ ({B, C} : Set ℝ²) :=
    affineSegment_subset_affineSpan ℝ B C hmem.1
  obtain ⟨t, ht⟩ := mem_line_iff_exists_smul.mp hD_BC
  have hD_eq1 : D = (0 : ℝ) • A + t • B + (1 - t) • C := by
    have : D = t • B + (1 - t) • C := by
      have h1 : D - C = t • (B - C) := ht
      calc D = C + (D - C) := by abel
        _ = C + t • (B - C) := by rw [h1]
        _ = t • B + (1 - t) • C := by module
    rw [zero_smul, zero_add]; exact this
  have hA0 : baryA A B C D = 0 := (bary_unique hD (by ring) hD_eq1).1
  obtain ⟨r, hr⟩ := mem_line_iff_exists_smul.mp (by rw [Set.pair_comm]; exact hmem.2)
  have hD_eq2 : D = (1 - r) • A + r • I := by
    calc D = A + (D - A) := by abel
      _ = A + r • (I - A) := by rw [hr]
      _ = (1 - r) • A + r • I := by module
  have hbl := bary_lineMap A B C A I r
  dsimp only at hbl
  rw [← hD_eq2] at hbl
  have hBA_A : baryB A B C A = 0 := by dsimp [baryB, det2]; simp
  have hCA_A : baryC A B C A = 0 := by dsimp [baryC, det2]; simp
  have hDB : baryB A B C D = r * (b / (a + b + c)) := by
    rw [hbl.2.1, hBA_A, hIb]; ring
  have hDC : baryC A B C D = r * (c / (a + b + c)) := by
    rw [hbl.2.2, hCA_A, hIc]; ring
  have hsum : baryB A B C D + baryC A B C D = 1 := by
    linarith [bary_sum A B C D, hA0]
  have hr_eq : r = (a + b + c) / (b + c) := by
    rw [hDB, hDC] at hsum
    field_simp [habc_ne, hbc_ne] at hsum ⊢
    linarith
  refine ⟨hA0, ?_, ?_⟩
  · rw [hDB, hr_eq]; field_simp [habc_ne, hbc_ne]
  · rw [hDC, hr_eq]; field_simp [habc_ne, hbc_ne]

private lemma pb003_bisector_pow_zero (a b c s : ℝ)
    (hbc_add : b + c ≠ 0) (hs : s ≠ 0) (hbc2 : b ^ 2 - c ^ 2 ≠ 0) :
    -(a ^ 2 * (b / (b + c)) * (c / (b + c))) +
      (-(a ^ 2 * c ^ 2 * (s - b)) / (s * (b ^ 2 - c ^ 2))) * (b / (b + c)) +
      (a ^ 2 * b ^ 2 * (s - c) / (s * (b ^ 2 - c ^ 2))) * (c / (b + c)) = 0 := by
  field_simp [hbc_add, hs, hbc2]
  ring

private lemma pb003_mix_pow_zero (a b c s v w : ℝ)
    (hs : s ≠ 0) (hbc2 : b ^ 2 - c ^ 2 ≠ 0)
    (heq : c ^ 2 * (s - b) * v = b ^ 2 * (s - c) * w) :
    (-(a ^ 2 * c ^ 2 * (s - b)) / (s * (b ^ 2 - c ^ 2))) * v +
    (a ^ 2 * b ^ 2 * (s - c) / (s * (b ^ 2 - c ^ 2))) * w = 0 := by
  field_simp [hs, hbc2]
  linear_combination -a ^ 2 * heq

private lemma pb003_coax_real (a b c s S u v w : ℝ)
    (hs : s ≠ 0) (hab : a ^ 2 - b ^ 2 ≠ 0) (hbc : b ^ 2 - c ^ 2 ≠ 0) (hca : c ^ 2 - a ^ 2 ≠ 0) :
    let q₁ := -(a ^ 2 * c ^ 2 * (s - b)) / (s * (b ^ 2 - c ^ 2))
    let r₁ := a ^ 2 * b ^ 2 * (s - c) / (s * (b ^ 2 - c ^ 2))
    let p₂ := b ^ 2 * c ^ 2 * (s - a) / (s * (c ^ 2 - a ^ 2))
    let r₂ := -(b ^ 2 * a ^ 2 * (s - c)) / (s * (c ^ 2 - a ^ 2))
    let p₃ := -(c ^ 2 * b ^ 2 * (s - a)) / (s * (a ^ 2 - b ^ 2))
    let q₃ := c ^ 2 * a ^ 2 * (s - b) / (s * (a ^ 2 - b ^ 2))
    (b ^ 2 - c ^ 2) * (-S + 0 * u + q₁ * v + r₁ * w) +
    (c ^ 2 - a ^ 2) * (-S + p₂ * u + 0 * v + r₂ * w) +
    (a ^ 2 - b ^ 2) * (-S + p₃ * u + q₃ * v + 0 * w) = 0 := by
  dsimp only
  have h1 : (b ^ 2 - c ^ 2) * (-(a ^ 2 * c ^ 2 * (s - b)) / (s * (b ^ 2 - c ^ 2))) =
      -(a ^ 2 * c ^ 2 * (s - b)) / s := by field_simp [hs, hbc]
  have h2 : (b ^ 2 - c ^ 2) * (a ^ 2 * b ^ 2 * (s - c) / (s * (b ^ 2 - c ^ 2))) =
      a ^ 2 * b ^ 2 * (s - c) / s := by field_simp [hs, hbc]
  have h3 : (c ^ 2 - a ^ 2) * (b ^ 2 * c ^ 2 * (s - a) / (s * (c ^ 2 - a ^ 2))) =
      b ^ 2 * c ^ 2 * (s - a) / s := by field_simp [hs, hca]
  have h4 : (c ^ 2 - a ^ 2) * (-(b ^ 2 * a ^ 2 * (s - c)) / (s * (c ^ 2 - a ^ 2))) =
      -(b ^ 2 * a ^ 2 * (s - c)) / s := by field_simp [hs, hca]
  have h5 : (a ^ 2 - b ^ 2) * (-(c ^ 2 * b ^ 2 * (s - a)) / (s * (a ^ 2 - b ^ 2))) =
      -(c ^ 2 * b ^ 2 * (s - a)) / s := by field_simp [hs, hab]
  have h6 : (a ^ 2 - b ^ 2) * (c ^ 2 * a ^ 2 * (s - b) / (s * (a ^ 2 - b ^ 2))) =
      c ^ 2 * a ^ 2 * (s - b) / s := by field_simp [hs, hab]
  linear_combination v * h1 + w * h2 + u * h3 + w * h4 + u * h5 + v * h6

private lemma pb003_X56_lin_zero (a b c s W_tot : ℝ)
    (hs : s ≠ 0) (hbc2 : b ^ 2 - c ^ 2 ≠ 0)
    (hsb : s - b ≠ 0) (hsc : s - c ≠ 0) (hW : W_tot ≠ 0) :
    (-(a ^ 2 * c ^ 2 * (s - b)) / (s * (b ^ 2 - c ^ 2))) * ((b ^ 2 / (s - b)) / W_tot) +
    (a ^ 2 * b ^ 2 * (s - c) / (s * (b ^ 2 - c ^ 2))) * ((c ^ 2 / (s - c)) / W_tot) = 0 := by
  field_simp [hs, hbc2, hsb, hsc, hW]
  ring

private lemma coaxial_two_common_points
    (Γ₁ Γ₂ Γ₃ : Sphere ℝ²)
    (hΓ₁_r : 0 ≤ Γ₁.radius) (hΓ₂_r : 0 ≤ Γ₂.radius) (hΓ₃_r : 0 ≤ Γ₃.radius)
    (P₀ : ℝ²) (pow0 c₁ c₂ c₃ : ℝ) (hc₃ : c₃ ≠ 0)
    (hcoax : ∀ Z : ℝ²,
      c₁ * (dist Z Γ₁.center ^ 2 - Γ₁.radius ^ 2) +
      c₂ * (dist Z Γ₂.center ^ 2 - Γ₂.radius ^ 2) +
      c₃ * (dist Z Γ₃.center ^ 2 - Γ₃.radius ^ 2) = 0)
    (hpow₁ : dist P₀ Γ₁.center ^ 2 - Γ₁.radius ^ 2 = pow0)
    (hpow₂ : dist P₀ Γ₂.center ^ 2 - Γ₂.radius ^ 2 = pow0)
    (hpow0_neg : pow0 < 0)
    (hO_ne : Γ₁.center ≠ Γ₂.center) :
    ∃ X Y : ℝ², X ≠ Y ∧
      X ∈ Γ₁ ∧ Y ∈ Γ₁ ∧ X ∈ Γ₂ ∧ Y ∈ Γ₂ ∧ X ∈ Γ₃ ∧ Y ∈ Γ₃ := by
  have mem_of_pow_zero : ∀ (Γ : Sphere ℝ²) (Z : ℝ²),
      0 ≤ Γ.radius → dist Z Γ.center ^ 2 - Γ.radius ^ 2 = 0 → Z ∈ Γ := by
    intro Γ Z hr h0
    change dist Z Γ.center = Γ.radius
    exact eq_of_sq_eq_sq_of_nonneg dist_nonneg hr (by linarith only [h0])
  let d₁₂ : ℝ := dist Γ₂.center Γ₁.center
  have hd₁₂_pos : 0 < d₁₂ := dist_pos.mpr hO_ne.symm
  have hd₁₂_ne : d₁₂ ≠ 0 := ne_of_gt hd₁₂_pos
  let e : ℝ² := d₁₂⁻¹ • rot90 (Γ₂.center - Γ₁.center)
  have he_norm : inner ℝ e e = 1 := by
    dsimp only [e]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hrot_sq : inner ℝ (rot90 (Γ₂.center - Γ₁.center)) (rot90 (Γ₂.center - Γ₁.center)) = d₁₂ ^ 2 := by
      rw [inner_r2, dist_sq_r2 Γ₂.center Γ₁.center]
      change (-(Γ₂.center 1 - Γ₁.center 1)) * (-(Γ₂.center 1 - Γ₁.center 1)) +
        (Γ₂.center 0 - Γ₁.center 0) * (Γ₂.center 0 - Γ₁.center 0) = _
      ring
    rw [hrot_sq]; field_simp [hd₁₂_ne]
  have he_orth : inner ℝ (Γ₂.center - Γ₁.center) e = 0 := by
    dsimp only [e]
    rw [inner_smul_right, inner_r2]
    change d₁₂⁻¹ * ((Γ₂.center 0 - Γ₁.center 0) * (-(Γ₂.center 1 - Γ₁.center 1)) +
      (Γ₂.center 1 - Γ₁.center 1) * (Γ₂.center 0 - Γ₁.center 0)) = 0
    ring
  let β : ℝ := inner ℝ (P₀ - Γ₁.center) e
  have hdisc_pos : 0 < β ^ 2 - pow0 := by linarith only [sq_nonneg β, hpow0_neg]
  let δ : ℝ := Real.sqrt (β ^ 2 - pow0)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdisc_pos
  have hδ_sq : δ ^ 2 = β ^ 2 - pow0 := Real.sq_sqrt (le_of_lt hdisc_pos)
  let X : ℝ² := P₀ + (-β + δ) • e
  let Y : ℝ² := P₀ + (-β - δ) • e
  have hXY_ne : X ≠ Y := by
    intro hEq
    have hsub : (2 * δ) • e = 0 := by
      have : X - Y = 0 := sub_eq_zero.mpr hEq
      dsimp only [X, Y] at this
      rw [show P₀ + (-β + δ) • e - (P₀ + (-β - δ) • e) = (2 * δ) • e by module] at this
      exact this
    have hinner0 : inner ℝ ((2 * δ) • e) e = 0 := by rw [hsub, inner_zero_left]
    rw [inner_smul_left, RCLike.conj_to_real, he_norm, mul_one] at hinner0
    linarith only [hinner0, hδ_pos]
  have hquad : ∀ (u v : ℝ²) (t : ℝ),
      inner ℝ (u + t • v) (u + t • v) =
        inner ℝ u u + 2 * t * inner ℝ u v + t ^ 2 * inner ℝ v v := by
    intro u v t
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm v u]
    ring
  have hpow_line : ∀ t : ℝ,
      dist (P₀ + t • e) Γ₁.center ^ 2 - Γ₁.radius ^ 2 = t ^ 2 + 2 * β * t + pow0 ∧
      dist (P₀ + t • e) Γ₂.center ^ 2 - Γ₂.radius ^ 2 = t ^ 2 + 2 * β * t + pow0 := by
    intro t
    have h1 : dist (P₀ + t • e) Γ₁.center ^ 2 - Γ₁.radius ^ 2 = t ^ 2 + 2 * β * t + pow0 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq,
        show P₀ + t • e - Γ₁.center = (P₀ - Γ₁.center) + t • e by abel,
        hquad (P₀ - Γ₁.center) e t, he_norm, real_inner_self_eq_norm_sq, ← dist_eq_norm]
      change dist P₀ Γ₁.center ^ 2 + 2 * t * β + t ^ 2 * 1 - Γ₁.radius ^ 2 = _
      linear_combination hpow₁
    have hβ2 : inner ℝ (P₀ - Γ₂.center) e = β := by
      have hsub : P₀ - Γ₂.center = (P₀ - Γ₁.center) - (Γ₂.center - Γ₁.center) := by abel
      rw [hsub, inner_sub_left, he_orth, sub_zero]
    have h2 : dist (P₀ + t • e) Γ₂.center ^ 2 - Γ₂.radius ^ 2 = t ^ 2 + 2 * β * t + pow0 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq,
        show P₀ + t • e - Γ₂.center = (P₀ - Γ₂.center) + t • e by abel,
        hquad (P₀ - Γ₂.center) e t, he_norm, hβ2, real_inner_self_eq_norm_sq, ← dist_eq_norm]
      change dist P₀ Γ₂.center ^ 2 + 2 * t * β + t ^ 2 * 1 - Γ₂.radius ^ 2 = _
      linear_combination hpow₂
    exact ⟨h1, h2⟩
  have hX_pow1 : dist X Γ₁.center ^ 2 - Γ₁.radius ^ 2 = 0 := by
    rw [(hpow_line (-β + δ)).1]; linear_combination hδ_sq
  have hX_pow2 : dist X Γ₂.center ^ 2 - Γ₂.radius ^ 2 = 0 := by
    rw [(hpow_line (-β + δ)).2]; linear_combination hδ_sq
  have hX_pow3 : dist X Γ₃.center ^ 2 - Γ₃.radius ^ 2 = 0 := by
    have hc := hcoax X
    rw [hX_pow1, hX_pow2, mul_zero, mul_zero, zero_add, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left hc₃
  have hY_pow1 : dist Y Γ₁.center ^ 2 - Γ₁.radius ^ 2 = 0 := by
    rw [(hpow_line (-β - δ)).1]; linear_combination hδ_sq
  have hY_pow2 : dist Y Γ₂.center ^ 2 - Γ₂.radius ^ 2 = 0 := by
    rw [(hpow_line (-β - δ)).2]; linear_combination hδ_sq
  have hY_pow3 : dist Y Γ₃.center ^ 2 - Γ₃.radius ^ 2 = 0 := by
    have hc := hcoax Y
    rw [hY_pow1, hY_pow2, mul_zero, mul_zero, zero_add, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left hc₃
  exact ⟨X, Y, hXY_ne,
    mem_of_pow_zero Γ₁ X hΓ₁_r hX_pow1, mem_of_pow_zero Γ₁ Y hΓ₁_r hY_pow1,
    mem_of_pow_zero Γ₂ X hΓ₂_r hX_pow2, mem_of_pow_zero Γ₂ Y hΓ₂_r hY_pow2,
    mem_of_pow_zero Γ₃ X hΓ₃_r hX_pow3, mem_of_pow_zero Γ₃ Y hΓ₃_r hY_pow3⟩

end Helpers

/--
The main statement
-/
theorem PBAdvanced003
  (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
  -- Triangle ABC is acute
  (h_acute : AcuteAngled ⟨![A, B, C], tri⟩)
  -- Triangle ABC is not isosceles (scalene)
  (h_not_iso : dist A B ≠ dist B C ∧ dist B C ≠ dist C A ∧ dist C A ≠ dist A B)
  (I : ℝ²) (hI : I = incenter ⟨![A, B, C], tri⟩)
  (ω : Sphere ℝ²) (hω : ω = circumsphere ⟨![A, B, C], tri⟩)
  -- D, E, F are intersections of angle bisectors with opposite sides
  (D : ℝ²) (hD : D ∈ affineSegment ℝ B C ∩ affineSpan ℝ {A, I})
  (E : ℝ²) (hE : E ∈ affineSegment ℝ C A ∩ affineSpan ℝ {B, I})
  (F : ℝ²) (hF : F ∈ affineSegment ℝ A B ∩ affineSpan ℝ {C, I})
  -- T_A, T_B, T_C are the mixtilinear touch points
  (T_A : ℝ²) (hT_A : IsMixtilinearTouchPoint A B C T_A ω)
  (T_B : ℝ²) (hT_B : IsMixtilinearTouchPoint B C A T_B ω)
  (T_C : ℝ²) (hT_C : IsMixtilinearTouchPoint C A B T_C ω) :
  -- Conclusion: There exist two distinct points X and Y common to the circumcircles
  ∃ X Y : ℝ², X ≠ Y ∧
    Cospherical {A, D, T_A, X} ∧ Cospherical {A, D, T_A, Y} ∧
    Cospherical {B, E, T_B, X} ∧ Cospherical {B, E, T_B, Y} ∧
    Cospherical {C, F, T_C, X} ∧ Cospherical {C, F, T_C, Y} := by
  let _ := h_acute
  have hDet : det2 (B - A) (C - A) ≠ 0 := det2_ne_zero_of_tri tri
  have hDetB : det2 (C - B) (A - B) ≠ 0 := by rw [← det2_cyclic]; exact hDet
  have hDetC : det2 (A - C) (B - C) ≠ 0 := by rw [← det2_cyclic]; exact hDetB
  let s_tri : Affine.Simplex ℝ ℝ² 2 := ⟨![A, B, C], tri⟩
  have hAω : A ∈ ω := by rw [hω]; simpa [s_tri] using s_tri.mem_circumsphere 0
  have hBω : B ∈ ω := by rw [hω]; simpa [s_tri] using s_tri.mem_circumsphere 1
  have hCω : C ∈ ω := by rw [hω]; simpa [s_tri] using s_tri.mem_circumsphere 2
  set a := dist B C; set b := dist C A; set c := dist A B; set s := (a + b + c) / 2
  obtain ⟨ha_pos, hb_pos, hc_pos, hsa_pos, hsb_pos, hsc_pos⟩ := semiperim_sub_pos hDet
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hab_ne : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h0
    have h1 : a = b := eq_of_sq_eq_sq_of_nonneg (le_of_lt ha_pos) (le_of_lt hb_pos) (by linarith)
    exact h_not_iso.2.1 h1
  have hbc_ne : b ^ 2 - c ^ 2 ≠ 0 := by
    intro h0
    have h1 : b = c := eq_of_sq_eq_sq_of_nonneg (le_of_lt hb_pos) (le_of_lt hc_pos) (by linarith)
    exact h_not_iso.2.2 h1
  have hca_ne : c ^ 2 - a ^ 2 ≠ 0 := by
    intro h0
    have h1 : c = a := eq_of_sq_eq_sq_of_nonneg (le_of_lt hc_pos) (le_of_lt ha_pos) (by linarith)
    exact h_not_iso.1 h1
  -- Barycentric coordinates of I, D, E, F
  obtain ⟨hIa, hIb, hIc⟩ := bary_incenter tri
  rw [← hI] at hIa hIb hIc
  obtain ⟨hDa, hDb, hDc⟩ := bary_bisector_foot hDet hIb hIc hD
  have hE_bary : baryB A B C E = 0 ∧ baryC A B C E = c / (c + a) ∧ baryA A B C E = a / (c + a) := by
    have hIb' : baryB B C A I = dist A B / (dist C A + dist A B + dist B C) := by
      rw [(bary_cyclic hDet I).2.1, hIc]; ring_nf
    have hIc' : baryC B C A I = dist B C / (dist C A + dist A B + dist B C) := by
      rw [(bary_cyclic hDet I).2.2, hIa]; ring_nf
    obtain ⟨h1, h2, h3⟩ := bary_bisector_foot hDetB hIb' hIc' hE
    have hcyc := bary_cyclic hDet E
    rw [hcyc.1] at h1
    rw [hcyc.2.1] at h2
    rw [hcyc.2.2] at h3
    exact ⟨h1, h2, h3⟩
  have hF_bary : baryC A B C F = 0 ∧ baryA A B C F = a / (a + b) ∧ baryB A B C F = b / (a + b) := by
    have hcycI1 := bary_cyclic hDet I
    have hcycI2 := bary_cyclic hDetB I
    have hIb' : baryB C A B I = dist B C / (dist A B + dist B C + dist C A) := by
      rw [hcycI2.2.1, hcycI1.2.2, hIa]; ring_nf
    have hIc' : baryC C A B I = dist C A / (dist A B + dist B C + dist C A) := by
      rw [hcycI2.2.2, hcycI1.1, hIb]; ring_nf
    obtain ⟨h1, h2, h3⟩ := bary_bisector_foot hDetC hIb' hIc' hF
    have hcycF1 := bary_cyclic hDet F
    have hcycF2 := bary_cyclic hDetB F
    rw [hcycF2.1, hcycF1.2.1] at h1
    rw [hcycF2.2.1, hcycF1.2.2] at h2
    rw [hcycF2.2.2, hcycF1.1] at h3
    exact ⟨h1, h2, h3⟩
  -- Mixtilinear conditions for T_A, T_B, T_C
  obtain ⟨hTAω, hTA_eq⟩ := mixtilinear_bary_eq hDet hAω hBω hCω hT_A
  obtain ⟨hTBω, hTB_eq⟩ := mixtilinear_bary_eq hDetB hBω hCω hAω hT_B
  obtain ⟨hTCω, hTC_eq⟩ := mixtilinear_bary_eq hDetC hCω hAω hBω hT_C
  have hTB_eq' : a ^ 2 * (s - c) * baryC A B C T_B = c ^ 2 * (s - a) * baryA A B C T_B := by
    have hcyc := bary_cyclic hDet T_B
    rw [hcyc.2.1, hcyc.2.2] at hTB_eq
    have hs' : (b + c + a) / 2 = s := by dsimp [s]; ring
    change a ^ 2 * ((b + c + a) / 2 - c) * baryC A B C T_B =
      c ^ 2 * ((b + c + a) / 2 - a) * baryA A B C T_B at hTB_eq
    rwa [hs'] at hTB_eq
  have hTC_eq' : b ^ 2 * (s - a) * baryA A B C T_C = a ^ 2 * (s - b) * baryB A B C T_C := by
    have hcyc1 := bary_cyclic hDet T_C
    have hcyc2 := bary_cyclic hDetB T_C
    rw [hcyc2.2.1, hcyc2.2.2, hcyc1.2.2, hcyc1.1] at hTC_eq
    have hs' : (c + a + b) / 2 = s := by dsimp [s]; ring
    change b ^ 2 * ((c + a + b) / 2 - a) * baryA A B C T_C =
      a ^ 2 * ((c + a + b) / 2 - b) * baryB A B C T_C at hTC_eq
    rwa [hs'] at hTC_eq
  -- Define the three barycentric power linear forms L₁, L₂, L₃
  let q₁ : ℝ := -(a ^ 2 * c ^ 2 * (s - b)) / (s * (b ^ 2 - c ^ 2))
  let r₁ : ℝ := a ^ 2 * b ^ 2 * (s - c) / (s * (b ^ 2 - c ^ 2))
  let p₂ : ℝ := b ^ 2 * c ^ 2 * (s - a) / (s * (c ^ 2 - a ^ 2))
  let r₂ : ℝ := -(b ^ 2 * a ^ 2 * (s - c)) / (s * (c ^ 2 - a ^ 2))
  let p₃ : ℝ := -(c ^ 2 * b ^ 2 * (s - a)) / (s * (a ^ 2 - b ^ 2))
  let q₃ : ℝ := c ^ 2 * a ^ 2 * (s - b) / (s * (a ^ 2 - b ^ 2))
  -- Construct spheres Γ₁, Γ₂, Γ₃
  have hA_bary : baryA A B C A = 1 ∧ baryB A B C A = 0 ∧ baryC A B C A = 0 :=
    bary_unique hDet (by ring) (by simp)
  have hB_bary : baryA A B C B = 0 ∧ baryB A B C B = 1 ∧ baryC A B C B = 0 :=
    bary_unique hDet (by ring) (by simp)
  have hC_bary : baryA A B C C = 0 ∧ baryB A B C C = 0 ∧ baryC A B C C = 1 :=
    bary_unique hDet (by ring) (by simp)
  obtain ⟨Γ₁, hΓ₁_r, hΓ₁⟩ := exists_sphere_with_bary_power hDet hAω hBω hCω 0 q₁ r₁ A (by
    rw [hA_bary.1, hA_bary.2.1, hA_bary.2.2]; ring)
  obtain ⟨Γ₂, hΓ₂_r, hΓ₂⟩ := exists_sphere_with_bary_power hDet hAω hBω hCω p₂ 0 r₂ B (by
    rw [hB_bary.1, hB_bary.2.1, hB_bary.2.2]; ring)
  obtain ⟨Γ₃, hΓ₃_r, hΓ₃⟩ := exists_sphere_with_bary_power hDet hAω hBω hCω p₃ q₃ 0 C (by
    rw [hC_bary.1, hC_bary.2.1, hC_bary.2.2]; ring)
  have mem_of_pow_zero : ∀ (Γ : Sphere ℝ²) (Z : ℝ²),
      0 ≤ Γ.radius → dist Z Γ.center ^ 2 - Γ.radius ^ 2 = 0 → Z ∈ Γ := by
    intro Γ Z hr h0
    change dist Z Γ.center = Γ.radius
    exact eq_of_sq_eq_sq_of_nonneg dist_nonneg hr (by linarith only [h0])
  -- Helper: for any Z ∈ ω, a^2*v*w + b^2*w*u + c^2*u*v = 0
  have hω_bary_zero : ∀ Z ∈ ω,
      a ^ 2 * baryB A B C Z * baryC A B C Z +
      b ^ 2 * baryC A B C Z * baryA A B C Z +
      c ^ 2 * baryA A B C Z * baryB A B C Z = 0 := by
    intro Z hZ
    have hpow := dist_sq_bary hDet Z ω.center
    dsimp only at hpow
    rw [mem_sphere.mp hZ, mem_sphere.mp hAω, mem_sphere.mp hBω, mem_sphere.mp hCω] at hpow
    have hsum := bary_sum A B C Z
    dsimp [a, b, c]
    linear_combination hpow + ω.radius ^ 2 * hsum
  -- Verify A, D, T_A ∈ Γ₁
  have hA_Γ₁ : A ∈ Γ₁ := mem_of_pow_zero Γ₁ A hΓ₁_r (by
    rw [hΓ₁ A, hA_bary.1, hA_bary.2.1, hA_bary.2.2]; ring)
  have hD_Γ₁ : D ∈ Γ₁ := mem_of_pow_zero Γ₁ D hΓ₁_r (by
    rw [hΓ₁ D, hDa, hDb, hDc]
    have h := pb003_bisector_pow_zero a b c s (ne_of_gt (add_pos hb_pos hc_pos)) hs_ne hbc_ne
    change -(a ^ 2 * (b / (b + c)) * (c / (b + c)) + b ^ 2 * (c / (b + c)) * 0 +
      c ^ 2 * 0 * (b / (b + c))) + 0 * 0 + q₁ * (b / (b + c)) + r₁ * (c / (b + c)) = 0
    dsimp only [q₁, r₁]
    linear_combination h)
  have hTA_Γ₁ : T_A ∈ Γ₁ := mem_of_pow_zero Γ₁ T_A hΓ₁_r (by
    rw [hΓ₁ T_A]
    have h0 := hω_bary_zero T_A hTAω
    have h1 := pb003_mix_pow_zero a b c s (baryB A B C T_A) (baryC A B C T_A) hs_ne hbc_ne hTA_eq
    change -(a ^ 2 * baryB A B C T_A * baryC A B C T_A +
      b ^ 2 * baryC A B C T_A * baryA A B C T_A +
      c ^ 2 * baryA A B C T_A * baryB A B C T_A) +
      0 * baryA A B C T_A + q₁ * baryB A B C T_A + r₁ * baryC A B C T_A = 0
    rw [h0]; dsimp only [q₁, r₁]
    linear_combination h1)
  -- Verify B, E, T_B ∈ Γ₂
  have hB_Γ₂ : B ∈ Γ₂ := mem_of_pow_zero Γ₂ B hΓ₂_r (by
    rw [hΓ₂ B, hB_bary.1, hB_bary.2.1, hB_bary.2.2]; ring)
  have hE_Γ₂ : E ∈ Γ₂ := mem_of_pow_zero Γ₂ E hΓ₂_r (by
    rw [hΓ₂ E, hE_bary.1, hE_bary.2.1, hE_bary.2.2]
    have h := pb003_bisector_pow_zero b c a s (ne_of_gt (add_pos hc_pos ha_pos)) hs_ne hca_ne
    change -(a ^ 2 * 0 * (c / (c + a)) + b ^ 2 * (c / (c + a)) * (a / (c + a)) +
      c ^ 2 * (a / (c + a)) * 0) + p₂ * (a / (c + a)) + 0 * 0 + r₂ * (c / (c + a)) = 0
    dsimp only [p₂, r₂]
    linear_combination h)
  have hTB_Γ₂ : T_B ∈ Γ₂ := mem_of_pow_zero Γ₂ T_B hΓ₂_r (by
    rw [hΓ₂ T_B]
    have h0 := hω_bary_zero T_B hTBω
    have h1 := pb003_mix_pow_zero b c a s (baryC A B C T_B) (baryA A B C T_B) hs_ne hca_ne hTB_eq'
    change -(a ^ 2 * baryB A B C T_B * baryC A B C T_B +
      b ^ 2 * baryC A B C T_B * baryA A B C T_B +
      c ^ 2 * baryA A B C T_B * baryB A B C T_B) +
      p₂ * baryA A B C T_B + 0 * baryB A B C T_B + r₂ * baryC A B C T_B = 0
    rw [h0]; dsimp only [p₂, r₂]
    linear_combination h1)
  -- Verify C, F, T_C ∈ Γ₃
  have hC_Γ₃ : C ∈ Γ₃ := mem_of_pow_zero Γ₃ C hΓ₃_r (by
    rw [hΓ₃ C, hC_bary.1, hC_bary.2.1, hC_bary.2.2]; ring)
  have hF_Γ₃ : F ∈ Γ₃ := mem_of_pow_zero Γ₃ F hΓ₃_r (by
    rw [hΓ₃ F, hF_bary.1, hF_bary.2.1, hF_bary.2.2]
    have h := pb003_bisector_pow_zero c a b s (ne_of_gt (add_pos ha_pos hb_pos)) hs_ne hab_ne
    change -(a ^ 2 * (b / (a + b)) * 0 + b ^ 2 * 0 * (a / (a + b)) +
      c ^ 2 * (a / (a + b)) * (b / (a + b))) + p₃ * (a / (a + b)) + q₃ * (b / (a + b)) + 0 * 0 = 0
    dsimp only [p₃, q₃]
    linear_combination h)
  have hTC_Γ₃ : T_C ∈ Γ₃ := mem_of_pow_zero Γ₃ T_C hΓ₃_r (by
    rw [hΓ₃ T_C]
    have h0 := hω_bary_zero T_C hTCω
    have h1 := pb003_mix_pow_zero c a b s (baryA A B C T_C) (baryB A B C T_C) hs_ne hab_ne hTC_eq'
    change -(a ^ 2 * baryB A B C T_C * baryC A B C T_C +
      b ^ 2 * baryC A B C T_C * baryA A B C T_C +
      c ^ 2 * baryA A B C T_C * baryB A B C T_C) +
      p₃ * baryA A B C T_C + q₃ * baryB A B C T_C + 0 * baryC A B C T_C = 0
    rw [h0]; dsimp only [p₃, q₃]
    linear_combination h1)
  -- Master coaxial identity: (b^2-c^2)*Pow_Γ₁(Z) + (c^2-a^2)*Pow_Γ₂(Z) + (a^2-b^2)*Pow_Γ₃(Z) = 0
  have hcoax : ∀ Z : ℝ²,
      (b ^ 2 - c ^ 2) * (dist Z Γ₁.center ^ 2 - Γ₁.radius ^ 2) +
      (c ^ 2 - a ^ 2) * (dist Z Γ₂.center ^ 2 - Γ₂.radius ^ 2) +
      (a ^ 2 - b ^ 2) * (dist Z Γ₃.center ^ 2 - Γ₃.radius ^ 2) = 0 := by
    intro Z
    rw [hΓ₁ Z, hΓ₂ Z, hΓ₃ Z]
    exact pb003_coax_real a b c s
      (a ^ 2 * baryB A B C Z * baryC A B C Z + b ^ 2 * baryC A B C Z * baryA A B C Z +
        c ^ 2 * baryA A B C Z * baryB A B C Z)
      (baryA A B C Z) (baryB A B C Z) (baryC A B C Z) hs_ne hab_ne hbc_ne hca_ne
  -- Exsimilicenter X56 has equal strictly negative power w.r.t. Γ₁ and Γ₂
  let W_a : ℝ := a ^ 2 / (s - a)
  let W_b : ℝ := b ^ 2 / (s - b)
  let W_c : ℝ := c ^ 2 / (s - c)
  have hWa_pos : 0 < W_a := div_pos (sq_pos_of_ne_zero (ne_of_gt ha_pos)) hsa_pos
  have hWb_pos : 0 < W_b := div_pos (sq_pos_of_ne_zero (ne_of_gt hb_pos)) hsb_pos
  have hWc_pos : 0 < W_c := div_pos (sq_pos_of_ne_zero (ne_of_gt hc_pos)) hsc_pos
  let W_tot : ℝ := W_a + W_b + W_c
  have hWtot_pos : 0 < W_tot := by dsimp only [W_tot]; linarith only [hWa_pos, hWb_pos, hWc_pos]
  have hWtot_ne : W_tot ≠ 0 := ne_of_gt hWtot_pos
  let u₀ : ℝ := W_a / W_tot
  let v₀ : ℝ := W_b / W_tot
  let w₀ : ℝ := W_c / W_tot
  have hu₀_pos : 0 < u₀ := div_pos hWa_pos hWtot_pos
  have hv₀_pos : 0 < v₀ := div_pos hWb_pos hWtot_pos
  have hw₀_pos : 0 < w₀ := div_pos hWc_pos hWtot_pos
  have hsum₀ : u₀ + v₀ + w₀ = 1 := by
    dsimp only [u₀, v₀, w₀]
    rw [← add_div, ← add_div]
    exact div_self hWtot_ne
  let P₀ : ℝ² := u₀ • A + v₀ • B + w₀ • C
  have hP₀_bary := bary_unique hDet hsum₀ (rfl : P₀ = u₀ • A + v₀ • B + w₀ • C)
  have hL₁_P₀ : q₁ * v₀ + r₁ * w₀ = 0 :=
    pb003_X56_lin_zero a b c s W_tot hs_ne hbc_ne (ne_of_gt hsb_pos) (ne_of_gt hsc_pos) hWtot_ne
  have hL₂_P₀ : p₂ * u₀ + r₂ * w₀ = 0 := by
    have h := pb003_X56_lin_zero b c a s W_tot hs_ne hca_ne (ne_of_gt hsc_pos) (ne_of_gt hsa_pos) hWtot_ne
    dsimp only [p₂, r₂, u₀, w₀, W_a, W_c]
    linear_combination h
  let pow0 : ℝ := -(a ^ 2 * v₀ * w₀ + b ^ 2 * w₀ * u₀ + c ^ 2 * u₀ * v₀)
  have hpow₁_P₀ : dist P₀ Γ₁.center ^ 2 - Γ₁.radius ^ 2 = pow0 := by
    rw [hΓ₁ P₀, hP₀_bary.1, hP₀_bary.2.1, hP₀_bary.2.2]
    change -(a ^ 2 * v₀ * w₀ + b ^ 2 * w₀ * u₀ + c ^ 2 * u₀ * v₀) +
      0 * u₀ + q₁ * v₀ + r₁ * w₀ = pow0
    dsimp only [pow0]; linear_combination hL₁_P₀
  have hpow₂_P₀ : dist P₀ Γ₂.center ^ 2 - Γ₂.radius ^ 2 = pow0 := by
    rw [hΓ₂ P₀, hP₀_bary.1, hP₀_bary.2.1, hP₀_bary.2.2]
    change -(a ^ 2 * v₀ * w₀ + b ^ 2 * w₀ * u₀ + c ^ 2 * u₀ * v₀) +
      p₂ * u₀ + 0 * v₀ + r₂ * w₀ = pow0
    dsimp only [pow0]; linear_combination hL₂_P₀
  have hpow0_neg : pow0 < 0 := by
    have hpos : 0 < a ^ 2 * v₀ * w₀ + b ^ 2 * w₀ * u₀ + c ^ 2 * u₀ * v₀ := by positivity
    dsimp only [pow0]; linarith only [hpos]
  have hO₁_ne_O₂ : Γ₁.center ≠ Γ₂.center := by
    intro hOeq
    have hrad_diff : Γ₂.radius ^ 2 - Γ₁.radius ^ 2 = 0 := by
      have h1 := hpow₁_P₀
      have h2 := hpow₂_P₀
      rw [hOeq] at h1
      linarith only [h1, h2]
    have hA1 := hΓ₁ A
    have hA2 := hΓ₂ A
    rw [hA_bary.1, hA_bary.2.1, hA_bary.2.2, hOeq] at hA1
    rw [hA_bary.1, hA_bary.2.1, hA_bary.2.2] at hA2
    have hp₂_zero : p₂ = 0 := by linarith only [hA1, hA2, hrad_diff]
    dsimp only [p₂] at hp₂_zero
    have hnum_pos : 0 < b ^ 2 * c ^ 2 * (s - a) := by positivity
    have hnum_zero : b ^ 2 * c ^ 2 * (s - a) = 0 :=
      (div_eq_zero_iff.mp hp₂_zero).resolve_right (mul_ne_zero hs_ne hca_ne)
    linarith only [hnum_pos, hnum_zero]
  obtain ⟨X, Y, hXY_ne, hX_Γ₁, hY_Γ₁, hX_Γ₂, hY_Γ₂, hX_Γ₃, hY_Γ₃⟩ :=
    coaxial_two_common_points Γ₁ Γ₂ Γ₃ hΓ₁_r hΓ₂_r hΓ₃_r P₀ pow0
      (b ^ 2 - c ^ 2) (c ^ 2 - a ^ 2) (a ^ 2 - b ^ 2) hab_ne
      hcoax hpow₁_P₀ hpow₂_P₀ hpow0_neg hO₁_ne_O₂
  -- Conclude all 6 Cospherical goals!
  refine ⟨X, Y, hXY_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Γ₁.center, Γ₁.radius, fun Z hZ => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl | rfl <;> assumption
  · refine ⟨Γ₁.center, Γ₁.radius, fun Z hZ => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl | rfl <;> assumption
  · refine ⟨Γ₂.center, Γ₂.radius, fun Z hZ => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl | rfl <;> assumption
  · refine ⟨Γ₂.center, Γ₂.radius, fun Z hZ => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl | rfl <;> assumption
  · refine ⟨Γ₃.center, Γ₃.radius, fun Z hZ => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl | rfl <;> assumption
  · refine ⟨Γ₃.center, Γ₃.radius, fun Z hZ => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl | rfl <;> assumption
