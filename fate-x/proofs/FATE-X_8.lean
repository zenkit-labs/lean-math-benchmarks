import Mathlib

open Quaternion

private lemma mul_eq_zero_imp_quaternion (x y : ℍ[ℝ, (-1 : ℝ), (-1 : ℝ)]) (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  rcases x with ⟨xr, xi, xj, xk⟩
  rcases y with ⟨yr, yi, yj, yk⟩
  have hnorm : (xr ^ 2 + xi ^ 2 + xj ^ 2 + xk ^ 2) *
      (yr ^ 2 + yi ^ 2 + yj ^ 2 + yk ^ 2) = 0 := by
    have hre := congrArg QuaternionAlgebra.re h
    have hi := congrArg QuaternionAlgebra.imI h
    have hj := congrArg QuaternionAlgebra.imJ h
    have hk := congrArg QuaternionAlgebra.imK h
    simp only [QuaternionAlgebra.mul_re, QuaternionAlgebra.mul_imI, QuaternionAlgebra.mul_imJ,
      QuaternionAlgebra.mul_imK, QuaternionAlgebra.zero_re, QuaternionAlgebra.zero_imI,
      QuaternionAlgebra.zero_imJ, QuaternionAlgebra.zero_imK, zero_mul, add_zero] at hre hi hj hk
    have hsq : (xr ^ 2 + xi ^ 2 + xj ^ 2 + xk ^ 2) *
        (yr ^ 2 + yi ^ 2 + yj ^ 2 + yk ^ 2) =
        (xr * yr + (-1) * xi * yi + (-1) * xj * yj - (-1) * (-1) * xk * yk) ^ 2 +
        (xr * yi + xi * yr - (-1) * xj * yk + (-1) * xk * yj) ^ 2 +
        (xr * yj + (-1) * xi * yk + xj * yr - (-1) * xk * yi) ^ 2 +
        (xr * yk + xi * yj - xj * yi + xk * yr) ^ 2 := by ring
    rw [hsq, hre, hi, hj, hk]
    ring
  rcases mul_eq_zero.mp hnorm with hx | hy
  · left
    ext <;> simp only [QuaternionAlgebra.zero_re, QuaternionAlgebra.zero_imI,
      QuaternionAlgebra.zero_imJ, QuaternionAlgebra.zero_imK] <;>
      nlinarith [sq_nonneg xr, sq_nonneg xi, sq_nonneg xj, sq_nonneg xk]
  · right
    ext <;> simp only [QuaternionAlgebra.zero_re, QuaternionAlgebra.zero_imI,
      QuaternionAlgebra.zero_imJ, QuaternionAlgebra.zero_imK] <;>
      nlinarith [sq_nonneg yr, sq_nonneg yi, sq_nonneg yj, sq_nonneg yk]

private def swapEquiv (a b : ℝ) : ℍ[ℝ, a, b] ≃ₐ[ℝ] ℍ[ℝ, b, a] where
  toFun q := ⟨q.re, q.imJ, q.imI, -q.imK⟩
  invFun q := ⟨q.re, q.imJ, q.imI, -q.imK⟩
  left_inv q := by rcases q with ⟨r, i, j, k⟩; ext <;> dsimp; ring
  right_inv q := by rcases q with ⟨r, i, j, k⟩; ext <;> dsimp; ring
  map_mul' x y := by
    rcases x with ⟨xr, xi, xj, xk⟩
    rcases y with ⟨yr, yi, yj, yk⟩
    ext <;> simp only [QuaternionAlgebra.mul_re, QuaternionAlgebra.mul_imI,
      QuaternionAlgebra.mul_imJ, QuaternionAlgebra.mul_imK] <;> ring
  map_add' x y := by
    rcases x with ⟨xr, xi, xj, xk⟩
    rcases y with ⟨yr, yi, yj, yk⟩
    ext <;> simp only [QuaternionAlgebra.add_re, QuaternionAlgebra.add_imI,
      QuaternionAlgebra.add_imJ, QuaternionAlgebra.add_imK]
    ring
  commutes' r := by
    ext <;> simp only [Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_re,
      QuaternionAlgebra.smul_imI, QuaternionAlgebra.smul_imJ, QuaternionAlgebra.smul_imK,
      QuaternionAlgebra.one_re, QuaternionAlgebra.one_imI, QuaternionAlgebra.one_imJ,
      QuaternionAlgebra.one_imK, smul_eq_mul, mul_one, mul_zero, neg_zero]

private noncomputable def equivHamilton {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    ℍ[ℝ, a, b] ≃ₐ[ℝ] ℍ[ℝ, (-1 : ℝ), (-1 : ℝ)] :=
  let sa : ℝ := Real.sqrt (-a)
  let sb : ℝ := Real.sqrt (-b)
  have hsa_ne : sa ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hsb_ne : sb ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have ha_eq : a = -(sa ^ 2) := by
    have h := Real.sq_sqrt (show 0 ≤ -a by linarith)
    linarith
  have hb_eq : b = -(sb ^ 2) := by
    have h := Real.sq_sqrt (show 0 ≤ -b by linarith)
    linarith
  { toFun := fun q => ⟨q.re, sa * q.imI, sb * q.imJ, sa * sb * q.imK⟩
    invFun := fun q => ⟨q.re, q.imI / sa, q.imJ / sb, q.imK / (sa * sb)⟩
    left_inv := fun q => by
      ext
      · rfl
      · exact mul_div_cancel_left₀ q.imI hsa_ne
      · exact mul_div_cancel_left₀ q.imJ hsb_ne
      · exact mul_div_cancel_left₀ q.imK (mul_ne_zero hsa_ne hsb_ne)
    right_inv := fun q => by
      ext
      · rfl
      · exact mul_div_cancel₀ q.imI hsa_ne
      · exact mul_div_cancel₀ q.imJ hsb_ne
      · exact mul_div_cancel₀ q.imK (mul_ne_zero hsa_ne hsb_ne)
    map_mul' := fun x y => by
      rcases x with ⟨xr, xi, xj, xk⟩
      rcases y with ⟨yr, yi, yj, yk⟩
      ext <;> simp only [QuaternionAlgebra.mul_re, QuaternionAlgebra.mul_imI,
        QuaternionAlgebra.mul_imJ, QuaternionAlgebra.mul_imK, ha_eq, hb_eq] <;> ring
    map_add' := fun x y => by
      rcases x with ⟨xr, xi, xj, xk⟩
      rcases y with ⟨yr, yi, yj, yk⟩
      ext <;> simp only [QuaternionAlgebra.add_re, QuaternionAlgebra.add_imI,
        QuaternionAlgebra.add_imJ, QuaternionAlgebra.add_imK] <;> ring
    commutes' := fun r => by
      ext <;> simp only [Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_re,
        QuaternionAlgebra.smul_imI, QuaternionAlgebra.smul_imJ, QuaternionAlgebra.smul_imK,
        QuaternionAlgebra.one_re, QuaternionAlgebra.one_imI, QuaternionAlgebra.one_imJ,
        QuaternionAlgebra.one_imK, smul_eq_mul, mul_one, mul_zero] }

private def mat2 (p q r s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then p else q) else (if j = 0 then r else s)

@[simp] private lemma mat2_00 (p q r s : ℝ) : mat2 p q r s 0 0 = p := rfl
@[simp] private lemma mat2_01 (p q r s : ℝ) : mat2 p q r s 0 1 = q := rfl
@[simp] private lemma mat2_10 (p q r s : ℝ) : mat2 p q r s 1 0 = r := rfl
@[simp] private lemma mat2_11 (p q r s : ℝ) : mat2 p q r s 1 1 = s := rfl

private lemma mat2_ext {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private noncomputable def equivMatrixOfPosLeft {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    ℍ[ℝ, a, b] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  let sa : ℝ := Real.sqrt a
  have hsa_ne : sa ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have ha_eq : a = sa ^ 2 := (Real.sq_sqrt (le_of_lt ha)).symm
  { toFun := fun q =>
      mat2 (q.re + sa * q.imI) (b * q.imJ + sa * b * q.imK)
           (q.imJ - sa * q.imK) (q.re - sa * q.imI)
    invFun := fun M =>
      ⟨(M 0 0 + M 1 1) / 2,
       (M 0 0 - M 1 1) / (2 * sa),
       (M 0 1 / b + M 1 0) / 2,
       (M 0 1 / b - M 1 0) / (2 * sa)⟩
    left_inv := fun q => by
      rcases q with ⟨qr, qi, qj, qk⟩
      ext
      · simp only [mat2_00, mat2_11]; ring
      · simp only [mat2_00, mat2_11]; field_simp [hsa_ne]; ring
      · simp only [mat2_01, mat2_10]; field_simp [hb]; ring
      · simp only [mat2_01, mat2_10]; field_simp [hb, hsa_ne]; ring
    right_inv := fun M => by
      apply mat2_ext <;> dsimp [mat2]
      · field_simp [hsa_ne]; ring
      · field_simp [hsa_ne, hb]; ring
      · field_simp [hsa_ne, hb]; ring
      · field_simp [hsa_ne]; ring
    map_mul' := fun x y => by
      rcases x with ⟨xr, xi, xj, xk⟩
      rcases y with ⟨yr, yi, yj, yk⟩
      apply mat2_ext <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11,
          QuaternionAlgebra.mul_re, QuaternionAlgebra.mul_imI,
          QuaternionAlgebra.mul_imJ, QuaternionAlgebra.mul_imK] <;>
        rw [ha_eq] <;> ring
    map_add' := fun x y => by
      rcases x with ⟨xr, xi, xj, xk⟩
      rcases y with ⟨yr, yi, yj, yk⟩
      apply mat2_ext <;>
        simp only [Matrix.add_apply, mat2_00, mat2_01, mat2_10, mat2_11,
          QuaternionAlgebra.add_re, QuaternionAlgebra.add_imI,
          QuaternionAlgebra.add_imJ, QuaternionAlgebra.add_imK] <;> ring
    commutes' := fun r => by
      apply mat2_ext <;>
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply] }

/--
Let $A, B \in \mathbb{Q}^\times$ be rational numbers. Consider the quaternion ring
$$
D_{A, B, \mathbb{R}} = \{a+b\boldsymbol{i} +c\boldsymbol{j}+d\boldsymbol{k}\;|\; a,b,c,d \in
\mathbb{R}\}$$
in which the multiplication satisfies relations: $\boldsymbol{i}^2 = A$, $\boldsymbol{j}^ 2 = B$,
and $\boldsymbol{i}\boldsymbol{j}= -\boldsymbol{j}\boldsymbol{i} = \boldsymbol{k}$.
Show that $D_{A, B, \mathbb{R}}$ is either isomorphic to $\mathbb{H}$ (Hamilton quaternion) or
isomorphic to $\mathrm{Mat}_{2\times 2}(\mathbb{R})$ as $\mathbb{R}$-algebras.
-/
theorem quaternionAlgebra_isomorphic_to_matrix_ring_or_quaternion_ring
    (A B : ℚ) (ha : A ≠ 0) (hb : B ≠ 0) :
    ((Nonempty (ℍ[ℝ, A, B] ≃ₐ[ℝ] ℍ[ℝ, -1, -1])) ∨ (Nonempty (ℍ[ℝ, A, B] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)))
    ∧ IsEmpty (Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] ℍ[ℝ, -1, -1]) := by
  have haR : (A : ℝ) ≠ 0 := by exact_mod_cast ha
  have hbR : (B : ℝ) ≠ 0 := by exact_mod_cast hb
  constructor
  · rcases lt_or_gt_of_ne haR with ha_neg | ha_pos
    · rcases lt_or_gt_of_ne hbR with hb_neg | hb_pos
      · exact Or.inl ⟨equivHamilton ha_neg hb_neg⟩
      · exact Or.inr ⟨(swapEquiv (A : ℝ) (B : ℝ)).trans (equivMatrixOfPosLeft hb_pos haR)⟩
    · exact Or.inr ⟨equivMatrixOfPosLeft ha_pos hbR⟩
  · refine ⟨fun e => ?_⟩
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 0
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 0 1
    have hmul : M₁ * M₂ = 0 := by
      apply mat2_ext <;> simp [M₁, M₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hM₁ : M₁ ≠ 0 := by
      intro h
      have h00 := congrFun (congrFun h 0) 0
      simp [M₁] at h00
    have hM₂ : M₂ ≠ 0 := by
      intro h
      have h11 := congrFun (congrFun h 1) 1
      simp [M₂] at h11
    have he0 : e M₁ * e M₂ = 0 := by
      rw [← map_mul, hmul, map_zero]
    rcases mul_eq_zero_imp_quaternion (e M₁) (e M₂) he0 with h1 | h2
    · exact hM₁ (e.injective (by simpa using h1))
    · exact hM₂ (e.injective (by simpa using h2))
