import Mathlib

/--
For a commutative ring \(R\) and \(n \in \mathbb{N}\) such that \(2\) is invertible in \(R\).
If \(A \in SO(2n + 1,  R)\), then \(det(I - A) = 0\).-/
theorem determinant_eq_zero (R : Type) [CommRing R] (n : ℕ) (h2_inv : IsUnit (2 : R))
    (A : Matrix.specialOrthogonalGroup (Fin (2 * n + 1)) R) : (1 - A.1).det = 0 := by
  letI : StarRing R := starRingOfComm
  have hmem : A.1 ∈ Matrix.specialOrthogonalGroup (Fin (2 * n + 1)) R := A.2
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hmem
  obtain ⟨horth, hdet⟩ := hmem
  rw [Matrix.mem_orthogonalGroup_iff] at horth
  have hstar : star A.1 = A.1.transpose := by
    ext i j
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    rfl
  rw [hstar] at horth
  have hfactor : 1 - A.1 = (-A.1) * (1 - A.1.transpose) := by
    rw [mul_sub, mul_one, neg_mul, horth]
    abel
  have hneg : (-A.1).det = -1 := by
    rw [Matrix.det_neg, Fintype.card_fin, hdet]
    have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
    rw [hodd.neg_one_pow, mul_one]
  have heq : (1 - A.1).det = -(1 - A.1).det := by
    calc
      (1 - A.1).det = ((-A.1) * (1 - A.1.transpose)).det := by rw [hfactor]
      _ = (-A.1).det * (1 - A.1.transpose).det := Matrix.det_mul _ _
      _ = (-1) * (1 - A.1.transpose).det := by rw [hneg]
      _ = -(1 - A.1).transpose.det := by rw [Matrix.transpose_sub, Matrix.transpose_one]; ring
      _ = -(1 - A.1).det := by rw [Matrix.det_transpose]
  have htwo : (2 : R) * (1 - A.1).det = 0 := by
    calc (2 : R) * (1 - A.1).det = (1 - A.1).det + (1 - A.1).det := by ring
    _ = (1 - A.1).det + -(1 - A.1).det := by nth_rw 2 [heq]
    _ = 0 := by ring
  exact (h2_inv.mul_right_eq_zero).mp htwo
