import Mathlib

open Polynomial
/--Let \( I_1, I_2 \subseteq K[x_1, \dots, x_n] \) be two ideals. With \( y \) an additional
indeterminate, form the ideal
\[
J := \big( y \cdot I_1 \cup (1 - y) \cdot I_2 \big) K[x_1, \dots, x_n, y] \subseteq K[x_1, \dots,
x_n, y].
\]Show that
\[
I_1 \cap I_2 = K[x_1, \dots, x_n] \cap J.
\]-/
theorem inf_eq_span_X_smul_sup_one_sub_X_smul_comap_C {K : Type} [Field K] (n : ℕ) 
    (I1 I2 : Ideal (MvPolynomial (Fin n) K)) :
    I1 ⊓ I2 = (Ideal.span {(X : (MvPolynomial (Fin n) K)[X])} • (I1.map C) ⊔
    Ideal.span {(1 - X : (MvPolynomial (Fin n) K)[X])} • (I2.map C) ).comap C := by
  let R := MvPolynomial (Fin n) K
  let S := R[X]
  let C0 : R →+* S := Polynomial.C
  let e0 : S →+* R := Polynomial.evalRingHom 0
  let e1 : S →+* R := Polynomial.evalRingHom 1
  let J : Ideal S :=
    (Ideal.span {(X : S)}) • (I1.map C0) ⊔
      (Ideal.span {(1 - X : S)}) • (I2.map C0)
  have hmap_le : ∀ (a : R) (I : Ideal R), I.map C0 ≤ Ideal.comap (Polynomial.evalRingHom a) I := by
    intro a I
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change Polynomial.eval a (Polynomial.C x) ∈ I
    rwa [Polynomial.eval_C]
  have hspan_le : ∀ (φ : S →+* R) (I : Ideal R) (s : S), φ s = 0 →
      Ideal.span {s} ≤ Ideal.comap φ I := by
    intro φ I s hs
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change φ s ∈ I
    rw [hs]
    exact I.zero_mem
  change I1 ⊓ I2 = J.comap C0
  apply le_antisymm
  · intro f hf
    rw [Ideal.mem_comap]
    have h1 : X * C0 f ∈ (Ideal.span {(X : S)}) • (I1.map C0) := by
      rw [Ideal.smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.mem_map_of_mem C0 hf.1)
    have h2 : (1 - X) * C0 f ∈ (Ideal.span {(1 - X : S)}) • (I2.map C0) := by
      rw [Ideal.smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.mem_map_of_mem C0 hf.2)
    have hsum : X * C0 f + (1 - X) * C0 f ∈ J :=
      Ideal.add_mem J (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
    have hsum_eq : X * C0 f + (1 - X) * C0 f = C0 f := by
      rw [← add_mul, add_sub_cancel, one_mul]
    rwa [hsum_eq] at hsum
  · intro f hf
    have hJ0 : J ≤ Ideal.comap e0 I2 := by
      refine sup_le ?_ ?_
      · rw [Ideal.smul_eq_mul]
        exact le_trans Ideal.mul_le_right
          (hspan_le e0 I2 (X : S) (by change Polynomial.eval 0 (X : S) = 0; exact Polynomial.eval_X))
      · rw [Ideal.smul_eq_mul]
        exact le_trans Ideal.mul_le_left (hmap_le (0 : R) I2)
    have hJ1 : J ≤ Ideal.comap e1 I1 := by
      refine sup_le ?_ ?_
      · rw [Ideal.smul_eq_mul]
        exact le_trans Ideal.mul_le_left (hmap_le (1 : R) I1)
      · rw [Ideal.smul_eq_mul]
        exact le_trans Ideal.mul_le_right
          (hspan_le e1 I1 (1 - X : S) (by
            change Polynomial.eval 1 (1 - X : S) = 0
            rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self]))
    have h0 : e0 (C0 f) ∈ I2 := hJ0 hf
    have h1 : e1 (C0 f) ∈ I1 := hJ1 hf
    change Polynomial.eval 0 (Polynomial.C f) ∈ I2 at h0
    change Polynomial.eval 1 (Polynomial.C f) ∈ I1 at h1
    rw [Polynomial.eval_C] at h0 h1
    exact ⟨h1, h0⟩
