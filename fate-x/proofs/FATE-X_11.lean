import Mathlib

/--
Definition of a Euclidean norm taking value in \(\mathbb{N}\).
-/
class EuclideanNormNat (R : Type) [CommRing R] extends Nontrivial R where
  quotient : R → R → R
  quotient_zero : ∀ a, quotient a 0 = 0
  remainder : R → R → R
  quotient_mul_add_remainder_eq : ∀ a b, b * quotient a b + remainder a b = a
  norm : R → ℕ
  remainder_lt : ∀ (a) {b}, b ≠ 0 → norm (remainder a b) < norm b
  mul_left_not_lt : ∀ (a) {b}, b ≠ 0 → ¬ norm (a * b) < norm a

/--
Let \( A = \mathbb{R}[X, Y]/(X^2 + Y^2 + 1) \). Then it is not a Euclidean domain.
-/
theorem not_isomorphic_euclideanDomain : IsEmpty <| EuclideanNormNat (((MvPolynomial ℝ (Fin 2)) ⧸ Ideal.span {(.X 0 ^ 2 + .X 1 ^ 2 + .C 1: MvPolynomial ℝ (Fin 2))})) := by
  classical
  refine ⟨fun E => ?_⟩
  let f : MvPolynomial ℝ (Fin 2) := .X 0 ^ 2 + .X 1 ^ 2 + .C 1
  let g : MvPolynomial ℝ (Fin 2) := .X 0 + .X 1 + .C 1
  let I : Ideal (MvPolynomial ℝ (Fin 2)) := Ideal.span {f}
  let a : (MvPolynomial ℝ (Fin 2)) ⧸ I := Ideal.Quotient.mk I g
  have hsq : g * g = f := by
    have h2 : (2 : MvPolynomial ℝ (Fin 2)) = 0 := by
      have h2fin : (2 : Fin 2) = 0 := by decide
      rw [← map_ofNat (MvPolynomial.C : Fin 2 →+* MvPolynomial ℝ (Fin 2)) 2, h2fin, map_zero]
    have hexp : g * g = f + 2 * (.X 0 * .X 1 + .X 0 * .C 1 + .X 1 * .C 1) := by
      dsimp [g, f]
      ring
    rw [hexp, h2, zero_mul, add_zero]
  have ha_mul : a * a = 0 := by
    change Ideal.Quotient.mk I g * Ideal.Quotient.mk I g = 0
    rw [← map_mul, hsq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have ha_ne : a ≠ 0 := by
    intro h0
    have hmem : g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    let φ : MvPolynomial ℝ (Fin 2) →+* Polynomial (Fin 2) :=
      MvPolynomial.eval₂Hom Polynomial.C (fun r => if r = 0 then Polynomial.X else 0)
    have hφq := congrArg φ hq
    rw [map_mul] at hφq
    have hφg : φ g = Polynomial.X + 1 := by
      simp [φ, g]
    have hφf : φ f = Polynomial.X ^ 2 + 1 := by
      simp [φ, f]
    rw [hφg, hφf] at hφq
    have hq_ne : φ q ≠ 0 := by
      intro hqz
      rw [hqz, mul_zero] at hφq
      have h1 := congrArg (fun p : Polynomial (Fin 2) => p.coeff 1) hφq
      simp [Polynomial.coeff_one] at h1
    have hmonic : (Polynomial.X ^ 2 + 1 : Polynomial (Fin 2)).Monic := by
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by decide)
    have hdeg := congrArg Polynomial.natDegree hφq
    rw [hmonic.natDegree_mul' hq_ne] at hdeg
    have hd1 : (Polynomial.X + 1 : Polynomial (Fin 2)).natDegree = 1 := by
      compute_degree!
    have hd2 : (Polynomial.X ^ 2 + 1 : Polynomial (Fin 2)).natDegree = 2 := by
      compute_degree!
    omega
  have hex : ∃ n : ℕ, ∃ x : (MvPolynomial ℝ (Fin 2)) ⧸ I, x ≠ 0 ∧ E.norm x = n :=
    ⟨E.norm a, a, ha_ne, rfl⟩
  let m := Nat.find hex
  obtain ⟨b, hb_ne, hb_norm⟩ := Nat.find_spec hex
  have hmin : ∀ x : (MvPolynomial ℝ (Fin 2)) ⧸ I, x ≠ 0 → m ≤ E.norm x :=
    fun x hx => Nat.find_min' hex ⟨x, hx, rfl⟩
  have hrem_lt : E.norm (E.remainder 0 b) < m := by
    dsimp only [m]
    rw [← hb_norm]
    exact E.remainder_lt 0 hb_ne
  have hrem_zero : E.remainder 0 b = 0 := by
    by_contra hne
    exact absurd (hmin _ hne) (not_le_of_gt hrem_lt)
  have h0_lt_m : E.norm 0 < m := by
    rwa [← hrem_zero]
  have h0_lt_a : E.norm 0 < E.norm a := lt_of_lt_of_le h0_lt_m (hmin a ha_ne)
  have hnot_lt : ¬ E.norm (a * a) < E.norm a := E.mul_left_not_lt a ha_ne
  rw [ha_mul] at hnot_lt
  exact hnot_lt h0_lt_a
