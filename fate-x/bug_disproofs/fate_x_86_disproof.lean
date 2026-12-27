import Mathlib

-- Formal disproof of the benchmark formalization of FATE-X_86 (fate-x::86).
-- The benchmark wrote `MvPolynomial A (Fin 2)` instead of `MvPolynomial (Fin 2) A`,
-- swapping the variable type and coefficient ring. For A = ℚ,
-- ringKrullDim (MvPolynomial ℚ (Fin 2)) ≥ 3, ringKrullDim ℚ = 0,
-- and ringKrullDim (Polynomial ℚ) ≤ 1, contradicting 3 + 0 ≤ 2 * 1.

private lemma ringKrullDim_poly_rat_le_one : ringKrullDim (Polynomial ℚ) ≤ 1 := by
  rw [ringKrullDim, Order.krullDim]
  apply iSup_le
  intro p
  by_contra hlen
  have h2 : 2 ≤ p.length := by
    by_contra hlt
    push_neg at hlt
    have hle1 : (p.length : WithBot ℕ∞) ≤ 1 := by
      have : p.length ≤ 1 := by omega
      exact_mod_cast this
    exact hlen hle1
  let i0 : Fin (p.length + 1) := ⟨0, by omega⟩
  let i1 : Fin (p.length + 1) := ⟨1, by omega⟩
  let i2 : Fin (p.length + 1) := ⟨2, by omega⟩
  have h01 : p i0 < p i1 := p.strictMono (show i0 < i1 by simp [i0, i1, Fin.lt_def])
  have h12 : p i1 < p i2 := p.strictMono (show i1 < i2 by simp [i1, i2, Fin.lt_def])
  have hne : (p i1).asIdeal ≠ ⊥ := by
    intro hb
    have : (p i0).asIdeal < ⊥ := hb ▸ h01
    exact not_lt_bot this
  have hmax : (p i1).asIdeal.IsMaximal := IsPrime.to_maximal_ideal hne
  have heq : (p i1).asIdeal = (p i2).asIdeal := hmax.eq_of_le (p i2).isPrime.ne_top h12.le
  exact (ne_of_lt h12) (PrimeSpectrum.ext heq)

private noncomputable def projMap (k : ℕ) : MvPolynomial ℚ (Fin 2) →+* MvPolynomial (Fin k) (Fin 2) :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun q =>
    if h : ∃ n : Fin k, (n : ℚ) = q then MvPolynomial.X h.choose else 0)

private lemma ker_projMap_isPrime (k : ℕ) : (RingHom.ker (projMap k)).IsPrime := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : IsDomain (Fin 2) := inferInstanceAs (IsDomain (ZMod 2))
  exact RingHom.ker_isPrime (projMap k)

private lemma ker_projMap_strict (k : ℕ) :
    RingHom.ker (projMap (k + 1)) < RingHom.ker (projMap k) := by
  apply lt_of_le_of_ne
  · intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    let g : MvPolynomial (Fin (k + 1)) (Fin 2) →+* MvPolynomial (Fin k) (Fin 2) :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun n =>
        if h : n.val < k then MvPolynomial.X ⟨n.val, h⟩ else 0)
    have hcomp : projMap k = g.comp (projMap (k + 1)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [projMap, g]
      · intro q
        simp only [RingHom.comp_apply, projMap, g, MvPolynomial.eval₂Hom_X']
        by_cases h1 : ∃ n : Fin k, (n : ℚ) = q
        · have h2 : ∃ n : Fin (k + 1), (n : ℚ) = q := ⟨⟨h1.choose.val, by omega⟩, h1.choose_spec⟩
          rw [dif_pos h1, dif_pos h2, MvPolynomial.eval₂Hom_X']
          have heq : h2.choose.val = h1.choose.val := by
            have := h2.choose_spec.trans h1.choose_spec.symm
            exact_mod_cast this
          have hlt : h2.choose.val < k := by rw [heq]; exact h1.choose.isLt
          rw [dif_pos hlt]
          congr 1; ext; exact heq.symm
        · rw [dif_neg h1]
          by_cases h2 : ∃ n : Fin (k + 1), (n : ℚ) = q
          · rw [dif_pos h2, MvPolynomial.eval₂Hom_X']
            have hnotlt : ¬ h2.choose.val < k := by
              intro hlt
              exact h1 ⟨⟨h2.choose.val, hlt⟩, h2.choose_spec⟩
            rw [dif_neg hnotlt]
          · rw [dif_neg h2, map_zero]
    rw [hcomp, RingHom.comp_apply, hf, map_zero]
  · intro heq
    have hmem : MvPolynomial.X (k : ℚ) ∈ RingHom.ker (projMap k) := by
      rw [RingHom.mem_ker, projMap, MvPolynomial.eval₂Hom_X']
      have hno : ¬ ∃ n : Fin k, (n : ℚ) = (k : ℚ) := by
        rintro ⟨n, hn⟩
        have : n.val = k := by exact_mod_cast hn
        omega
      rw [dif_neg hno]
    rw [← heq, RingHom.mem_ker, projMap, MvPolynomial.eval₂Hom_X'] at hmem
    have hyes : ∃ n : Fin (k + 1), (n : ℚ) = (k : ℚ) := ⟨⟨k, by omega⟩, rfl⟩
    rw [dif_pos hyes] at hmem
    exact MvPolynomial.X_ne_zero _ hmem

theorem dimension_convex_is_FALSE :
    ¬ (∀ (A : Type) [CommRing A],
      ringKrullDim (MvPolynomial A (Fin 2)) + ringKrullDim A ≤ 2 * ringKrullDim (Polynomial A)) := by
  intro h
  have hQ := h ℚ
  have h0 : ringKrullDim ℚ = 0 := ringKrullDim_eq_zero_of_field ℚ
  have h1 : ringKrullDim (Polynomial ℚ) ≤ 1 := ringKrullDim_poly_rat_le_one
  have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial ℚ (Fin 2)) := by
    let p : LTSeries (PrimeSpectrum (MvPolynomial ℚ (Fin 2))) := {
      length := 3
      toFun := fun i => ⟨RingHom.ker (projMap (3 - i.val)), ker_projMap_isPrime _⟩
      step := fun i => by
        show RingHom.ker (projMap (3 - i.val)) < RingHom.ker (projMap (3 - (i.val + 1)))
        have : 3 - i.val = (3 - (i.val + 1)) + 1 := by omega
        rw [this]
        exact ker_projMap_strict _
    }
    exact le_iSup (fun q : LTSeries (PrimeSpectrum (MvPolynomial ℚ (Fin 2))) => (q.length : WithBot ℕ∞)) p
  rw [h0, add_zero] at hQ
  have h2 : 2 * ringKrullDim (Polynomial ℚ) ≤ 2 := by
    calc 2 * ringKrullDim (Polynomial ℚ) ≤ 2 * 1 := by
          exact mul_le_mul_of_nonneg_left h1 (by decide : (0 : WithBot ℕ∞) ≤ 2)
      _ = 2 := by norm_num
  have h32 : (3 : WithBot ℕ∞) ≤ 2 := le_trans (le_trans h3 hQ) h2
  exact absurd h32 (by decide)
