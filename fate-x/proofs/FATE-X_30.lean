import Mathlib

/--
Let \( A \) be a subring of a ring \( B \), such that the set \( B \setminus A \) is closed under multiplication.
Show that \( A \) is integrally closed in \( B \).
-/
theorem integrallyClosedIn_of_complement_multiplicatively_closed (B : Type) [CommRing B] (A : Subring B)
    (h : ∀ (x y : B), x ∉ A → y ∉ A → x * y ∉ A) : IsIntegrallyClosedIn A B := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨Subtype.val_injective, ?_⟩
  intro x hx
  by_cases hnt : Nontrivial A
  · suffices hxA : x ∈ A from ⟨⟨x, hxA⟩, rfl⟩
    obtain ⟨p, hp, hp0⟩ := hx
    have hstep : ∀ n : ℕ, ∀ q : Polynomial A, q.natDegree = n → q.Monic → 0 < n →
        Polynomial.aeval x q ∈ A → x ∈ A := by
      intro n
      induction n with
      | zero => intro _ _ _ h0; exact absurd h0 (lt_irrefl 0)
      | succ m ih =>
        intro q hdeg hmon _ hmem
        have hrel := Polynomial.divX_mul_X_add q
        have heval : Polynomial.aeval x q = Polynomial.aeval x q.divX * x + (q.coeff 0 : B) := by
          have := congrArg (Polynomial.aeval x) hrel
          simpa [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] using this.symm
        have hprod : Polynomial.aeval x q.divX * x ∈ A := by
          have : Polynomial.aeval x q.divX * x = Polynomial.aeval x q - (q.coeff 0 : B) := by
            rw [heval]; ring
          rw [this]
          exact A.sub_mem hmem (q.coeff 0).2
        by_cases hm : m = 0
        · subst hm
          have hdiv1 : q.divX = 1 := by
            ext k
            rw [Polynomial.coeff_divX]
            cases k with
            | zero =>
              simp only [Nat.zero_add, Polynomial.coeff_one_zero]
              simpa [hdeg] using hmon.coeff_natDegree
            | succ k =>
              rw [Polynomial.coeff_one]
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              have hlt : q.natDegree < k + 1 + 1 := by omega
              exact congrArg Subtype.val (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
          rw [hdiv1, map_one, one_mul] at hprod
          exact hprod
        · by_contra hxA
          have hqA : Polynomial.aeval x q.divX ∈ A := by
            by_contra hqnot
            exact h _ _ hqnot hxA hprod
          have hdeg_div : q.divX.natDegree = m := by
            apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
            · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
              intro k hk
              rw [Polynomial.coeff_divX]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega)
            · rw [Polynomial.coeff_divX]
              have h1 : q.coeff (m + 1) = 1 := by simpa [hdeg] using hmon.coeff_natDegree
              rw [h1]
              exact one_ne_zero
          have hmon_div : q.divX.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_div, Polynomial.coeff_divX]
            simpa [hdeg] using hmon.coeff_natDegree
          exact hxA (ih q.divX hdeg_div hmon_div (Nat.pos_of_ne_zero hm) hqA)
    have hp_pos : 0 < p.natDegree := by
      by_contra h0
      have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      have hp1 : p = 1 := hp.natDegree_eq_zero.mp hdeg0
      rw [hp1, Polynomial.eval₂_one] at hp0
      have h10 : (1 : A) = 0 := Subtype.ext hp0
      exact one_ne_zero h10
    exact hstep p.natDegree p rfl hp hp_pos (by rw [Polynomial.aeval_def, hp0]; exact A.zero_mem)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h01 : (0 : B) = 1 := congrArg Subtype.val (Subsingleton.elim (0 : A) 1)
    have hx0 : x = 0 := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [← h01]
        _ = 0 := mul_zero x
    exact ⟨0, by simp [hx0]⟩
