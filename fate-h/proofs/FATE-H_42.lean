import Mathlib

open IntermediateField AdjoinRoot Polynomial

/--Let \( K \) be a field with \( \operatorname{char}(K) \neq 2 \). Consider Galois extensions
\( L/K \) with \( \operatorname{Gal}(L/K) \cong (\mathbb{Z}/2\mathbb{Z})^2 \). Let \( c \in L^\times
\) be a nonsquare, and let \( E = K(\sqrt{c}) \). Prove that \( E \) is Galois over \( K \) if and
only if for each \( \sigma \in \operatorname{Gal}(L/K) \), the ratio \( \sigma(c)/c \) is a square
in \( L \).-/
theorem isGalois_adjoin_iff_isSquare (K L : Type) [Field K] [Field L] (h : ¬ CharP K 2) [Algebra K L] [IsGalois K L]
    (f : (L ≃ₐ[K] L) ≃* Multiplicative (ZMod 2 × ZMod 2)) (c : Lˣ) (hc : c.1 ≠ 0)
    (hcs : ¬ IsSquare c.1) [Fact (Irreducible (X ^ 2 - C c.1))] :
    IsGalois K (AdjoinRoot (X ^ 2 - C c.1)) ↔ ∀ σ : (L ≃ₐ[K] L), IsSquare (σ c / c) := by
  classical
  let P : L[X] := X ^ 2 - C c.1
  let E := AdjoinRoot P
  let α : E := AdjoinRoot.root P
  have h2K : (2 : K) ≠ 0 := by
    intro h2
    apply h
    refine ⟨fun n => ?_⟩
    constructor
    · intro hn
      have hdiv := (Nat.div_add_mod n 2).symm
      have hmod : ((n % 2 : ℕ) : K) = 0 := by
        have : ((2 * (n / 2) + n % 2 : ℕ) : K) = 0 := hdiv ▸ hn
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add] at this
        exact this
      have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
      have h0 : n % 2 = 0 := by
        interval_cases hm : n % 2
        · rfl
        · simp at hmod
      exact Nat.dvd_of_mod_eq_zero h0
    · rintro ⟨k, rfl⟩
      simp [h2]
  have h2L : (2 : L) ≠ 0 := by
    intro h2
    have h2' : algebraMap K L (2 : K) = algebraMap K L 0 := by
      rw [map_ofNat, map_zero]
      exact h2
    exact h2K ((algebraMap K L).injective h2')
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C c.1 (by norm_num)
  have hP_deg : P.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero]
    simp [P]
  have hα_sq : α ^ 2 = algebraMap L E c.1 := by
    have hroot : P.eval₂ (AdjoinRoot.of P) α = 0 := AdjoinRoot.eval₂_root P
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hroot
    exact sub_eq_zero.mp hroot
  have hrep : ∀ x : E, ∃ u v : L, x = algebraMap L E u + algebraMap L E v * α := by
    intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    let r : L[X] := g %ₘ P
    have hmk : AdjoinRoot.mk P g = AdjoinRoot.mk P r := by
      have hdiv := (Polynomial.modByMonic_add_div g hP_monic).symm
      calc AdjoinRoot.mk P g
          = AdjoinRoot.mk P (r + P * (g /ₘ P)) := congrArg (AdjoinRoot.mk P) hdiv
        _ = AdjoinRoot.mk P r + AdjoinRoot.mk P P * AdjoinRoot.mk P (g /ₘ P) := by
            rw [map_add, map_mul]
        _ = AdjoinRoot.mk P r := by rw [AdjoinRoot.mk_self, zero_mul, add_zero]
    have hr_deg : r.degree < (2 : WithBot ℕ) := by
      rw [← hP_deg]
      exact Polynomial.degree_modByMonic_lt g hP_monic
    have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · have h0 : r.coeff (n + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr_deg (by exact_mod_cast Nat.le_add_left 2 n))
        simp [h0, Polynomial.coeff_C_mul_X]
    refine ⟨r.coeff 0, r.coeff 1, ?_⟩
    change AdjoinRoot.mk P g = _
    rw [hmk]
    conv_lhs => rw [hr_eq]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  constructor
  · intro hG σ
    haveI : IsGalois K E := hG
    let τ : E ≃ₐ[K] E := σ.liftNormal E
    have hτ : ∀ x : L, τ (algebraMap L E x) = algebraMap L E (σ x) := σ.liftNormal_commutes E
    obtain ⟨u, v, huv⟩ := hrep (τ α)
    have hsq1 : (τ α) ^ 2 = algebraMap L E (σ c.1) := by
      rw [← map_pow, hα_sq, hτ]
    have hsq2 : (τ α) ^ 2 = algebraMap L E (u ^ 2 + v ^ 2 * c.1) + algebraMap L E (2 * u * v) * α := by
      rw [huv]
      calc (algebraMap L E u + algebraMap L E v * α) ^ 2
          = (algebraMap L E u) ^ 2 + (algebraMap L E v) ^ 2 * α ^ 2 +
              2 * algebraMap L E u * algebraMap L E v * α := by ring
        _ = (algebraMap L E u) ^ 2 + (algebraMap L E v) ^ 2 * algebraMap L E c.1 +
              2 * algebraMap L E u * algebraMap L E v * α := by rw [hα_sq]
        _ = algebraMap L E (u ^ 2 + v ^ 2 * c.1) + algebraMap L E (2 * u * v) * α := by
            simp only [map_add, map_mul, map_pow, map_ofNat]
    have hlin : algebraMap L E (2 * u * v) * α = algebraMap L E (σ c.1 - u ^ 2 - v ^ 2 * c.1) := by
      have heq : algebraMap L E (u ^ 2 + v ^ 2 * c.1) + algebraMap L E (2 * u * v) * α =
          algebraMap L E (σ c.1) := hsq2.symm.trans hsq1
      simp only [map_sub, map_add, map_mul, map_pow] at heq ⊢
      linear_combination heq
    by_cases h2uv : 2 * u * v = 0
    · have huv0 : u = 0 ∨ v = 0 := by
        rcases mul_eq_zero.mp h2uv with h2u | hv
        · rcases mul_eq_zero.mp h2u with h2 | hu
          · exact absurd h2 h2L
          · exact Or.inl hu
        · exact Or.inr hv
      rcases huv0 with rfl | rfl
      · have hvc : v ^ 2 * c.1 = σ c.1 := by
          apply (algebraMap L E).injective
          have := hsq2.symm.trans hsq1
          simpa using this
        refine ⟨v, ?_⟩
        change σ c.1 / c.1 = v * v
        rw [← hvc, sq, mul_div_cancel_right₀ _ hc]
      · exfalso
        have huc : u ^ 2 = σ c.1 := by
          apply (algebraMap L E).injective
          have := hsq2.symm.trans hsq1
          simpa using this
        apply hcs
        refine ⟨σ.symm u, ?_⟩
        calc c.1 = σ.symm (σ c.1) := (σ.symm_apply_apply c.1).symm
          _ = σ.symm (u ^ 2) := by rw [huc]
          _ = σ.symm u * σ.symm u := by rw [sq, map_mul]
    · exfalso
      have hα_mem : α = algebraMap L E ((σ c.1 - u ^ 2 - v ^ 2 * c.1) / (2 * u * v)) := by
        have hne : algebraMap L E (2 * u * v) ≠ 0 := by
          intro h0
          exact h2uv ((algebraMap L E).injective (by simpa using h0))
        apply mul_left_cancel₀ hne
        rw [hlin, ← map_mul, mul_div_cancel₀ _ h2uv]
      apply hcs
      refine ⟨(σ c.1 - u ^ 2 - v ^ 2 * c.1) / (2 * u * v), ?_⟩
      apply (algebraMap L E).injective
      rw [map_mul, ← sq, ← hα_mem, hα_sq]
  · intro hsq
    haveI hsepLE : Algebra.IsSeparable L E := by
      refine ⟨fun x => ?_⟩
      obtain ⟨u, v, rfl⟩ := hrep x
      by_cases hv : v = 0
      · subst hv
        simp only [map_zero, zero_mul, add_zero]
        exact (Polynomial.separable_X_sub_C (x := u)).of_dvd
          (minpoly.dvd L (algebraMap L E u) (by simp))
      · let Q : L[X] := (X - C u) ^ 2 - C (v ^ 2 * c.1)
        have hQ_eval : Polynomial.aeval (algebraMap L E u + algebraMap L E v * α) Q = 0 := by
          simp only [Q, map_sub, map_pow, aeval_X, aeval_C, map_mul]
          calc (algebraMap L E u + algebraMap L E v * α - algebraMap L E u) ^ 2 -
                algebraMap L E v ^ 2 * algebraMap L E c.1
              = algebraMap L E v ^ 2 * α ^ 2 - algebraMap L E v ^ 2 * algebraMap L E c.1 := by ring
            _ = 0 := by rw [hα_sq, sub_self]
        have hvc : v ^ 2 * c.1 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hv) hc
        have hQ_deriv : Polynomial.derivative Q = C (2 : L) * (X - C u) := by
          simp [Q, Polynomial.derivative_pow]
        have hQ_sep : Q.Separable := by
          rw [Polynomial.separable_def']
          refine ⟨C (-(v ^ 2 * c.1)⁻¹), C ((2 : L)⁻¹ * (v ^ 2 * c.1)⁻¹) * (X - C u), ?_⟩
          rw [hQ_deriv]
          have h1 : C (-(v ^ 2 * c.1)⁻¹) * ((X - C u) ^ 2 - C (v ^ 2 * c.1)) +
              C ((2 : L)⁻¹ * (v ^ 2 * c.1)⁻¹) * (X - C u) * (C (2 : L) * (X - C u)) =
              C ((-(v ^ 2 * c.1)⁻¹ + (2 : L)⁻¹ * (v ^ 2 * c.1)⁻¹ * 2)) * (X - C u) ^ 2 +
              C ((v ^ 2 * c.1)⁻¹ * (v ^ 2 * c.1)) := by
            simp only [map_add, map_mul, map_neg]
            ring
          rw [h1]
          have ha : -(v ^ 2 * c.1)⁻¹ + (2 : L)⁻¹ * (v ^ 2 * c.1)⁻¹ * 2 = 0 := by
            field_simp [h2L, hvc]
          have hb : (v ^ 2 * c.1)⁻¹ * (v ^ 2 * c.1) = 1 := inv_mul_cancel₀ hvc
          rw [ha, hb, map_zero, zero_mul, zero_add, map_one]
        exact hQ_sep.of_dvd (minpoly.dvd L _ hQ_eval)
    haveI hsepKE : Algebra.IsSeparable K E := Algebra.IsSeparable.trans K L E
    have hnormKE : Normal K E := by
      rw [normal_iff]
      let S : Set E := Set.range (algebraMap L E) ∪ {α}
      have hS_splits : ∀ y ∈ S, IsIntegral K y ∧ (minpoly K y).Splits (algebraMap K E) := by
        intro y hy
        refine ⟨Algebra.IsSeparable.isIntegral K y, ?_⟩
        rcases hy with ⟨z, rfl⟩ | rfl
        · have hmin : minpoly K (algebraMap L E z) = minpoly K z :=
            minpoly.algHom_eq (IsScalarTower.toAlgHom K L E) (algebraMap L E).injective z
          rw [hmin, IsScalarTower.algebraMap_eq K L E]
          exact Polynomial.splits_comp_of_splits (algebraMap K L) (algebraMap L E)
            ((inferInstance : Normal K L).splits z)
        · letI : Fintype (L ≃ₐ[K] L) := Fintype.ofEquiv _ f.symm.toEquiv
          let PL : L[X] := ∏ σ : L ≃ₐ[K] L, (X ^ 2 - C (σ c.1))
          have hPL_inv : ∀ τ : L ≃ₐ[K] L, PL.map τ.toRingHom = PL := by
            intro τ
            dsimp only [PL]
            rw [Polynomial.map_prod]
            refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
            simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
            rfl
          have hcoeff_mem : ∀ k : ℕ, ∃ a : K, algebraMap K L a = PL.coeff k := by
            intro k
            have hmem : PL.coeff k ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
              rw [IntermediateField.mem_fixedField_iff]
              intro τ _
              change τ (PL.coeff k) = PL.coeff k
              have := congrArg (fun q : L[X] => q.coeff k) (hPL_inv τ)
              simpa [Polynomial.coeff_map] using this
            rw [InfiniteGalois.fixedField_bot] at hmem
            exact IntermediateField.mem_bot.mp hmem
          choose coeffK hcoeffK using hcoeff_mem
          let PK : K[X] := ∑ k ∈ PL.support, Polynomial.monomial k (coeffK k)
          have hPK_map : PK.map (algebraMap K L) = PL := by
            dsimp only [PK]
            rw [Polynomial.map_sum]
            simp only [Polynomial.map_monomial, hcoeffK]
            exact (Polynomial.as_sum_support PL).symm
          have hPL_monic : PL.Monic :=
            Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_pow_sub_C _ (by norm_num)
          have hPK_ne : PK ≠ 0 := by
            intro h0
            rw [h0, Polynomial.map_zero] at hPK_map
            exact hPL_monic.ne_zero hPK_map.symm
          have hPK_eval : Polynomial.aeval α PK = 0 := by
            rw [← Polynomial.aeval_map_algebraMap L, hPK_map]
            dsimp only [PL]
            rw [map_prod]
            refine Finset.prod_eq_zero (Finset.mem_univ (1 : L ≃ₐ[K] L)) ?_
            simp [hα_sq]
          have hPK_splits : PK.Splits (algebraMap K E) := by
            rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.splits_map_iff, hPK_map]
            refine Polynomial.splits_prod _ fun σ _ => ?_
            rw [← Polynomial.splits_id_iff_splits]
            obtain ⟨d, hd⟩ := hsq σ
            have hdc : σ c.1 = d ^ 2 * c.1 := by
              have hd' : σ c.1 / c.1 = d ^ 2 := by simpa [sq] using hd
              exact (div_eq_iff hc).mp hd'
            have hfac : (X ^ 2 - C (σ c.1)).map (algebraMap L E) =
                (X - C (algebraMap L E d * α)) * (X - C (-(algebraMap L E d * α))) := by
              rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hdc]
              have hsq' : C (algebraMap L E d * α) ^ 2 = C (algebraMap L E (d ^ 2 * c.1)) := by
                rw [← map_pow, mul_pow, hα_sq, ← map_pow, ← map_mul]
              calc X ^ 2 - C (algebraMap L E (d ^ 2 * c.1))
                  = X ^ 2 - C (algebraMap L E d * α) ^ 2 := by rw [hsq']
                _ = (X - C (algebraMap L E d * α)) * (X - C (-(algebraMap L E d * α))) := by
                    rw [map_neg]; ring
            rw [hfac]
            exact Polynomial.splits_mul _ (Polynomial.splits_X_sub_C _) (Polynomial.splits_X_sub_C _)
          exact Polynomial.splits_of_splits_of_dvd (algebraMap K E) hPK_ne hPK_splits
            (minpoly.dvd K α hPK_eval)
      intro x
      refine ⟨Algebra.IsSeparable.isIntegral K x, ?_⟩
      have hxS : x ∈ IntermediateField.adjoin K S := by
        obtain ⟨u, v, rfl⟩ := hrep x
        have hu : algebraMap L E u ∈ IntermediateField.adjoin K S :=
          IntermediateField.subset_adjoin K S (Or.inl ⟨u, rfl⟩)
        have hv : algebraMap L E v ∈ IntermediateField.adjoin K S :=
          IntermediateField.subset_adjoin K S (Or.inl ⟨v, rfl⟩)
        have hα : α ∈ IntermediateField.adjoin K S :=
          IntermediateField.subset_adjoin K S (Or.inr rfl)
        exact add_mem hu (mul_mem hv hα)
      exact IntermediateField.splits_of_mem_adjoin K E hS_splits hxS
    exact { to_isSeparable := hsepKE, to_normal := hnormKE }
