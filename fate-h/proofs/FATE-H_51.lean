import Mathlib

open IntermediateField

/-- Let $K/F$ be a simple algebraic extension. Let $K = F(\theta)$. Let $L$ be an intermediate field
of $K/F$. Show that the minimal polynomial of $\theta$ over $L$: $g(x) = x^r+\alpha_1x^{r-1} +
\cdots +\alpha_r$, satisfies that $F(\alpha_1, \dots, \alpha_r) = L$. -/
theorem adjoin_minpoly_coeffs_toSet_eq {F K : Type} [Field F] [Field K]
    [Algebra F K] {θ : K} (L : IntermediateField F K) (h : F⟮θ⟯ = ⊤) :
    IntermediateField.adjoin F (minpoly L θ).coeffs.toSet = L := by
  classical
  have hmain : ∀ L₀ : IntermediateField F K,
      L₀ = IntermediateField.lift (IntermediateField.adjoin F (minpoly L θ).coeffs.toSet) → L₀ = L := by
    intro L₀ hL₀
    have hL₀_le : L₀ ≤ L := by
      rw [hL₀]
      rintro x hx
      rcases hx with ⟨y, -, rfl⟩
      exact y.2
    by_cases hLbot : L = ⊥
    · exact le_antisymm hL₀_le (hLbot ▸ bot_le)
    have hθ_int_L : IsIntegral L θ := by
      have hnotle : ¬ L ≤ ⊥ := fun hle => hLbot (le_antisymm hle bot_le)
      obtain ⟨x, hxL, hxbot⟩ : ∃ x ∈ L, x ∉ (⊥ : IntermediateField F K) := by
        by_contra hall
        push_neg at hall
        exact hnotle hall
      have hx_adjoin : x ∈ F⟮θ⟯ := by rw [h]; trivial
      rw [IntermediateField.mem_adjoin_simple_iff] at hx_adjoin
      obtain ⟨p, q, hq_eq⟩ := hx_adjoin
      have hq_ne : Polynomial.aeval θ q ≠ 0 := by
        intro hq0
        rw [hq0, div_zero] at hq_eq
        subst hq_eq
        exact hxbot (zero_mem _)
      have hq_poly_ne : q ≠ 0 := fun hq0 => hq_ne (by rw [hq0, map_zero])
      let P : Polynomial L := p.map (algebraMap F L) - Polynomial.C ⟨x, hxL⟩ * q.map (algebraMap F L)
      have hP_ne : P ≠ 0 := by
        intro hP0
        obtain ⟨n, hn⟩ : ∃ n, q.coeff n ≠ 0 := by
          by_contra hall
          push_neg at hall
          exact hq_poly_ne (Polynomial.ext fun n => by rw [hall n, Polynomial.coeff_zero])
        have hc := congrArg (fun f : Polynomial L => (f.coeff n : K)) hP0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          Polynomial.coeff_zero] at hc
        change algebraMap F K (p.coeff n) - x * algebraMap F K (q.coeff n) = 0 at hc
        rw [sub_eq_zero] at hc
        have hx_eq : x = algebraMap F K (p.coeff n / q.coeff n) := by
          rw [map_div₀]
          have hq_K : algebraMap F K (q.coeff n) ≠ 0 :=
            (map_ne_zero (algebraMap F K)).mpr hn
          exact eq_div_of_mul_eq hq_K hc.symm
        exact hxbot (hx_eq ▸ IntermediateField.algebraMap_mem ⊥ _)
      have hP_eval : Polynomial.aeval θ P = 0 := by
        simp only [P, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap]
        change Polynomial.aeval θ p - x * Polynomial.aeval θ q = 0
        rw [hq_eq, div_mul_cancel₀ _ hq_ne, sub_self]
      exact isAlgebraic_iff_isIntegral.mp ⟨P, hP_ne, hP_eval⟩
    let g := minpoly L θ
    have hg_monic : g.Monic := minpoly.monic hθ_int_L
    have hg_coeff_mem : ∀ i, (g.coeff i : K) ∈ L₀ := fun i => by
      by_cases hi : g.coeff i = 0
      · rw [hi, ZeroMemClass.coe_zero]; exact zero_mem L₀
      · rw [hL₀, IntermediateField.mem_lift]
        exact IntermediateField.subset_adjoin F (g.coeffs : Set L)
          (Finset.mem_coe.mpr (Polynomial.mem_coeffs_iff.mpr ⟨i, Polynomial.mem_support_iff.mpr hi, rfl⟩))
    let g₀ : Polynomial L₀ := ∑ i ∈ g.support, Polynomial.monomial i ⟨(g.coeff i : K), hg_coeff_mem i⟩
    have hg₀_map : g₀.map (IntermediateField.inclusion hL₀_le) = g := by
      ext i
      simp only [g₀, Polynomial.coeff_map, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
      by_cases hi : i ∈ g.support
      · rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]
          rfl
        · intro b _ hbi
          rw [if_neg hbi]
        · intro hni
          exact absurd hi hni
      · rw [Finset.sum_eq_zero, map_zero, Polynomial.not_mem_support_iff.mp hi]
        intro b hb
        have hbi : b ≠ i := fun heq => hi (heq ▸ hb)
        rw [if_neg hbi]
    have hg₀_ne : g₀ ≠ 0 := by
      intro h0
      have h1 := hg₀_map
      rw [h0, Polynomial.map_zero] at h1
      exact hg_monic.ne_zero h1.symm
    have hg₀_deg : g₀.natDegree = g.natDegree := by
      rw [← hg₀_map]
      exact (Polynomial.natDegree_map_eq_of_injective (IntermediateField.inclusion hL₀_le).injective _).symm
    have hg₀_eval : Polynomial.aeval θ g₀ = 0 := by
      have h1 : Polynomial.aeval θ g = 0 := minpoly.aeval L θ
      rw [← hg₀_map, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
      exact h1
    have hθ_int_L₀ : IsIntegral L₀ θ :=
      isAlgebraic_iff_isIntegral.mp ⟨g₀, hg₀_ne, hg₀_eval⟩
    have hdeg_le : (minpoly L₀ θ).natDegree ≤ g.natDegree := by
      rw [← hg₀_deg]
      exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L₀ θ hg₀_eval) hg₀_ne
    have hL₀_top : L₀⟮θ⟯ = (⊤ : IntermediateField L₀ K) := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ F⟮θ⟯ := by rw [h]; trivial
      have hle : F⟮θ⟯ ≤ (L₀⟮θ⟯).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact IntermediateField.mem_adjoin_simple_self L₀ θ
      exact hle hx
    have hL_top : L⟮θ⟯ = (⊤ : IntermediateField L K) := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ F⟮θ⟯ := by rw [h]; trivial
      have hle : F⟮θ⟯ ≤ (L⟮θ⟯).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact IntermediateField.mem_adjoin_simple_self L θ
      exact hle hx
    let eL₀ : L₀⟮θ⟯ ≃ₐ[L₀] K := (IntermediateField.equivOfEq hL₀_top).trans IntermediateField.topEquiv
    let eL : L⟮θ⟯ ≃ₐ[L] K := (IntermediateField.equivOfEq hL_top).trans IntermediateField.topEquiv
    haveI : FiniteDimensional L₀ L₀⟮θ⟯ := IntermediateField.adjoin.finiteDimensional hθ_int_L₀
    haveI : FiniteDimensional L₀ K := LinearEquiv.finiteDimensional eL₀.toLinearEquiv
    have hfin_L₀ : Module.finrank L₀ K = (minpoly L₀ θ).natDegree := by
      rw [← LinearEquiv.finrank_eq eL₀.toLinearEquiv]
      exact IntermediateField.adjoin.finrank hθ_int_L₀
    have hfin_L : Module.finrank L K = g.natDegree := by
      rw [← LinearEquiv.finrank_eq eL.toLinearEquiv]
      exact IntermediateField.adjoin.finrank hθ_int_L
    exact IntermediateField.eq_of_le_of_finrank_le' hL₀_le (by rw [hfin_L₀, hfin_L]; exact hdeg_le)
  exact hmain _ rfl
