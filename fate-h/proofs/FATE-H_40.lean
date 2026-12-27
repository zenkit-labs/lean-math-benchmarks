import Mathlib

open Polynomial

/- Let $K$ be the splitting field of a irreducible quintic polynomial $f(x) \in \mathbb{Q} [x]$
and let $\{\alpha_1, \dots, \alpha_5\}$ be zeros of $f(x)$ in $K$. Show that if $\mathbb{Q}
(\alpha_1, \alpha_2, \alpha_3) \neq K$, then $\\mathrm{Gal}(K/\mathbb{Q}) \cong S_5$.-/
theorem nonempty_gal_mulEquiv_perm_fin_five {f : ℚ[X]} {K : Type} [Field K] [Algebra ℚ K]
    [IsSplittingField ℚ K f] (hf1 : Irreducible f) (hf2 : f.natDegree = 5) (a₁ a₂ a₃ : K)
    (ha1 : a₁ ∈ rootSet f K ∧ a₂ ∈ rootSet f K ∧ a₃ ∈ rootSet f K)
    (ha2 : a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₃ ≠ a₁)
    (h : IntermediateField.adjoin ℚ {a₁, a₂, a₃} ≠ ⊤) :
    Nonempty (f.Gal ≃* (Equiv.Perm <| Fin 5)) := by
  classical
  haveI hsplits : Fact (f.Splits (algebraMap ℚ K)) := ⟨IsSplittingField.splits K f⟩
  haveI : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K f
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hf1.separable
  have hcard : Fintype.card (f.rootSet K) = 5 := by
    rw [Polynomial.card_rootSet_eq_natDegree hf1.separable (IsSplittingField.splits K f), hf2]
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom f K) := by
    refine ⟨Polynomial.Gal.galActionHom_injective f K, fun x =>
      (congr_arg (x ∈ ·) (show (Polynomial.Gal.galActionHom f K).range = ⊤ from ?_)).mpr
        (Subgroup.mem_top x)⟩
    set E := IntermediateField.adjoin ℚ ({a₁, a₂, a₃} : Set K)
    have hfix_ne : E.fixingSubgroup ≠ ⊥ := by
      intro hbot
      apply h
      rw [← IsGalois.fixedField_fixingSubgroup E, hbot]
      ext x
      simp [IntermediateField.mem_fixedField_iff]
    obtain ⟨ϕ, hϕ_mem, hϕ_ne⟩ : ∃ ϕ ∈ E.fixingSubgroup, ϕ ≠ 1 := by
      by_contra! hall
      apply hfix_ne
      ext ϕ
      simp only [Subgroup.mem_bot]
      exact ⟨hall ϕ, fun h1 => h1 ▸ Subgroup.one_mem _⟩
    let τ := Polynomial.Gal.galActionHom f K (Polynomial.Gal.restrict f K ϕ)
    have hτ_ne : τ ≠ 1 := by
      intro hτ1
      apply hϕ_ne
      refine AlgEquiv.ext fun x =>
        (AlgHom.mem_equalizer ϕ.toAlgHom (AlgEquiv.refl.toAlgHom) x).mp
          ((SetLike.ext_iff.mp ?_ x).mpr Algebra.mem_top)
      rw [eq_top_iff, ← IsSplittingField.adjoin_rootSet K f, Algebra.adjoin_le_iff]
      intro r hr
      have := Equiv.Perm.ext_iff.mp hτ1 ⟨r, hr⟩
      have hval := congrArg Subtype.val this
      simpa [τ, Polynomial.Gal.galActionHom_restrict] using hval
    have hτ_fix : ∀ r : f.rootSet K, r.1 ∈ ({a₁, a₂, a₃} : Set K) → τ r = r := by
      intro r hr
      apply Subtype.ext
      rw [Polynomial.Gal.galActionHom_restrict]
      have hrE : r.1 ∈ E := IntermediateField.subset_adjoin ℚ _ hr
      exact (mem_fixingSubgroup_iff (K ≃ₐ[ℚ] K)).mp hϕ_mem r.1 hrE
    let r₁ : f.rootSet K := ⟨a₁, ha1.1⟩
    let r₂ : f.rootSet K := ⟨a₂, ha1.2.1⟩
    let r₃ : f.rootSet K := ⟨a₃, ha1.2.2⟩
    have hr_ne : r₁ ≠ r₂ ∧ r₂ ≠ r₃ ∧ r₃ ≠ r₁ := by
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
        have := congrArg Subtype.val heq <;> tauto
    have hsub : τ.support ⊆ Finset.univ \ {r₁, r₂, r₃} := by
      intro r hr
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ r, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [Equiv.Perm.mem_support] at hr
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hr (hτ_fix _ (by simp [r₁, r₂, r₃]))
    have hcard_le : τ.support.card ≤ 2 := by
      have h3 : ({r₁, r₂, r₃} : Finset (f.rootSet K)).card = 3 := by
        rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_singleton]
        · simp [hr_ne.2.1]
        · simp [hr_ne.1, hr_ne.2.2.symm]
      have hsdiff : (Finset.univ \ ({r₁, r₂, r₃} : Finset (f.rootSet K))).card = 2 := by
        rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, hcard, h3]
      exact (Finset.card_le_card hsub).trans_eq hsdiff
    have hcard_ge : 2 ≤ τ.support.card := by
      have hne : τ.support.Nonempty := by
        rwa [Finset.nonempty_iff_ne_empty, ne_eq, Equiv.Perm.support_eq_empty_iff]
      obtain ⟨x, hx⟩ := hne
      have htx : τ x ≠ x := Equiv.Perm.mem_support.mp hx
      have htx_mem : τ x ∈ τ.support := by
        rw [Equiv.Perm.mem_support]
        intro heq
        exact htx (τ.injective heq)
      have hpair : ({x, τ x} : Finset (f.rootSet K)) ⊆ τ.support := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hpair_card : ({x, τ x} : Finset (f.rootSet K)).card = 2 := by
        rw [Finset.card_insert_of_not_mem (by simp [htx.symm]), Finset.card_singleton]
      exact hpair_card ▸ Finset.card_le_card hpair
    have hswap : τ.IsSwap := Equiv.Perm.card_support_eq_two.mp (le_antisymm hcard_le hcard_ge)
    apply Equiv.Perm.subgroup_eq_top_of_swap_mem (τ := τ)
    · rw [hcard]; norm_num
    · rw [hcard]
      have hdeg5 : f.natDegree.Prime := by rw [hf2]; norm_num
      have hdvd := Polynomial.Gal.prime_degree_dvd_card hf1 hdeg5
      rw [hf2] at hdvd
      simpa only [Fintype.card_eq_nat_card,
        Nat.card_congr (MonoidHom.ofInjective (Polynomial.Gal.galActionHom_injective f K)).toEquiv.symm]
        using hdvd
    · exact ⟨Polynomial.Gal.restrict f K ϕ, rfl⟩
    · exact hswap
  let e1 : f.Gal ≃* Equiv.Perm (f.rootSet K) :=
    MulEquiv.ofBijective (Polynomial.Gal.galActionHom f K) hbij
  let e2 : f.rootSet K ≃ Fin 5 := Fintype.equivFinOfCardEq hcard
  let e3 : Equiv.Perm (f.rootSet K) ≃* Equiv.Perm (Fin 5) :=
    { toEquiv := Equiv.permCongr e2
      map_mul' := fun σ ρ => by
        ext i
        simp [Equiv.permCongr_apply] }
  exact ⟨e1.trans e3⟩
