import Mathlib

open Polynomial IntermediateField in
private lemma primitive_element_inf_aux_right_sep (F : Type*) [Field F] [Infinite F]
    {E : Type*} [Field E] [Algebra F E] (α β : E)
    (hα : IsIntegral F α) (hβ : IsIntegral F β) (hβ_sep : IsSeparable F β) :
    ∃ γ : E, F⟮α, β⟯ = F⟮γ⟯ := by
  classical
  let f := minpoly F α
  let g := minpoly F β
  let ιFE := algebraMap F E
  let ιEE' := algebraMap E (SplittingField (g.map ιFE))
  obtain ⟨c, hc⟩ := Field.primitive_element_inf_aux_exists_c (ιEE'.comp ιFE) (ιEE' α) (ιEE' β) f g
  let γ := α + c • β
  suffices β_in_Fγ : β ∈ F⟮γ⟯ by
    use γ
    apply le_antisymm
    · rw [adjoin_le_iff]
      have α_in_Fγ : α ∈ F⟮γ⟯ := by
        rw [← add_sub_cancel_right α (c • β)]
        exact F⟮γ⟯.sub_mem (mem_adjoin_simple_self F γ) (F⟮γ⟯.toSubalgebra.smul_mem β_in_Fγ c)
      rintro x (rfl | rfl) <;> assumption
    · rw [adjoin_simple_le_iff]
      have α_in_Fαβ : α ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert α {β})
      have β_in_Fαβ : β ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)
      exact F⟮α, β⟯.add_mem α_in_Fαβ (F⟮α, β⟯.smul_mem β_in_Fαβ)
  let p := EuclideanDomain.gcd ((f.map (algebraMap F F⟮γ⟯)).comp
    (C (AdjoinSimple.gen F γ) - (C ↑c : F⟮γ⟯[X]) * X)) (g.map (algebraMap F F⟮γ⟯))
  let h := EuclideanDomain.gcd ((f.map ιFE).comp (C γ - C (ιFE c) * X)) (g.map ιFE)
  have map_g_ne_zero : g.map ιFE ≠ 0 := map_ne_zero (minpoly.ne_zero hβ)
  have h_ne_zero : h ≠ 0 :=
    mt EuclideanDomain.gcd_eq_zero_iff.mp (not_and.mpr fun _ => map_g_ne_zero)
  suffices p_linear : p.map (algebraMap F⟮γ⟯ E) = C h.leadingCoeff * (X - C β) by
    have finale : β = algebraMap F⟮γ⟯ E (-p.coeff 0 / p.coeff 1) := by
      rw [map_div₀, RingHom.map_neg, ← coeff_map, ← coeff_map, p_linear]
      simp [mul_sub, coeff_C, mul_div_cancel_left₀ β (mt leadingCoeff_eq_zero.mp h_ne_zero),
        -map_add]
    rw [finale]
    exact Subtype.mem (-p.coeff 0 / p.coeff 1)
  have h_sep : h.Separable := separable_gcd_right _ hβ_sep.map
  have h_root : h.eval β = 0 := by
    apply eval_gcd_eq_zero
    · rw [eval_comp, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_map, ← aeval_def, ←
        Algebra.smul_def, add_sub_cancel_right, minpoly.aeval]
    · rw [eval_map, ← aeval_def, minpoly.aeval]
  have h_splits : Splits ιEE' h :=
    splits_of_splits_gcd_right ιEE' map_g_ne_zero (SplittingField.splits _)
  have h_roots : ∀ x ∈ (h.map ιEE').roots, x = ιEE' β := by
    intro x hx
    rw [mem_roots_map h_ne_zero] at hx
    specialize hc (ιEE' γ - ιEE' (ιFE c) * x) (by
      have f_root := root_left_of_root_gcd hx
      rw [eval₂_comp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_map] at f_root
      exact (mem_roots_map (minpoly.ne_zero hα)).mpr f_root)
    specialize hc x (by
      rw [mem_roots_map (minpoly.ne_zero hβ), ← eval₂_map]
      exact root_right_of_root_gcd hx)
    by_contra a
    apply hc
    apply (div_eq_iff (sub_ne_zero.mpr a)).mpr
    simp only [γ, Algebra.smul_def, RingHom.map_add, RingHom.map_mul, RingHom.comp_apply]
    ring
  rw [← eq_X_sub_C_of_separable_of_root_eq h_sep h_root h_splits h_roots]
  trans EuclideanDomain.gcd (?_ : E[X]) (?_ : E[X])
  · dsimp only [γ]
    convert (gcd_map (algebraMap F⟮γ⟯ E)).symm
  · simp only [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub,
      map_C, AdjoinSimple.algebraMap_gen, map_add, Polynomial.map_mul, map_X]
    congr

private lemma eq_top_of_adjoin_frobenius_eq_top (p : ℕ) [Fact (Nat.Prime p)]
    {K L : Type} [Field K] [Field L] [CharP L p] [Algebra K L] [FiniteDimensional K L]
    (E : IntermediateField K L)
    (hpi : ∀ x : L, ∃ n : ℕ, x ^ p ^ n ∈ E)
    (h1 : IntermediateField.adjoin K ((E : Set L) ∪ ((frobenius L p).range : Set L)) = ⊤) :
    E = ⊤ := by
  let S : ℕ → IntermediateField K L := fun n =>
    IntermediateField.adjoin K ((E : Set L) ∪ ((iterateFrobenius L p n).range : Set L))
  have hS1 : S 1 = ⊤ := by
    simpa [S, iterateFrobenius_one] using h1
  have hSn : ∀ n : ℕ, S n = ⊤ := by
    intro n
    induction n with
    | zero =>
      rw [eq_top_iff]
      intro x _
      apply IntermediateField.subset_adjoin
      exact Or.inr ⟨x, by simp [iterateFrobenius_zero_apply]⟩
    | succ n ih =>
      let T : IntermediateField K L :=
        { (S (n + 1)).toSubfield.comap (frobenius L p) with
          algebraMap_mem' := fun c => by
            change frobenius L p (algebraMap K L c) ∈ S (n + 1)
            rw [frobenius_def, ← map_pow]
            exact (S (n + 1)).algebraMap_mem _ }
      have hle : S n ≤ T := by
        rw [IntermediateField.adjoin_le_iff]
        rintro x (hx | ⟨y, rfl⟩)
        · change frobenius L p x ∈ S (n + 1)
          rw [frobenius_def]
          exact IntermediateField.subset_adjoin K _ (Or.inl (pow_mem hx p))
        · change frobenius L p (iterateFrobenius L p n y) ∈ S (n + 1)
          have hpow : frobenius L p (iterateFrobenius L p n y) = iterateFrobenius L p (n + 1) y := by
            simp only [frobenius_def, iterateFrobenius_def, ← pow_mul, pow_succ]
          rw [hpow]
          exact IntermediateField.subset_adjoin K _ (Or.inr ⟨y, rfl⟩)
      have hT : T = ⊤ := top_unique (ih ▸ hle)
      have h1_le : S 1 ≤ S (n + 1) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro x (hx | ⟨y, rfl⟩)
        · exact IntermediateField.subset_adjoin K _ (Or.inl hx)
        · have hy : y ∈ T := by rw [hT]; trivial
          simpa [T, iterateFrobenius_one] using hy
      exact top_unique (hS1 ▸ h1_le)
  let b := Module.finBasis K L
  choose n hn using fun i => hpi (b i)
  let N := Finset.univ.sup n
  have hbN : ∀ i, (b i) ^ p ^ N ∈ E := by
    intro i
    have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have hpow : p ^ N = p ^ (n i) * p ^ (N - n i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow, pow_mul]
    exact pow_mem (hn i) _
  have hSN_le : S N ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨y, rfl⟩)
    · exact hx
    · rw [← b.sum_repr y, map_sum]
      apply E.sum_mem
      intro i _
      rw [Algebra.smul_def, map_mul, iterateFrobenius_def, iterateFrobenius_def, ← map_pow]
      exact E.mul_mem (E.algebraMap_mem _) (hbN i)
  exact top_unique (hSn N ▸ hSN_le)

/--
Let $p$ be a prime number. Let $L/K$ be a finite extension of fields of characteristic $p$,
and let $\sigma:x\mapsto x^p$ denote the $p$-Frobenius endomorphism on $L$, which of course stabilizes $K$.
Prove that if $[L:K\sigma(L)] \leq p$, then $L/K$ can be generated by one element.
-/
theorem generated_single_elem_of_degree_le_p (p : ℕ) [Fact (Nat.Prime p)]
    (K L : Type) [Field K] [Field L] [CharP L p] [Algebra K L] [FiniteDimensional K L]
    (h : Module.rank (IntermediateField.adjoin K ((frobenius L p).range : Set L)) L ≤ p) :
    ∃ (x : L), IntermediateField.adjoin K {x} = ⊤ := by
  classical
  let F : IntermediateField K L := IntermediateField.adjoin K ((frobenius L p).range : Set L)
  haveI : ExpChar L p := ExpChar.prime Fact.out
  haveI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  haveI : ExpChar F p := ExpChar.prime Fact.out
  haveI : IsPurelyInseparable F L := (isPurelyInseparable_iff_pow_mem F p).mpr fun x =>
    ⟨1, ⟨x ^ p, IntermediateField.subset_adjoin K _ ⟨x, rfl⟩⟩, by simp⟩
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let Ks : IntermediateField K L := separableClosure K L
  haveI : IsPurelyInseparable Ks L := separableClosure.isPurelyInseparable K L
  haveI : CharP Ks p := (algebraMap Ks L).charP (algebraMap Ks L).injective p
  haveI : ExpChar Ks p := ExpChar.prime Fact.out
  have hpi_Ks : ∀ x : L, ∃ n : ℕ, x ^ p ^ n ∈ Ks := fun x => by
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem Ks p x
    exact ⟨n, hy ▸ y.2⟩
  by_cases hF : F = ⊤
  · have hKs_top : Ks = ⊤ := by
      apply eq_top_of_adjoin_frobenius_eq_top p Ks hpi_Ks
      apply top_unique
      rw [← hF, IntermediateField.adjoin_le_iff]
      intro x hx
      exact IntermediateField.subset_adjoin K _ (Or.inr hx)
    haveI : Algebra.IsSeparable K L := ⟨fun x => by
      have hx : x ∈ separableClosure K L := by
        show x ∈ Ks
        rw [hKs_top]
        trivial
      exact mem_separableClosure_iff.mp hx⟩
    exact Field.exists_primitive_element K L
  · have hnot : ∃ β : L, β ∉ F := by
      by_contra hall
      push_neg at hall
      exact hF (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨β, hβ⟩ := hnot
    obtain ⟨n, y, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C F p β
    have hn : n ≠ 0 := by
      intro h0
      rw [h0, pow_zero, pow_one] at hmin
      have hev := minpoly.aeval F β
      rw [hmin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hev
      exact hβ (hev ▸ y.2)
    have hdeg_ge : p ≤ (minpoly F β).natDegree := by
      rw [hmin, Polynomial.natDegree_X_pow_sub_C]
      exact Nat.le_self_pow hn p
    have hfin_ge : p ≤ Module.finrank F (IntermediateField.adjoin F ({β} : Set L)) := by
      rw [IntermediateField.adjoin.finrank (IsPurelyInseparable.isIntegral' F β)]
      exact hdeg_ge
    haveI : FiniteDimensional F L := FiniteDimensional.right K F L
    have hfin_le : Module.finrank F L ≤ p := by
      rw [← Module.finrank_eq_rank F L] at h
      exact_mod_cast h
    have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F ({β} : Set L)) L
    have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
    have hfin_pos : 0 < Module.finrank (IntermediateField.adjoin F ({β} : Set L)) L :=
      Module.finrank_pos
    have hfin_eq : Module.finrank F (IntermediateField.adjoin F ({β} : Set L)) =
        Module.finrank F L := by
      nlinarith
    have hFβ_top : IntermediateField.adjoin F ({β} : Set L) = ⊤ := by
      have hsub : (IntermediateField.adjoin F ({β} : Set L)).toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq hfin_eq
      rw [eq_top_iff]
      intro x _
      have : x ∈ (IntermediateField.adjoin F ({β} : Set L)).toSubmodule := by
        rw [hsub]; trivial
      exact this
    let E : IntermediateField K L := IntermediateField.adjoin K ((Ks : Set L) ∪ {β})
    have hE_top : E = ⊤ := by
      apply eq_top_of_adjoin_frobenius_eq_top p E
      · intro x
        obtain ⟨k, hk⟩ := hpi_Ks x
        exact ⟨k, IntermediateField.subset_adjoin K _ (Or.inl hk)⟩
      · set S1 := IntermediateField.adjoin K ((E : Set L) ∪ ((frobenius L p).range : Set L))
        have hF_le_S1 : F ≤ S1 := by
          rw [IntermediateField.adjoin_le_iff]
          intro x hx
          exact IntermediateField.subset_adjoin K _ (Or.inr hx)
        let S1F : IntermediateField F L :=
          { S1.toSubfield with
            algebraMap_mem' := fun x => hF_le_S1 x.2 }
        have hβ_mem : β ∈ S1F :=
          IntermediateField.subset_adjoin K _ (Or.inl (IntermediateField.subset_adjoin K _ (Or.inr rfl)))
        have hle : IntermediateField.adjoin F ({β} : Set L) ≤ S1F := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x rfl
          exact hβ_mem
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ IntermediateField.adjoin F ({β} : Set L) := by
          rw [hFβ_top]; trivial
        exact hle hx
    rcases isEmpty_or_nonempty (Fintype K) with hK_inf | ⟨⟨hK_fin⟩⟩
    · haveI : Infinite K := isEmpty_fintype.mp hK_inf
      haveI : Algebra.IsSeparable K Ks := separableClosure.isSeparable K L
      obtain ⟨α', hα'⟩ := Field.exists_primitive_element K Ks
      let α : L := α'.1
      have hα_sep : IsSeparable K α := mem_separableClosure_iff.mp α'.2
      have hpair_top : IntermediateField.adjoin K ({β, α} : Set L) = ⊤ := by
        rw [← hE_top]
        apply le_antisymm (le_top.trans_eq hE_top.symm)
        rw [IntermediateField.adjoin_le_iff]
        rintro x (hx | rfl)
        · let M : IntermediateField K Ks :=
            { ((IntermediateField.adjoin K ({β, α} : Set L)).toSubfield.comap Ks.val.toRingHom) with
              algebraMap_mem' := fun c => by
                change (algebraMap K Ks c : L) ∈ IntermediateField.adjoin K ({β, α} : Set L)
                exact (IntermediateField.adjoin K ({β, α} : Set L)).algebraMap_mem c }
          have hα'_le : IntermediateField.adjoin K ({α'} : Set Ks) ≤ M := by
            rw [IntermediateField.adjoin_le_iff]
            rintro z rfl
            exact IntermediateField.subset_adjoin K _ (by simp [α])
          have hM_top : M = ⊤ := top_unique (hα' ▸ hα'_le)
          have hmem : (⟨x, hx⟩ : Ks) ∈ M := by rw [hM_top]; trivial
          exact hmem
        · exact IntermediateField.subset_adjoin K _ (by simp)
      obtain ⟨γ, hγ⟩ := primitive_element_inf_aux_right_sep K β α
        (Algebra.IsIntegral.isIntegral β) (Algebra.IsIntegral.isIntegral α) hα_sep
      exact ⟨γ, hγ.symm.trans hpair_top⟩
    · exact Field.exists_primitive_element_of_finite_bot K L
