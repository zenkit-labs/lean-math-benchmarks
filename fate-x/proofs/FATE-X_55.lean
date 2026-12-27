import Mathlib

/--
A module \( M \) over a ring \( R \) is \textit{stably free} if there exists a free finitely generated module \( F \) over \( R \) such that
\[
M \oplus F
\]
is a free module.
-/
def IsStablyFree (R : Type) (M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N),
    Module.Finite R N ∧ Module.Free R N ∧ Module.Free R (M × N)

/--
Prove that if $M$ is stably free and not finitely generated then $M$ is free.
-/
theorem stablyFree_iff_free_of_not_fg (R : Type) (M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (h : ¬ Module.Finite R M) : Module.Free R M ↔ IsStablyFree R M := by
  constructor
  · intro hfree
    refine ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    let e : M ≃ₗ[R] M × PUnit :=
      { toFun := fun m => (m, PUnit.unit)
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, u⟩ => by cases u; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Free.of_equiv e
  · rintro ⟨N, _, _, hfinN, hfreeN, hfreeMN⟩
    classical
    haveI : Nontrivial R := by
      rcases subsingleton_or_nontrivial R with hsub | hnt
      · exfalso
        apply h
        haveI : Subsingleton M := Module.subsingleton R M
        exact ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩
      · exact hnt
    let ι := Module.Free.ChooseBasisIndex R (M × N)
    let e : (M × N) ≃ₗ[R] (ι →₀ R) := (Module.Free.chooseBasis R (M × N)).repr
    let κ := Module.Free.ChooseBasisIndex R N
    let b : Basis κ R N := Module.Free.chooseBasis R N
    haveI hfinκ : Finite κ := by
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := N)
      let T : Finset κ := s.biUnion (fun x => (b.repr x).support)
      have hT : ∀ j : κ, j ∈ T := by
        intro j
        have hmem : b j ∈ Submodule.span R (s : Set N) := by rw [hs]; trivial
        have hsupp : ∀ y ∈ Submodule.span R (s : Set N), ∀ i ∈ (b.repr y).support, i ∈ T := by
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · intro x hx i hi
            exact Finset.mem_biUnion.mpr ⟨x, hx, hi⟩
          · intro i hi; simp at hi
          · intro x y _ _ hx hy i hi
            rw [map_add] at hi
            rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
            · exact hx i h1
            · exact hy i h2
          · intro r x _ hx i hi
            rw [map_smul] at hi
            exact hx i (Finsupp.support_smul hi)
        apply hsupp (b j) hmem j
        simp
      exact Finite.of_injective (fun j : κ => (⟨j, hT j⟩ : T)) (fun _ _ hij => congrArg Subtype.val hij)
    haveI hinfι : Infinite ι := by
      by_contra hnotinf
      rw [not_infinite_iff_finite] at hnotinf
      haveI : Finite ι := hnotinf
      haveI : Module.Finite R (ι →₀ R) := Module.Finite.of_basis (Finsupp.basisSingleOne : Basis ι R (ι →₀ R))
      haveI : Module.Finite R (M × N) := Module.Finite.equiv e.symm
      exact h (Module.Finite.of_surjective (LinearMap.fst R M N) Prod.fst_surjective)
    letI : Fintype κ := Fintype.ofFinite κ
    let S : Finset ι := Finset.univ.biUnion (fun j : κ => (e (0, b j)).support)
    let ι_equiv : ι ≃ {i // i ∈ S} ⊕ {i // i ∉ S} := (Equiv.sumCompl (· ∈ S)).symm
    let F_S := {i // i ∈ S} →₀ R
    let F_Sc := {i // i ∉ S} →₀ R
    let φ : (M × N) ≃ₗ[R] F_S × F_Sc :=
      e.trans ((Finsupp.domLCongr ι_equiv).trans (Finsupp.sumFinsuppLEquivProdFinsupp R))
    have hφ_snd : ∀ n : N, (φ (0, n)).2 = 0 := by
      intro n
      have hdecomp : n = ∑ j : κ, b.repr n j • b j := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using (b.linearCombination_repr n).symm
      have hpair : (0, n) = ∑ j : κ, b.repr n j • ((0 : M), b j) := by
        rw [hdecomp]
        exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
      rw [hpair, map_sum, Prod.snd_sum]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [map_smul, Prod.smul_snd]
      suffices h0 : (φ (0, b j)).2 = 0 by simp [h0]
      ext ⟨i, hi⟩
      change (Finsupp.sumFinsuppLEquivProdFinsupp R ((Finsupp.domLCongr ι_equiv) (e (0, b j)))).2 ⟨i, hi⟩ = 0
      rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
      change (Finsupp.domLCongr ι_equiv (e (0, b j))) (Sum.inr ⟨i, hi⟩) = 0
      rw [Finsupp.domLCongr_apply]
      change (e (0, b j)) (ι_equiv.symm (Sum.inr ⟨i, hi⟩)) = 0
      have hval : ι_equiv.symm (Sum.inr ⟨i, hi⟩) = i := rfl
      rw [hval]
      by_contra hne
      exact hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finsupp.mem_support_iff.mpr hne⟩)
    let iW : N →ₗ[R] F_S := (LinearMap.fst R F_S F_Sc).comp (φ.toLinearMap.comp (LinearMap.inr R M N))
    let rW : F_S →ₗ[R] N := (LinearMap.snd R M N).comp (φ.symm.toLinearMap.comp (LinearMap.inl R F_S F_Sc))
    let g : F_Sc →ₗ[R] N := (LinearMap.snd R M N).comp (φ.symm.toLinearMap.comp (LinearMap.inr R F_S F_Sc))
    have hrWiW : ∀ n : N, rW (iW n) = n := by
      intro n
      have hpair : (iW n, (0 : F_Sc)) = φ (0, n) := Prod.ext rfl (hφ_snd n).symm
      change (φ.symm (iW n, 0)).2 = n
      rw [hpair, φ.symm_apply_apply]
    have hφ_symm_snd : ∀ (x : F_S) (y : F_Sc), (φ.symm (x, y)).2 = rW x + g y := by
      intro x y
      have hxy : (x, y) = (x, (0 : F_Sc)) + ((0 : F_S), y) := by ext <;> simp
      conv_lhs => rw [hxy, map_add, Prod.snd_add]
      rfl
    let K := LinearMap.ker rW
    let eFS : F_S ≃ₗ[R] K × N :=
      { toFun := fun x => (⟨x - iW (rW x), by simp [K, map_sub, hrWiW]⟩, rW x)
        invFun := fun p => p.1.1 + iW p.2
        left_inv := fun x => by simp
        right_inv := fun ⟨⟨k, hk⟩, n⟩ => by
          have hk0 : rW k = 0 := hk
          ext
          · simp [map_add, hk0, hrWiW]
          · simp [map_add, hk0, hrWiW]
        map_add' := fun x y => by
          ext
          · simp [map_add]; abel
          · simp [map_add]
        map_smul' := fun r x => by
          ext
          · simp [map_smul, smul_sub]
          · simp [map_smul] }
    let eM : M ≃ₗ[R] K × F_Sc :=
      { toFun := fun m =>
          let p := φ (m, 0)
          (⟨p.1 + iW (g p.2), by
            change rW (p.1 + iW (g p.2)) = 0
            rw [map_add, hrWiW, ← hφ_symm_snd p.1 p.2]
            change (φ.symm (φ (m, 0))).2 = 0
            rw [φ.symm_apply_apply]⟩, p.2)
        invFun := fun q => (φ.symm (q.1.1 - iW (g q.2), q.2)).1
        left_inv := fun m => by
          dsimp only
          have h1 : (φ (m, 0)).1 + iW (g (φ (m, 0)).2) - iW (g (φ (m, 0)).2) = (φ (m, 0)).1 := by abel
          rw [h1]
          change (φ.symm (φ (m, 0))).1 = m
          rw [φ.symm_apply_apply]
        right_inv := fun ⟨⟨k, hk⟩, y⟩ => by
          dsimp only
          have hk0 : rW k = 0 := hk
          have hsnd : (φ.symm (k - iW (g y), y)).2 = 0 := by
            rw [hφ_symm_snd, map_sub, hk0, hrWiW, zero_sub, neg_add_cancel]
          have hpair : ((φ.symm (k - iW (g y), y)).1, (0 : N)) = φ.symm (k - iW (g y), y) :=
            Prod.ext rfl hsnd.symm
          exact Prod.ext (Subtype.ext (by simp [hpair])) (by simp [hpair])
        map_add' := fun m₁ m₂ => by
          have hadd : φ (m₁ + m₂, 0) = φ (m₁, 0) + φ (m₂, 0) := by
            rw [← map_add]; congr 1; exact Prod.ext rfl (by simp)
          exact Prod.ext
            (Subtype.ext (by dsimp only; rw [hadd]; simp [map_add]; abel))
            (by dsimp only; rw [hadd]; rfl)
        map_smul' := fun r m => by
          have hsmul : φ (r • m, 0) = r • φ (m, 0) := by
            rw [← map_smul]; congr 1; exact Prod.ext rfl (by simp)
          exact Prod.ext
            (Subtype.ext (by dsimp only; rw [hsmul]; simp [map_smul, smul_add]))
            (by dsimp only; rw [hsmul]; rfl) }
    haveI hinfSc : Infinite {i // i ∉ S} := by
      by_contra hnotinf
      rw [not_infinite_iff_finite] at hnotinf
      haveI : Finite {i // i ∉ S} := hnotinf
      haveI : Finite ({i // i ∈ S} ⊕ {i // i ∉ S}) := inferInstance
      exact hinfι.not_finite (Finite.of_equiv _ ι_equiv.symm)
    have hcard : Cardinal.mk (κ ⊕ {i // i ∉ S}) = Cardinal.mk {i // i ∉ S} := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      have hκ_lt : Cardinal.mk κ < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite κ
      have hSc_ge : Cardinal.aleph0 ≤ Cardinal.mk {i // i ∉ S} := Cardinal.aleph0_le_mk {i // i ∉ S}
      exact Cardinal.add_eq_right hSc_ge (le_of_lt (lt_of_lt_of_le hκ_lt hSc_ge))
    obtain ⟨eκT⟩ := Cardinal.eq.mp hcard
    let prodL : ∀ {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
        [Module R A] [Module R B] [Module R C] [Module R D],
        (A ≃ₗ[R] C) → (B ≃ₗ[R] D) → ((A × B) ≃ₗ[R] (C × D)) := fun e₁ e₂ =>
      { toFun := fun p => (e₁ p.1, e₂ p.2)
        invFun := fun p => (e₁.symm p.1, e₂.symm p.2)
        left_inv := fun p => Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
        right_inv := fun p => Prod.ext (e₁.apply_symm_apply p.1) (e₂.apply_symm_apply p.2)
        map_add' := fun p q => Prod.ext (map_add e₁ p.1 q.1) (map_add e₂ p.2 q.2)
        map_smul' := fun r p => Prod.ext (map_smul e₁ r p.1) (map_smul e₂ r p.2) }
    let eFSc1 : F_Sc ≃ₗ[R] (κ ⊕ {i // i ∉ S} →₀ R) := Finsupp.domLCongr eκT.symm
    let eFSc2 : (κ ⊕ {i // i ∉ S} →₀ R) ≃ₗ[R] ((κ →₀ R) × F_Sc) := Finsupp.sumFinsuppLEquivProdFinsupp R
    let eFSc3 : ((κ →₀ R) × F_Sc) ≃ₗ[R] (N × F_Sc) := prodL b.repr.symm (LinearEquiv.refl R F_Sc)
    let eFSc : F_Sc ≃ₗ[R] (N × F_Sc) := eFSc1.trans (eFSc2.trans eFSc3)
    let eAssoc : (K × (N × F_Sc)) ≃ₗ[R] ((K × N) × F_Sc) :=
      { toFun := fun p => ((p.1, p.2.1), p.2.2)
        invFun := fun p => (p.1.1, (p.1.2, p.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eFinal : M ≃ₗ[R] (M × N) :=
      eM.trans
        ((prodL (LinearEquiv.refl R K) eFSc).trans
          (eAssoc.trans
            ((prodL eFS.symm (LinearEquiv.refl R F_Sc)).trans φ.symm)))
    exact Module.Free.of_equiv eFinal.symm
