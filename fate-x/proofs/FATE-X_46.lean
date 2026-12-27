import Mathlib

/--
Let \(M\) be an \(R\)-module. Then \(M\) is flat if and only if the following condition holds:
if \(P\) is a finitely presented \(R\)-module and \(f: P \to M\) a \(R\)-linear map,
then there is a free finite \(R\)-module \(F\) and module maps \(h: P \to F\) and \(g: F \to M\) such that \(f = g \circ h\).
-/
theorem module_flat_iff (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
    ∀ P : Type, ∀ (_ : AddCommGroup P), ∀ (_ : Module R P), ∀ f : P →ₗ[R] M, Module.FinitePresentation R P →
      ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F), Module.Finite R F ∧ Module.Free R F ∧
      ∃ h : P →ₗ[R] F, ∃ g : F →ₗ[R] M, f = g.comp h := by
  constructor
  · intro hflat P _ _ f hfp
    obtain ⟨k, h, g, hfg⟩ := Module.Flat.exists_factorization_of_isFinitelyPresented f
    exact ⟨Fin k →₀ R, inferInstance, inferInstance, inferInstance, inferInstance, h, g, hfg⟩
  · intro H
    refine Module.Flat.of_forall_exists_factorization ?_
    intro l f x hxf
    let K : Submodule R (Fin l →₀ R) := Submodule.span R {f}
    let P := (Fin l →₀ R) ⧸ K
    have hKfg : (LinearMap.ker K.mkQ).FG := by
      rw [Submodule.ker_mkQ]
      exact Submodule.fg_span_singleton f
    have hfp : Module.FinitePresentation R P :=
      Module.finitePresentation_of_free_of_surjective K.mkQ K.mkQ_surjective hKfg
    have hKle : K ≤ LinearMap.ker x := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hxf
    let x' : P →ₗ[R] M := K.liftQ x hKle
    obtain ⟨F, _, _, hfin, hfree, h, g, hxg⟩ := H P inferInstance inferInstance x' hfp
    let b := Module.Free.chooseBasis R F
    haveI : Fintype (Module.Free.ChooseBasisIndex R F) := Module.Free.ChooseBasisIndex.fintype R F
    let e : F ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R F)) →₀ R) :=
      (b.reindex (Fintype.equivFin _)).repr
    refine ⟨Fintype.card (Module.Free.ChooseBasisIndex R F),
      e.toLinearMap.comp (h.comp K.mkQ), g.comp e.symm.toLinearMap, ?_, ?_⟩
    · apply LinearMap.ext
      intro v
      have h1 : x v = x' (K.mkQ v) := rfl
      rw [h1, hxg]
      simp
      rfl
    · have hfK : f ∈ K := Submodule.subset_span (Set.mem_singleton f)
      have hmk : K.mkQ f = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hfK
      change e (h (K.mkQ f)) = 0
      rw [hmk, map_zero, map_zero]
