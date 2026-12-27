import Mathlib

/--Let \( R \) be a commutative ring. If all submodules of finitely generated free modules over
\( R \) are free over \( R \), then \( R \) is a PID.-/
theorem isPrincipalIdealRing_of_forall_free {R : Type} [CommRing R]
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M],
      ∀ (N : Submodule R M), Module.Free R N) :
    IsPrincipalIdealRing R := by
  classical
  refine ⟨fun S => ?_⟩
  haveI : Module.Free R S := h R S
  let B := Module.Free.chooseBasis R S
  let ι := Module.Free.ChooseBasisIndex R S
  by_cases hsub : Subsingleton R
  · refine ⟨(0 : R), ?_⟩
    apply le_antisymm
    · intro x hx
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
      exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro y hy
      simp at hy
      subst y
      exact S.zero_mem
  · haveI : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
    have hsingle : ∀ i j : ι, i = j := by
      intro i j
      by_contra hij
      have hrel : (B j : R) • B i - (B i : R) • B j = (0 : S) := by
        ext
        simp [mul_comm]
      have hb := congrArg (fun x : S => (B.repr x) i) hrel
      have hji : j ≠ i := fun h => hij h.symm
      simp [B.repr_self, hji, Finsupp.single_apply] at hb
      have hzero : B j = 0 := hb
      exact (B.ne_zero j) hzero
    by_cases hne : Nonempty ι
    · let i : ι := Classical.choice hne
      refine ⟨(B i : R), ?_⟩
      apply le_antisymm
      · have hle : Submodule.span R (Set.range (B : ι → S)) ≤
            Submodule.comap S.subtype (Submodule.span R {(B i : R)}) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨k, rfl⟩
          change (B k : R) ∈ Submodule.span R {(B i : R)}
          have hk : k = i := hsingle k i
          subst hk
          exact Submodule.subset_span (by simp)
        rw [B.span_eq] at hle
        intro x hx
        let y : S := ⟨x, hx⟩
        exact hle (show y ∈ (⊤ : Submodule R S) from trivial)
      · apply Submodule.span_le.mpr
        rintro y hy
        simp only [Set.mem_singleton_iff] at hy
        subst y
        exact (B i).property
    · refine ⟨(0 : R), ?_⟩
      apply le_antisymm
      · have hle : Submodule.span R (Set.range (B : ι → S)) ≤
            Submodule.comap S.subtype (Submodule.span R {(0 : R)}) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨k, rfl⟩
          exact False.elim (hne ⟨k⟩)
        rw [B.span_eq] at hle
        intro x hx
        let y : S := ⟨x, hx⟩
        exact hle (show y ∈ (⊤ : Submodule R S) from trivial)
      · apply Submodule.span_le.mpr
        rintro y hy
        simp only [Set.mem_singleton_iff] at hy
        subst y
        exact S.zero_mem
