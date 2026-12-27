import Mathlib

/-- Let $M$ be an $R$-module. The following are equivalent:

\begin{enumerate}
    \item $M$ is finitely generated.
    \item For every family $(Q_{\alpha})_{\alpha \in A}$ of $R$-modules, the canonical map
    $M \otimes_{R} \left( \prod_{\alpha} Q_{\alpha} \right) \to \prod_{\alpha} (M \otimes_{R}
    Q_{\alpha})$ is surjective.
\end{enumerate} -/
theorem finite_iff_surjective_linearMap {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    Module.Finite R M ↔ ∀ {α : Type} (Q : α → Type),
    ∀ [(a : α) → AddCommGroup (Q a)] [(a : α) → Module R (Q a)],
        Function.Surjective (LinearMap.pi (
            fun i => LinearMap.lTensor M (
                LinearMap.proj i (φ := Q) (R := R)))) := by
  classical
  constructor
  · intro hM α Q _ _ y
    obtain ⟨s, hs⟩ := hM.fg_top
    have hrep : ∀ (i : α), ∃ q : M → Q i, y i = ∑ m ∈ s, TensorProduct.tmul R m (q m) := by
      intro i
      refine TensorProduct.induction_on (y i) ?_ ?_ ?_
      · exact ⟨fun _ => 0, by simp⟩
      · intro m q0
        have hm : m ∈ Submodule.span R (s : Set M) := hs.symm ▸ Submodule.mem_top
        revert hm
        refine Submodule.span_induction ?_ ?_ ?_ ?_
        · intro x hx
          refine ⟨fun y => if y = x then q0 else 0, ?_⟩
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy
            simp [hy]
          · intro hx'
            exact absurd hx hx'
        · exact ⟨fun _ => 0, by simp⟩
        · intro x y _ _ ⟨q1, hq1⟩ ⟨q2, hq2⟩
          refine ⟨fun z => q1 z + q2 z, ?_⟩
          rw [TensorProduct.add_tmul, hq1, hq2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [TensorProduct.tmul_add]
        · intro r x _ ⟨q1, hq1⟩
          refine ⟨fun z => r • q1 z, ?_⟩
          rw [← TensorProduct.smul_tmul', hq1, Finset.smul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [TensorProduct.tmul_smul]
      · intro x1 x2 ⟨q1, hq1⟩ ⟨q2, hq2⟩
        refine ⟨fun x => q1 x + q2 x, ?_⟩
        rw [hq1, hq2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [TensorProduct.tmul_add]
    choose q hq using hrep
    refine ⟨∑ m ∈ s, TensorProduct.tmul R m (fun i => q i m), funext fun i => ?_⟩
    simp only [LinearMap.pi_apply, map_sum, LinearMap.lTensor_tmul, LinearMap.proj_apply]
    exact (hq i).symm
  · intro hsurj
    obtain ⟨t, ht⟩ := hsurj (fun _ : M => R) (fun m => TensorProduct.tmul R m (1 : R))
    have hspan : ∃ s : Finset M, ∀ m : M,
        TensorProduct.rid R M (LinearMap.lTensor M (LinearMap.proj m (φ := fun _ : M => R) (R := R)) t)
          ∈ Submodule.span R (s : Set M) := by
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · exact ⟨∅, fun _ => by simp⟩
      · intro a f
        refine ⟨{a}, fun m => ?_⟩
        simp only [LinearMap.lTensor_tmul, LinearMap.proj_apply, TensorProduct.rid_tmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · intro t1 t2 ⟨s1, hs1⟩ ⟨s2, hs2⟩
        refine ⟨s1 ∪ s2, fun m => ?_⟩
        rw [map_add, map_add]
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.span_mono (by simp) (hs1 m)
        · exact Submodule.span_mono (by simp) (hs2 m)
    rcases hspan with ⟨s, hs⟩
    refine ⟨⟨s, eq_top_iff.mpr fun m _ => ?_⟩⟩
    have hm := hs m
    have htm : LinearMap.lTensor M (LinearMap.proj m (φ := fun _ : M => R) (R := R)) t =
        TensorProduct.tmul R m (1 : R) := congr_fun ht m
    rw [htm, TensorProduct.rid_tmul, one_smul] at hm
    exact hm
