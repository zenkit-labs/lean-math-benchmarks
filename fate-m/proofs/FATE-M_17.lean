import Mathlib

/--
Suppose that $R$ is a commutative ring with identity. For a subset $S$ of $R$,
let $\operatorname{Span}(S)$ be the minimal ideal containing elements in $S$. Prove that
$\operatorname{Span}(S)=\left\{\sum_{s\in S'}r_ss|S'\text{ is a finite subset of }S,r_s\in R\ \forall s\in S'\right\}.$
In other words, prove that the latter one is an ideal and any ideal containing $S$
also contains the right-hand-side.
-/
theorem ideal_span_eq_diagonal_map_sum {R : Type*} [CommRing R] (S : Set R) :
    (Ideal.span S) = {x : R | ∃ T : Multiset (R × S),
      x = Multiset.sum (Multiset.map (fun (x : R × S) ↦ (x.1 : R) * (x.2 : R)) T)} := by
  let A : Ideal R :=
    { carrier := {x : R | ∃ T : Multiset (R × S),
        x = Multiset.sum (Multiset.map (fun (x : R × S) ↦ (x.1 : R) * (x.2 : R)) T)}
      zero_mem' := by
        refine ⟨0, ?_⟩
        simp
      add_mem' := by
        rintro x y ⟨T, hT⟩ ⟨U, hU⟩
        refine ⟨T + U, ?_⟩
        rw [hT, hU, Multiset.map_add, Multiset.sum_add]
      smul_mem' := by
        intro c x ⟨T, hT⟩
        refine ⟨T.map (fun p : R × S => (c * p.1, p.2)), ?_⟩
        rw [smul_eq_mul, hT]
        simpa [Multiset.map_map, Function.comp_def, mul_assoc] using
          (Multiset.sum_map_mul_left (s := T) (a := c)
            (f := fun p : R × S => p.1 * (p.2 : R))).symm }
  change (Ideal.span S : Set R) = (A : Set R)
  apply Set.Subset.antisymm
  · have hle : Ideal.span S ≤ A := by
      apply Ideal.span_le.mpr
      intro s hs
      refine ⟨{(1, ⟨s, hs⟩)}, ?_⟩
      simp
    intro x hx
    exact hle hx
  · intro x hx
    change x ∈ A at hx
    rcases hx with ⟨T, rfl⟩
    induction T using Multiset.induction_on with
    | empty =>
        simpa using (Ideal.span S).zero_mem
    | cons p T ih =>
        rw [Multiset.map_cons, Multiset.sum_cons]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ p.1 (Ideal.subset_span p.2.property)) ih
