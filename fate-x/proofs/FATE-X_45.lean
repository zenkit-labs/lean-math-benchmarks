import Mathlib

/--
A linear map `f` between graded modules is a graded homomorphism if it respects the
grading structure.
-/
def IsGradedHom {R M N ι : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (𝓜 : ι → Submodule R M) (𝒩 : ι → Submodule R N)
    (f : M →ₗ[R] N) : Prop := ∀ (i : ι) (x : 𝓜 i), f x ∈ 𝒩 i

/--
Let $k$ be a field and $A = k[x_1, \dots, x_r]$ the polynomial ring in $r$ variables. Let $M$ be a graded module over $A$, and let
\[
0 \to K \to L_{r-1} \to \cdots \to L_0 \to M \to 0
\]
be an exact sequence of graded homomorphisms of graded modules, such that $L_0, \dots, L_{r-1}$ are free. Then $K$ is free. {Gradings of modules are by $\mathbb{Z}_{\geq 0}$.}
-/
theorem free_of_free_resolution {k : Type} [Field k] {r : ℕ}
    (C : ChainComplex (ModuleCat.{0} (MvPolynomial (Fin r) k)) ℕ)
    (hC : ∀ (n : ℕ), n > (r + 1) → CategoryTheory.Limits.IsZero (C.X n))
    (𝓜 : ∀ (n : ℕ), (ℕ → Submodule (MvPolynomial (Fin r) k) (C.X n)))
    [hM : ∀ (n : ℕ), DirectSum.Decomposition (𝓜 n)]
    [hM' : ∀ (n : ℕ), SetLike.GradedSMul (MvPolynomial.homogeneousSubmodule (Fin r) k) (𝓜 n)]
    (h_exact : C.Acyclic)
    (h_gr : ∀ (i j : ℕ), IsGradedHom (𝓜 i) (𝓜 j) (C.d i j).hom)
    (h_free : ∀ (n : ℕ), 1 ≤ n ∧ n ≤ r → Module.Free (MvPolynomial (Fin r) k) (C.X n)) :
    Module.Free (MvPolynomial (Fin r) k) (C.X (r + 1)) := by
  by_cases hr : r = 0
  · subst hr
    let e : MvPolynomial (Fin 0) k ≃+* k := MvPolynomial.isEmptyRingEquiv k (Fin 0)
    letI : Module k (C.X 1) := Module.compHom (C.X 1) e.symm.toRingHom
    let bk := Module.Free.chooseBasis k (C.X 1)
    let reprA : C.X 1 ≃ₗ[MvPolynomial (Fin 0) k]
        (Module.Free.ChooseBasisIndex k (C.X 1) →₀ MvPolynomial (Fin 0) k) :=
      { toFun := fun v => (bk.repr v).mapRange e.symm (map_zero e.symm)
        invFun := fun f => bk.repr.symm (f.mapRange e (map_zero e))
        left_inv := fun v => by
          dsimp
          have hmap : ((bk.repr v).mapRange e.symm (map_zero e.symm)).mapRange e (map_zero e) =
              bk.repr v := by
            ext i
            simp
          rw [hmap, LinearEquiv.symm_apply_apply]
        right_inv := fun f => by
          ext i
          simp
        map_add' := fun u v => by
          ext i
          simp
        map_smul' := fun a v => by
          ext i
          have hsmul : a • v = e a • v := by
            change a • v = (e.symm (e a)) • v
            simp
          rw [hsmul]
          simp }
    exact Module.Free.of_basis ⟨reprA⟩
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    let i0 : Fin r := ⟨0, hr_pos⟩
    let x0 : MvPolynomial (Fin r) k := MvPolynomial.X i0
    have hx0_hom : x0 ∈ MvPolynomial.homogeneousSubmodule (Fin r) k 1 :=
      MvPolynomial.isHomogeneous_X k i0
    have hx0_ne : x0 ≠ 0 := MvPolynomial.X_ne_zero i0
    have h_ann_mem : ∀ (i : ℕ) (m : C.X r), m ∈ 𝓜 r i → x0 • m = 0 := by
      intro i m hm
      have h1 : x0 • m ∈ 𝓜 r i := (𝓜 r i).smul_mem x0 hm
      have h2 : x0 • m ∈ 𝓜 r (1 + i) := (hM' r).smul_mem hx0_hom hm
      have hsame : (DirectSum.decompose (𝓜 r) (x0 • m) i : C.X r) = x0 • m :=
        DirectSum.decompose_of_mem_same (𝓜 r) h1
      have hne : (DirectSum.decompose (𝓜 r) (x0 • m) i : C.X r) = 0 :=
        DirectSum.decompose_of_mem_ne (𝓜 r) h2 (by omega : 1 + i ≠ i)
      rw [← hsame, hne]
    have h_ann : ∀ m : C.X r, x0 • m = 0 := by
      classical
      intro m
      have hsum : ∑ i ∈ (DirectSum.decompose (𝓜 r) m).support,
          ((DirectSum.decompose (𝓜 r) m i : 𝓜 r i) : C.X r) = m :=
        DirectSum.sum_support_decompose (𝓜 r) m
      rw [← hsum, Finset.smul_sum]
      apply Finset.sum_eq_zero
      intro i _
      exact h_ann_mem i _ (DirectSum.decompose (𝓜 r) m i).2
    haveI : Module.Free (MvPolynomial (Fin r) k) (C.X r) := h_free r ⟨hr_pos, le_rfl⟩
    have h_sub_r : Subsingleton (C.X r) := by
      let b := Module.Free.chooseBasis (MvPolynomial (Fin r) k) (C.X r)
      have h_empty : IsEmpty (Module.Free.ChooseBasisIndex (MvPolynomial (Fin r) k) (C.X r)) := by
        refine ⟨fun idx => ?_⟩
        have h0 : x0 • b idx = 0 := h_ann (b idx)
        have hrepr := congrArg (fun v => b.repr v idx) h0
        dsimp only at hrepr
        rw [LinearEquiv.map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at hrepr
        exact hx0_ne hrepr
      exact b.repr.toEquiv.subsingleton
    have h_exact_r1 : (C.sc (r + 1)).Exact := h_exact (r + 1)
    have h_zero_prev : CategoryTheory.Limits.IsZero (C.sc (r + 1)).X₁ := by
      have hprev : (ComplexShape.down ℕ).prev (r + 1) = r + 2 :=
        ComplexShape.prev_eq' (ComplexShape.down ℕ) (show r + 1 + 1 = r + 2 by rfl)
      simpa [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor, hprev] using
        hC (r + 2) (by omega)
    have hf0 : (C.sc (r + 1)).f = 0 := h_zero_prev.eq_of_src _ _
    have hmono : CategoryTheory.Mono (C.sc (r + 1)).g := h_exact_r1.mono_g hf0
    have hinj : Function.Injective (C.sc (r + 1)).g := (ModuleCat.mono_iff_injective _).mp hmono
    have h_next : (ComplexShape.down ℕ).next (r + 1) = r :=
      ChainComplex.next_nat_succ r
    have h_sub_next : Subsingleton ((C.sc (r + 1)).X₃) := by
      simpa [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor, h_next] using h_sub_r
    haveI : Subsingleton (C.X (r + 1)) := by
      refine ⟨fun a b => hinj ?_⟩
      exact Subsingleton.elim _ _
    let repr0 : C.X (r + 1) ≃ₗ[MvPolynomial (Fin r) k] (Empty →₀ MvPolynomial (Fin r) k) :=
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun x => Subsingleton.elim _ _
        right_inv := fun f => Subsingleton.elim _ _
        map_add' := fun _ _ => (add_zero 0).symm
        map_smul' := fun _ _ => (smul_zero _).symm }
    exact Module.Free.of_basis ⟨repr0⟩
