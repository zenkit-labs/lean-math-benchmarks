import Mathlib

open Polynomial

private lemma zmod7_cube_ne_two : ∀ x : ZMod 7, x ^ 3 - 2 ≠ 0 := by decide

private lemma isField_adjoinRoot_f7 :
    IsField (AdjoinRoot (X ^ 3 - 2 : Polynomial (ZMod 7))) := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  set f : Polynomial (ZMod 7) := X ^ 3 - 2 with hf_def
  have hf_eq : f = X ^ 3 - C (2 : ZMod 7) := by
    rw [hf_def, map_ofNat]
  have hf_monic : f.Monic := by
    rw [hf_eq]
    exact Polynomial.monic_X_pow_sub_C (2 : ZMod 7) (by decide)
  have hf_deg : f.natDegree = 3 := by
    rw [hf_eq]
    exact Polynomial.natDegree_X_pow_sub_C
  have hf_irr : Irreducible f := by
    have hroots : f.roots = 0 := by
      rw [Multiset.eq_zero_iff_forall_not_mem]
      intro a ha
      have hev : eval a f = 0 := (Polynomial.mem_roots hf_monic.ne_zero).mp ha
      rw [hf_eq] at hev
      simp only [eval_sub, eval_pow, eval_X, eval_C] at hev
      exact zmod7_cube_ne_two a hev
    exact (hf_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
      (by omega) (by omega)).mpr hroots
  have hmax : (Ideal.span {f}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hf_irr
  have hfield : IsField ((ZMod 7)[X] ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient (Ideal.span {f})).mp hmax
  exact ⟨hfield.exists_pair_ne, hfield.mul_comm, hfield.mul_inv_cancel⟩

private lemma isPrincipal_polynomial_of_isField {R : Type*} [CommRing R] (hR : IsField R)
    (J : Ideal R[X]) : J.IsPrincipal := by
  classical
  by_cases hJ : J = ⊥
  · refine ⟨0, ?_⟩
    ext x
    simp [hJ, Ideal.mem_span_singleton]
  · have hex : ∃ n : ℕ, ∃ g ∈ J, g ≠ 0 ∧ g.natDegree = n := by
      obtain ⟨x, hxJ, hx0⟩ := (Submodule.ne_bot_iff J).mp hJ
      exact ⟨_, x, hxJ, hx0, rfl⟩
    obtain ⟨g, hgJ, hg0, hgdeg⟩ := Nat.find_spec hex
    refine ⟨g, ?_⟩
    apply le_antisymm
    · intro q hqJ
      suffices ∀ n : ℕ, ∀ q ∈ J, q.natDegree = n → q ∈ Submodule.span R[X] {g} from
        this q.natDegree q hqJ rfl
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro q hqJ hqn
        by_cases hq0 : q = 0
        · rw [hq0]
          exact Submodule.zero_mem _
        · have hle : g.natDegree ≤ q.natDegree := by
            rw [hgdeg]
            exact Nat.find_min' hex ⟨q, hqJ, hq0, rfl⟩
          have hg_lc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
          obtain ⟨c, hc⟩ := hR.mul_inv_cancel hg_lc
          let d := q.natDegree - g.natDegree
          let t : R[X] := C (q.leadingCoeff * c) * X ^ d
          let r : R[X] := q - t * g
          have hrJ : r ∈ J := J.sub_mem hqJ (J.mul_mem_left t hgJ)
          have hq_eq : q = r + t * g := (sub_add_cancel q (t * g)).symm
          have htg_mem : t * g ∈ Submodule.span R[X] {g} :=
            Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton g))
          by_cases hr0 : r = 0
          · rw [hq_eq, hr0, zero_add]
            exact htg_mem
          · have hr_lt : r.natDegree < q.natDegree := by
              by_contra hge
              push_neg at hge
              have hrc_ne : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
              have hd_le : d ≤ r.natDegree := by omega
              have htg_coeff : (t * g).coeff r.natDegree =
                  q.leadingCoeff * c * g.coeff (r.natDegree - d) := by
                have hmul : t * g = C (q.leadingCoeff * c) * (X ^ d * g) := by
                  dsimp only [t]
                  rw [mul_assoc]
                rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
                simp [hd_le]
              have hr_coeff : r.coeff r.natDegree = 0 := by
                dsimp only [r]
                rw [Polynomial.coeff_sub, htg_coeff]
                rcases eq_or_lt_of_le hge with heq | hlt
                · have hsub : r.natDegree - d = g.natDegree := by omega
                  rw [hsub, ← heq]
                  change q.leadingCoeff - q.leadingCoeff * c * g.leadingCoeff = 0
                  calc
                    q.leadingCoeff - q.leadingCoeff * c * g.leadingCoeff
                        = q.leadingCoeff - q.leadingCoeff * (g.leadingCoeff * c) := by ring
                    _ = q.leadingCoeff - q.leadingCoeff * 1 := by rw [hc]
                    _ = 0 := by ring
                · have hq0' : q.coeff r.natDegree = 0 :=
                    Polynomial.coeff_eq_zero_of_natDegree_lt hlt
                  have hg0' : g.coeff (r.natDegree - d) = 0 :=
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                  rw [hq0', hg0', mul_zero, sub_zero]
              exact hrc_ne hr_coeff
            have hr_mem : r ∈ Submodule.span R[X] {g} :=
              ih r.natDegree (by omega) r hrJ rfl
            rw [hq_eq]
            exact Submodule.add_mem _ hr_mem htg_mem
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hgJ

private lemma isPrincipal_of_surjective_polynomial {R S : Type*} [CommRing R] [CommRing S]
    (hR : IsField R) (ψ : R[X] →+* S) (hψ : Function.Surjective ψ) (I : Ideal S) :
    I.IsPrincipal := by
  obtain ⟨g, hg⟩ := isPrincipal_polynomial_of_isField hR (I.comap ψ)
  refine ⟨ψ g, ?_⟩
  rw [← Ideal.map_comap_of_surjective ψ hψ I, hg]
  change (Ideal.span {g}).map ψ = Ideal.span {ψ g}
  rw [Ideal.map_span, Set.image_singleton]

private lemma eval₂_tensor_adjoinRoot_surjective {F : Type*} [CommRing F] (f : F[X]) :
    Function.Surjective
      (Polynomial.eval₂RingHom
        (Algebra.TensorProduct.includeLeftRingHom :
          AdjoinRoot f →+* TensorProduct F (AdjoinRoot f) (AdjoinRoot f))
        ((1 : AdjoinRoot f) ⊗ₜ[F] AdjoinRoot.root f)) := by
  let incL : AdjoinRoot f →+* TensorProduct F (AdjoinRoot f) (AdjoinRoot f) :=
    Algebra.TensorProduct.includeLeftRingHom
  let incR : AdjoinRoot f →ₐ[F] TensorProduct F (AdjoinRoot f) (AdjoinRoot f) :=
    Algebra.TensorProduct.includeRight
  let ψ := Polynomial.eval₂RingHom incL ((1 : AdjoinRoot f) ⊗ₜ[F] AdjoinRoot.root f)
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero ψ⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨P, rfl⟩
    rcases ihy with ⟨Q, rfl⟩
    exact ⟨P + Q, map_add ψ P Q⟩
  | tmul u v =>
    induction v using AdjoinRoot.induction_on with
    | ih q =>
      refine ⟨C u * q.map (algebraMap F (AdjoinRoot f)), ?_⟩
      have hC : ψ (C u) = u ⊗ₜ[F] (1 : AdjoinRoot f) := by
        simp [ψ, incL]
      have hq : ψ (q.map (algebraMap F (AdjoinRoot f))) =
          (1 : AdjoinRoot f) ⊗ₜ[F] AdjoinRoot.mk f q := by
        dsimp only [ψ]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
        have hcomp : incL.comp (algebraMap F (AdjoinRoot f)) =
            algebraMap F (TensorProduct F (AdjoinRoot f) (AdjoinRoot f)) :=
          Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.trans incR.comp_algebraMap
        rw [hcomp]
        change aeval (incR (AdjoinRoot.root f)) q = incR (AdjoinRoot.mk f q)
        rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq]
      rw [map_mul, hC, hq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-
Prove that the prime ideals of $\mathbb{F}_7[\alpha] \otimes_{\mathbb{F}_7} \mathbb{F}_7[\alpha]$ are principal, where $\alpha^3 = 2$.
-/
theorem isPrincipal_of_ideal_tensor_zMod_seven
    (p : Ideal (TensorProduct (ZMod 7) (AdjoinRoot (X ^ 3 - 2 : Polynomial (ZMod 7)))
    (AdjoinRoot (X ^ 3 - 2 : Polynomial (ZMod 7))))) [p.IsPrime] : p.IsPrincipal :=
  isPrincipal_of_surjective_polynomial isField_adjoinRoot_f7 _
    (eval₂_tensor_adjoinRoot_surjective (X ^ 3 - 2 : Polynomial (ZMod 7))) p
