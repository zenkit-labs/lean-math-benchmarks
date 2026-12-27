import Mathlib

open Polynomial
open scoped IntermediateField

/-- Let $E$ be the splitting field of
\[
f(x) = \frac{x^7 - 1}{x - 1} = x^6 + x^5 + x^4 + x^3 + x^2 + x + 1
\]
over $\mathbb{Q}$. Let $\zeta$ be a zero of $f(x)$, i.e., a primitive seventh root of $1$.
Let $\beta = \zeta + \zeta^2 + \zeta^4$. Show that the intermediate field $\mathbb{Q}(\beta)$
is actually $\mathbb{Q}(\sqrt{-7})$. -/
theorem nonempty_ringEquiv_adjoin_pow_two_add_seven {E : Type} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {7} ℚ E] (ζ : E)
    (h : IsPrimitiveRoot ζ 7) (β : E) (hb : β = ζ + ζ ^ 2 + ζ ^ 4) :
    Nonempty (ℚ⟮β⟯ ≃+* AdjoinRoot (X ^ 2 + 7 : ℚ[X])) := by
  have hβE : β ^ 2 + β + 2 = 0 := by
    have hζ7 : ζ ^ 7 = 1 := h.pow_eq_one
    have hζ1 : ζ ≠ 1 := h.ne_one (by decide)
    have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
      have hmul : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = 0 := by
        calc
          (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6)
              = ζ ^ 7 - 1 := by ring
          _ = 0 := by rw [hζ7, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ1)
    have hζ8 : ζ ^ 8 = ζ := by
      calc
        ζ ^ 8 = ζ ^ 7 * ζ := by ring
        _ = ζ := by rw [hζ7, one_mul]
    rw [hb]
    have hexp : (ζ + ζ ^ 2 + ζ ^ 4) ^ 2 + (ζ + ζ ^ 2 + ζ ^ 4) + 2
        = 2 * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) + (ζ ^ 8 - ζ) := by ring
    rw [hexp, hsum, hζ8]
    ring
  have hirr : Irreducible (X ^ 2 + 7 : ℚ[X]) := by
    have hm : (X ^ 2 + 7 : ℚ[X]).Monic := by
      rw [show (7 : ℚ[X]) = C 7 from rfl]
      exact monic_X_pow_add_C 7 (by decide)
    have hnd : (X ^ 2 + 7 : ℚ[X]).natDegree = 2 := by
      rw [show (7 : ℚ[X]) = C 7 from rfl]
      exact natDegree_X_pow_add_C
    by_contra hni
    rw [hm.not_irreducible_iff_exists_add_mul_eq_coeff hnd] at hni
    rcases hni with ⟨c₁, c₂, h0, h1⟩
    have hc1 : (X ^ 2 + 7 : ℚ[X]).coeff 1 = 0 := by
      rw [coeff_add, coeff_X_pow, show (7 : ℚ[X]) = C 7 from rfl, coeff_C]
      norm_num
    have hc0 : (X ^ 2 + 7 : ℚ[X]).coeff 0 = 7 := by
      rw [coeff_add, coeff_X_pow, show (7 : ℚ[X]) = C 7 from rfl, coeff_C]
      norm_num
    rw [hc0] at h0
    rw [hc1] at h1
    have hsq : c₁ ^ 2 = -7 := by linear_combination h0 - c₁ * h1
    linarith [sq_nonneg c₁]
  haveI : Fact (Irreducible (X ^ 2 + 7 : ℚ[X])) := ⟨hirr⟩
  have hxE : aeval (2 * β + 1) (X ^ 2 + 7 : ℚ[X]) = 0 := by
    simp only [map_add, map_pow, aeval_X, map_ofNat]
    linear_combination 4 * hβE
  let φ : AdjoinRoot (X ^ 2 + 7 : ℚ[X]) →ₐ[ℚ] E :=
    AdjoinRoot.liftHom (X ^ 2 + 7 : ℚ[X]) (2 * β + 1) hxE
  have hmem : ∀ z : AdjoinRoot (X ^ 2 + 7 : ℚ[X]), φ z ∈ ℚ⟮β⟯ := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.liftHom_mk]
      have hβmem : β ∈ ℚ⟮β⟯ := IntermediateField.mem_adjoin_simple_self ℚ β
      have hxmem : 2 * β + 1 ∈ ℚ⟮β⟯ :=
        add_mem (mul_mem (ofNat_mem ℚ⟮β⟯ 2) hβmem) (one_mem ℚ⟮β⟯)
      induction p using Polynomial.induction_on' with
      | h_add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | h_monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem ℚ⟮β⟯ a) (pow_mem hxmem n)
  have hle : ℚ⟮β⟯ ≤ φ.fieldRange := by
    rw [IntermediateField.adjoin_simple_le_iff]
    refine ⟨(AdjoinRoot.root (X ^ 2 + 7 : ℚ[X]) - 1) / 2, ?_⟩
    change φ ((AdjoinRoot.root (X ^ 2 + 7 : ℚ[X]) - 1) / 2) = β
    simp only [map_div₀, map_sub, map_one, map_ofNat, φ, AdjoinRoot.liftHom_root]
    have h2 : (2 : E) ≠ 0 := by
      rw [← map_ofNat (algebraMap ℚ E) 2]
      exact (map_ne_zero (algebraMap ℚ E)).mpr (by norm_num)
    rw [add_sub_cancel_right, mul_div_cancel_left₀ β h2]
  let fRing : AdjoinRoot (X ^ 2 + 7 : ℚ[X]) →+* ℚ⟮β⟯ :=
    { toFun := fun z => ⟨φ z, hmem z⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ a b) }
  have hbij : Function.Bijective fRing :=
    ⟨fun a b hab => φ.toRingHom.injective (congrArg Subtype.val hab),
     fun y => by
       obtain ⟨z, hz⟩ := hle y.2
       exact ⟨z, Subtype.ext hz⟩⟩
  exact ⟨(RingEquiv.ofBijective fRing hbij).symm⟩
