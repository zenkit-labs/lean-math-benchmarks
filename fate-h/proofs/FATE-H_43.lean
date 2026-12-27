import Mathlib

open Polynomial

/-- Let $F$ be a field with $\mathbb{Q} \subseteq F \subseteq \mathbb{C}$, where $F/\mathbb{Q}$ is a finite \emph
{abelian} Galois extension. Let $\alpha \in F$ and let $f(x) \in \mathbb{Q}[x]$ be its minimal monic
polynomial. Assume that $|\alpha | =1$. Prove that $|\beta| = 1$ for every complex root $\beta$ of
$f(x)$. -/
theorem norm_eq_one_of_mem_rootSet (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    (h : ∀ f g : F ≃ₐ[ℚ] F, f * g = g * f) (α : F) (f : ℚ[X])
    (h_min : f = minpoly ℚ α) (ha : ‖α‖ = 1)
    (β : ℂ) (hb : β ∈ f.rootSet ℂ) : ‖β‖ = 1 := by
  subst h_min
  let conjQ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let τ : F ≃ₐ[ℚ] F := conjQ.restrictNormal F
  have hτ : ∀ x : F, ((τ x : F) : ℂ) = starRingEnd ℂ (x : ℂ) := by
    intro x
    have hc : ((τ x : F) : ℂ) = conjQ (x : ℂ) := conjQ.restrictNormal_commutes F x
    change ((τ x : F) : ℂ) = Complex.conjAe (x : ℂ) at hc
    rw [Complex.conjAe_coe] at hc
    exact hc
  have hnormF : Normal ℚ F := inferInstance
  have hβ_mem : β ∈ F.val '' (minpoly ℚ α).rootSet F := by
    rw [Polynomial.image_rootSet (hnormF.splits α) F.val]
    exact hb
  rcases hβ_mem with ⟨β', hβ'_root, hβ'⟩
  have hconj : IsConjRoot ℚ β' α :=
    ((isConjRoot_iff_mem_minpoly_rootSet (hnormF.isIntegral α)).mpr hβ'_root).symm
  obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
  have hα_mul : α * τ α = 1 := by
    apply (algebraMap F ℂ).injective
    rw [map_mul, map_one]
    change (α : ℂ) * ((τ α : F) : ℂ) = 1
    rw [hτ α, Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
    have hnorm : ‖(α : ℂ)‖ = 1 := ha
    rw [hnorm]
    norm_num
  have hβ'_mul : β' * τ β' = 1 := by
    have h1 := congrArg σ hα_mul
    rw [map_mul, map_one, hσ] at h1
    have hcomm : σ (τ α) = τ (σ α) := by
      have := AlgEquiv.ext_iff.mp (h σ τ) α
      simpa [AlgEquiv.mul_apply] using this
    rw [hcomm, hσ] at h1
    exact h1
  have hβ_mul : β * starRingEnd ℂ β = 1 := by
    have h1 := congrArg (algebraMap F ℂ) hβ'_mul
    rw [map_mul, map_one] at h1
    change (β' : ℂ) * ((τ β' : F) : ℂ) = 1 at h1
    have hβ'_coe : (β' : ℂ) = β := hβ'
    rwa [hτ β', hβ'_coe] at h1
  have hnsq : (Complex.normSq β : ℂ) = 1 := by
    rw [← Complex.mul_conj β]
    exact hβ_mul
  have hnsqR : Complex.normSq β = 1 := by exact_mod_cast hnsq
  rw [Complex.normSq_eq_abs, ← Complex.norm_eq_abs] at hnsqR
  nlinarith [norm_nonneg β]
