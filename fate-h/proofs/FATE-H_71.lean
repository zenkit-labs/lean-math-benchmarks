import Mathlib

open Polynomial

/-- Prove that $k[x,y]$ is not a Dedekind ring. -/
theorem not_isDedekindRing_mvPolynomial_fin_two {k : Type} [Field k] :
    ¬ IsDedekindRing (MvPolynomial (Fin 2) k) := by
  intro h
  haveI : Ring.DimensionLEOne (MvPolynomial (Fin 2) k) := h.toDimensionLEOne
  let f₁ : MvPolynomial (Fin 2) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
  let f₂ : MvPolynomial (Fin 2) k →+* k :=
    MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : Fin 2 => (0 : k))
  let p₁ : Ideal (MvPolynomial (Fin 2) k) := RingHom.ker f₁
  let p₂ : Ideal (MvPolynomial (Fin 2) k) := RingHom.ker f₂
  haveI hp₁ : p₁.IsPrime := RingHom.ker_isPrime f₁
  haveI hp₂ : p₂.IsPrime := RingHom.ker_isPrime f₂
  have hcomp : (Polynomial.evalRingHom (0 : k)).comp f₁ = f₂ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f₁, f₂]
    · intro i
      fin_cases i <;> simp [f₁, f₂]
  have h01 : (⊥ : Ideal (MvPolynomial (Fin 2) k)) < p₁ := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈ p₁ := by
      simp [p₁, f₁]
    rw [hbot, Ideal.mem_bot] at hmem
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : k))) hmem
    simp at h1
  have h12 : p₁ < p₂ := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      rw [RingHom.mem_ker] at hx ⊢
      rw [← hcomp, RingHom.comp_apply, hx, map_zero]
    · intro heq
      have hmem2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ p₂ := by
        simp [p₂, f₂]
      rw [← heq] at hmem2
      simp [p₁, f₁] at hmem2
  exact Ring.DimensionLEOne.not_lt_lt ⊥ p₁ p₂ ⟨h01, h12⟩
