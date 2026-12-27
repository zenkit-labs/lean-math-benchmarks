import Mathlib

open Polynomial

private lemma perm_fin_le_three_solvable {n : ℕ} (hn : n ≤ 3) :
    IsSolvable (Equiv.Perm (Fin n)) := by
  interval_cases n
  · exact isSolvable_of_comm (by decide)
  · exact isSolvable_of_comm (by decide)
  · exact isSolvable_of_comm (by decide)
  · have hcomm_ker : ∀ a b : (Equiv.Perm.sign (α := Fin 3)).ker, a * b = b * a := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      apply Subtype.ext
      change a * b = b * a
      rw [MonoidHom.mem_ker] at ha hb
      revert a b ha hb
      decide
    haveI : IsSolvable (Equiv.Perm.sign (α := Fin 3)).ker := isSolvable_of_comm hcomm_ker
    haveI : IsSolvable ℤˣ := isSolvable_of_comm mul_comm
    exact solvable_of_ker_le_range
      (Equiv.Perm.sign (α := Fin 3)).ker.subtype
      (Equiv.Perm.sign (α := Fin 3))
      (fun x hx => ⟨⟨x, hx⟩, rfl⟩)

private lemma perm_solvable_of_card_le_three {α : Type*} [Fintype α] (hcard : Fintype.card α ≤ 3) :
    IsSolvable (Equiv.Perm α) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let f : Equiv.Perm α →* Equiv.Perm (Fin (Fintype.card α)) :=
    { toFun := fun σ => (e.symm.trans σ).trans e
      map_one' := by
        ext i
        simp
      map_mul' := fun σ τ => by
        ext i
        simp }
  have hf_inj : Function.Injective f := by
    intro σ τ h
    ext x
    have hx := Equiv.congr_fun h (e x)
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply, Equiv.symm_apply_apply] at hx
    exact e.injective hx
  haveI : IsSolvable (Equiv.Perm (Fin (Fintype.card α))) := perm_fin_le_three_solvable hcard
  exact solvable_of_solvable_injective hf_inj

/--For a positive integer $a$, consider the polynomial $$ f_a = x^6 + 3ax^4 + 3x^3 + 3ax^2 + 1.
 $$ Let $F$ be the splitting field of $f_a$. Show that its Galois group is solvable.-/
theorem isSolvable_X_pow_six_add_gal {a : ℤ} (ha : a > 0) : IsSolvable
    (X ^ 6 + C (3 * a : ℚ) * X ^ 4 + C 3 * X ^ 3 + C (3 * a : ℚ) * X ^ 2 + C 1 : ℚ[X]).Gal:= by
  let f : ℚ[X] := X ^ 6 + C (3 * a : ℚ) * X ^ 4 + C 3 * X ^ 3 + C (3 * a : ℚ) * X ^ 2 + C 1
  let g : ℚ[X] := X ^ 3 + C (3 * ((a : ℚ) - 1)) * X + C 3
  let E := f.SplittingField
  change IsSolvable f.Gal
  have hg_ne : g ≠ 0 := by
    intro h0
    have h3 := congrArg (fun p : ℚ[X] => p.coeff 3) h0
    simp only [g, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h3
    norm_num at h3
  have hg_deg : g.natDegree ≤ 3 := by
    dsimp only [g]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · exact le_trans (Polynomial.natDegree_mul_le) (by simp only [natDegree_C, natDegree_X]; omega)
  have hgE_ne : g.map (algebraMap ℚ E) ≠ 0 :=
    Polynomial.map_ne_zero hg_ne
  classical
  letI : Fintype (g.rootSet E) := Set.Finite.fintype (Polynomial.rootSet_finite g E)
  have hcard : Fintype.card (g.rootSet E) ≤ 3 := by
    have h1 : Fintype.card (g.rootSet E) = (g.map (algebraMap ℚ E)).roots.toFinset.card := by
      have hset : g.rootSet E = ((g.map (algebraMap ℚ E)).roots.toFinset : Set E) :=
        Polynomial.rootSet_def g E
      exact (Fintype.card_congr (Equiv.setCongr hset)).trans (Fintype.card_coe _)
    calc
      Fintype.card (g.rootSet E) = (g.map (algebraMap ℚ E)).roots.toFinset.card := h1
      _ ≤ (g.map (algebraMap ℚ E)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (g.map (algebraMap ℚ E)).natDegree := Polynomial.card_roots' _
      _ ≤ g.natDegree := Polynomial.natDegree_map_le
      _ ≤ 3 := hg_deg
  have hmem_rootSet : ∀ (σ : f.Gal) (y : g.rootSet E), σ y.1 ∈ g.rootSet E := by
    intro σ y
    rw [Polynomial.mem_rootSet_of_ne hg_ne]
    have hy0 : aeval y.1 g = 0 := Polynomial.aeval_eq_zero_of_mem_rootSet y.2
    rw [Polynomial.aeval_algHom_apply, hy0, map_zero]
  let φ : f.Gal →* Equiv.Perm (g.rootSet E) :=
    { toFun := fun σ =>
        { toFun := fun y => ⟨σ y.1, hmem_rootSet σ y⟩
          invFun := fun y => ⟨σ.symm y.1, hmem_rootSet σ.symm y⟩
          left_inv := fun y => Subtype.ext (σ.symm_apply_apply y.1)
          right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }
      map_one' := by
        ext y
        rfl
      map_mul' := fun σ τ => by
        ext y
        rfl }
  have hsq : ∀ σ : φ.ker, σ * σ = 1 := by
    rintro ⟨σ, hσ⟩
    apply Subtype.ext
    change σ * σ = 1
    apply Polynomial.Gal.ext
    intro α hα
    have hα_eval : aeval α f = 0 := Polynomial.aeval_eq_zero_of_mem_rootSet hα
    have hα0 : α ≠ 0 := by
      intro h0
      subst h0
      simp only [f, map_add, map_mul, map_pow, aeval_X, aeval_C] at hα_eval
      norm_num at hα_eval
    let β : E := α + α⁻¹
    have hβ_eval : aeval β g = 0 := by
      have hrel : α ^ 3 * aeval β g = aeval α f := by
        simp only [f, g, β, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_mul,
          Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one, Rat.cast_intCast]
        field_simp [hα0]
        ring
      rw [hα_eval] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 hα0)
    have hβ_mem : β ∈ g.rootSet E := (Polynomial.mem_rootSet_of_ne hg_ne).mpr hβ_eval
    have hσβ : σ β = β := by
      rw [MonoidHom.mem_ker] at hσ
      have h1 := Equiv.congr_fun hσ ⟨β, hβ_mem⟩
      exact congrArg Subtype.val h1
    have hquad : (σ α - α) * (σ α - α⁻¹) = 0 := by
      have h0 : α ^ 2 - β * α + 1 = 0 := by
        dsimp only [β]
        field_simp [hα0]
        ring
      have h1 : σ (α ^ 2 - β * α + 1) = 0 := by rw [h0, map_zero]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, hσβ] at h1
      have h2 : (σ α - α) * (σ α - α⁻¹) = (σ α) ^ 2 - β * σ α + 1 := by
        dsimp only [β]
        field_simp [hα0]
        ring
      rw [h2, h1]
    rcases mul_eq_zero.mp hquad with h | h
    · have hσα : σ α = α := sub_eq_zero.mp h
      change σ (σ α) = α
      rw [hσα, hσα]
    · have hσα : σ α = α⁻¹ := sub_eq_zero.mp h
      change σ (σ α) = α
      rw [hσα, map_inv₀, hσα, inv_inv]
  have hcomm_ker : ∀ x y : φ.ker, x * y = y * x := by
    intro x y
    have hx : x⁻¹ = x := inv_eq_of_mul_eq_one_right (hsq x)
    have hy : y⁻¹ = y := inv_eq_of_mul_eq_one_right (hsq y)
    have hxy : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right (hsq (x * y))
    calc
      x * y = (x * y)⁻¹ := hxy.symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hx, hy]
  haveI : IsSolvable φ.ker := isSolvable_of_comm hcomm_ker
  haveI : IsSolvable (Equiv.Perm (g.rootSet E)) := perm_solvable_of_card_le_three hcard
  exact solvable_of_ker_le_range φ.ker.subtype φ (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
