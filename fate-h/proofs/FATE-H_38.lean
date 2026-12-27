import Mathlib

open IntermediateField

/-Let $p$ be a prime number and let $F$ be a field containing $p$-th roots of unity.
Let $K$ be a Galois extension of $F$ with Galois group $\mathbb{Z}_p \times \mathbb{Z}_p$.
Show that there exist two elements $\alpha, \beta \in K^\times$ such that
$K= F(\alpha, \beta)$ and $a = \alpha^p, b = \beta^p \in F$.-/
theorem exists_pow_p_mem_algebraMap_and_adjoin_eq_top {p : Nat} [Fact p.Prime]
    {F K : Type} [Field F] (hF : (primitiveRoots p F).Nonempty) [Field K] [Algebra F K]
    [IsGalois F K] (hK : (K ≃ₐ[F] K) ≃* Multiplicative (ZMod p × ZMod p)) :
    ∃ (α β : K), α ≠ 0 ∧ β ≠ 0 ∧ α ^ p ∈ (algebraMap F K).range ∧ β ^ p ∈ (algebraMap F K).range ∧
    IntermediateField.adjoin F {α, β} = ⊤ := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζF, hζF_mem⟩ := hF
  have hζF : IsPrimitiveRoot ζF p := (mem_primitiveRoots hp_pos).mp hζF_mem
  let ζ : K := algebraMap F K ζF
  have hζ : IsPrimitiveRoot ζ p := hζF.map_of_injective (RingHom.injective (algebraMap F K))
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hp.ne_zero
  have hζ_pow : ζ ^ p = 1 := hζ.pow_eq_one
  have hζ_fix : ∀ g : K ≃ₐ[F] K, g ζ = ζ := fun g => g.commutes ζF
  have hζ_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := by
    intro n
    have hdiv := (Nat.div_add_mod n p).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hζ_pow, one_pow, one_mul]
  letI : Fintype (K ≃ₐ[F] K) := Fintype.ofEquiv _ hK.symm.toEquiv
  have mk_char : ∀ (proj : (ZMod p × ZMod p) →+ ZMod p),
      ∃ (χ : (K ≃ₐ[F] K) →* K),
        (∀ g, χ g = ζ ^ (proj (Multiplicative.toAdd (hK g))).val) ∧
        (∀ g, χ g ≠ 0) ∧
        (∀ g, (χ g) ^ p = 1) ∧
        (∀ g h : K ≃ₐ[F] K, h (χ g) = χ g) := by
    intro proj
    let χ : (K ≃ₐ[F] K) →* K :=
      { toFun := fun g => ζ ^ (proj (Multiplicative.toAdd (hK g))).val
        map_one' := by simp
        map_mul' := fun g₁ g₂ => by
          simp only [map_mul, toAdd_mul, map_add, ZMod.val_add, hζ_mod, pow_add] }
    refine ⟨χ, fun _ => rfl, ?_, ?_, ?_⟩
    · intro g; exact pow_ne_zero _ hζ_ne
    · intro g
      change (ζ ^ (proj (Multiplicative.toAdd (hK g))).val) ^ p = 1
      rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
    · intro g h
      change h (ζ ^ (proj (Multiplicative.toAdd (hK g))).val) = _
      rw [map_pow, hζ_fix]
      rfl
  have mk_eig : ∀ (χ : (K ≃ₐ[F] K) →* K),
      (∀ g, χ g ≠ 0) → (∀ g h : K ≃ₐ[F] K, h (χ g) = χ g) →
      ∃ α : K, α ≠ 0 ∧ ∀ h : K ≃ₐ[F] K, h α = χ h * α := by
    intro χ hχ_ne hχ_fix
    have hne : ∃ x : K, (∑ g : K ≃ₐ[F] K, (χ g)⁻¹ * g x) ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hli : LinearIndependent K (fun (g : K ≃ₐ[F] K) => (g : K → K)) :=
        (linearIndependent_monoidHom K K).comp
          (fun g : K ≃ₐ[F] K => g.toRingHom.toMonoidHom)
          (fun g₁ g₂ h => AlgEquiv.ext fun x => DFunLike.congr_fun h x)
      have hsum : ∑ g ∈ (Finset.univ : Finset (K ≃ₐ[F] K)), (χ g)⁻¹ • (fun x => g x) = 0 := by
        funext x
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall x
      have h1 := linearIndependent_iff'.mp hli Finset.univ (fun g => (χ g)⁻¹) hsum 1 (Finset.mem_univ 1)
      simp only [map_one, inv_one, one_ne_zero] at h1
    rcases hne with ⟨x, hx⟩
    refine ⟨∑ g : K ≃ₐ[F] K, (χ g)⁻¹ * g x, hx, fun h => ?_⟩
    rw [map_sum, Finset.mul_sum]
    have hlhs : ∑ g : K ≃ₐ[F] K, h ((χ g)⁻¹ * g x) = ∑ g : K ≃ₐ[F] K, (χ g)⁻¹ * (h * g) x := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, map_inv₀, hχ_fix]
      rfl
    rw [hlhs]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    change (χ g)⁻¹ * (h * g) x = χ h * ((χ (h * g))⁻¹ * (h * g) x)
    rw [map_mul, mul_inv]
    symm
    calc χ h * ((χ h)⁻¹ * (χ g)⁻¹ * (h * g) x)
        = (χ h * (χ h)⁻¹) * ((χ g)⁻¹ * (h * g) x) := by ring
      _ = (χ g)⁻¹ * (h * g) x := by rw [mul_inv_cancel₀ (hχ_ne h), one_mul]
  obtain ⟨χ₁, hχ₁_def, hχ₁_ne, hχ₁_pow, hχ₁_fix⟩ := mk_char (AddMonoidHom.fst (ZMod p) (ZMod p))
  obtain ⟨χ₂, hχ₂_def, hχ₂_ne, hχ₂_pow, hχ₂_fix⟩ := mk_char (AddMonoidHom.snd (ZMod p) (ZMod p))
  obtain ⟨α, hα_ne, hα_eig⟩ := mk_eig χ₁ hχ₁_ne hχ₁_fix
  obtain ⟨β, hβ_ne, hβ_eig⟩ := mk_eig χ₂ hχ₂_ne hχ₂_fix
  have hα_pow : α ^ p ∈ (algebraMap F K).range := by
    have hmem : α ^ p ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g _
      change g (α ^ p) = α ^ p
      rw [map_pow, hα_eig, mul_pow, hχ₁_pow, one_mul]
    rw [InfiniteGalois.fixedField_bot] at hmem
    exact IntermediateField.mem_bot.mp hmem
  have hβ_pow : β ^ p ∈ (algebraMap F K).range := by
    have hmem : β ^ p ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g _
      change g (β ^ p) = β ^ p
      rw [map_pow, hβ_eig, mul_pow, hχ₂_pow, one_mul]
    rw [InfiniteGalois.fixedField_bot] at hmem
    exact IntermediateField.mem_bot.mp hmem
  refine ⟨α, β, hα_ne, hβ_ne, hα_pow, hβ_pow, ?_⟩
  have hfix : (IntermediateField.adjoin F ({α, β} : Set K)).fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    have hgα : g α = α := hg α (IntermediateField.subset_adjoin F _ (by simp))
    have hgβ : g β = β := hg β (IntermediateField.subset_adjoin F _ (by simp))
    have h1 : χ₁ g = 1 := by
      have : χ₁ g * α = 1 * α := by rw [← hα_eig, hgα, one_mul]
      exact mul_right_cancel₀ hα_ne this
    have h2 : χ₂ g = 1 := by
      have : χ₂ g * β = 1 * β := by rw [← hβ_eig, hgβ, one_mul]
      exact mul_right_cancel₀ hβ_ne this
    rw [hχ₁_def] at h1
    rw [hχ₂_def] at h2
    have hu1 : (Multiplicative.toAdd (hK g)).1 = 0 := by
      have hdvd : p ∣ (Multiplicative.toAdd (hK g)).1.val :=
        (hζ.pow_eq_one_iff_dvd _).mp h1
      have hlt : (Multiplicative.toAdd (hK g)).1.val < p := ZMod.val_lt _
      have hv0 : (Multiplicative.toAdd (hK g)).1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero _).mp hv0
    have hu2 : (Multiplicative.toAdd (hK g)).2 = 0 := by
      have hdvd : p ∣ (Multiplicative.toAdd (hK g)).2.val :=
        (hζ.pow_eq_one_iff_dvd _).mp h2
      have hlt : (Multiplicative.toAdd (hK g)).2.val < p := ZMod.val_lt _
      have hv0 : (Multiplicative.toAdd (hK g)).2.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero _).mp hv0
    have hu : Multiplicative.toAdd (hK g) = 0 := Prod.ext hu1 hu2
    have hKg : hK g = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using hu
    exact hK.injective (by simpa using hKg)
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin F ({α, β} : Set K)),
    hfix, eq_top_iff]
  intro x _
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  rw [Subgroup.mem_bot.mp hg]
  rfl
