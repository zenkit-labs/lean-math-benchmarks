import Mathlib

open Polynomial

/--
Let $F$ be a field and let $f(x) \in F[x]$ be an irreducible polynomial.
Suppose that $K$ is a splitting field for $f(x)$ over $F$ and assume that there exists an element
$\alpha \in K$ such that both $\alpha$ and $\alpha+1$ are roots of $f(x)$.
Prove that there exists an intermediate field $E$ between $K$ and $F$ such that $[K:E]$
is equal to the characteristic of $F$. (In particular, the characteristic of $F$ is not zero)
-/
theorem intermediateField_rank_eq_ringChar (F : Type) [Field F] (f : Polynomial F) (hf : Irreducible f)
    (K : Type) [Field K] [Algebra F K] (hK : f.IsSplittingField F K) (α : K)
    (hα : f.aeval α = 0) (hα1 : f.aeval (α + 1) = 0) :
    ∃ (E : IntermediateField F K), Module.rank E K = ringChar F := by
  classical
  haveI : f.IsSplittingField F K := hK
  haveI : FiniteDimensional F K := Polynomial.IsSplittingField.finiteDimensional K f
  haveI : Normal F K := Normal.of_isSplittingField f
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hmin_dvd : minpoly F α ∣ f := minpoly.dvd F α hα
  have hf_dvd_min : f ∣ minpoly F α := by
    rcases hmin_dvd with ⟨q, hq⟩
    rcases hf.isUnit_or_isUnit hq with hu | hu
    · exact ((minpoly.irreducible hα_int).not_unit hu).elim
    · rcases hu.exists_right_inv with ⟨q', hq'⟩
      refine ⟨q', ?_⟩
      calc minpoly F α = minpoly F α * (q * q') := by rw [hq', mul_one]
        _ = (minpoly F α * q) * q' := by rw [mul_assoc]
        _ = f * q' := by rw [← hq]
  have hmin_root : aeval (α + 1) (minpoly F α) = 0 := by
    rcases hf_dvd_min with ⟨q, hq⟩
    rw [hq, map_mul, hα1, zero_mul]
  let pb := IntermediateField.adjoin.powerBasis hα_int
  have hpb_min : aeval (α + 1) (minpoly F pb.gen) = 0 := by
    have hgen : minpoly F pb.gen = minpoly F α :=
      (minpoly.algHom_eq (IntermediateField.adjoin F {α}).val
        (IntermediateField.adjoin F {α}).val.injective pb.gen).symm
    rw [hgen]
    exact hmin_root
  let φ : IntermediateField.adjoin F {α} →ₐ[F] K := pb.lift (α + 1) hpb_min
  have hφ_gen : φ pb.gen = α + 1 := pb.lift_gen (α + 1) hpb_min
  let ψ : K →ₐ[F] K := φ.liftNormal K
  have hψ_bij : Function.Bijective ψ :=
    ⟨ψ.injective, (LinearMap.injective_iff_surjective (f := ψ.toLinearMap)).mp ψ.injective⟩
  let σ : K ≃ₐ[F] K := AlgEquiv.ofBijective ψ hψ_bij
  have hσα : σ α = α + 1 := by
    have hcomm := φ.liftNormal_commutes K pb.gen
    have hval : (algebraMap (IntermediateField.adjoin F {α}) K) pb.gen = α := rfl
    change ψ α = α + 1
    rw [← hval, hcomm, hφ_gen]
    simp [hval]
  have hσ_pow : ∀ n : ℕ, (σ ^ n) α = α + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_natCast, hσα]
      push_cast
      ring
  have hord_pos : 0 < orderOf σ := orderOf_pos σ
  have hord_ne : orderOf σ ≠ 0 := hord_pos.ne'
  have hord_cast_K : ((orderOf σ : ℕ) : K) = 0 := by
    have h1 : (σ ^ orderOf σ) α = α := by rw [pow_orderOf_eq_one]; rfl
    rw [hσ_pow] at h1
    simpa using add_left_cancel (a := α) (by simpa using h1)
  have hord_cast_F : ((orderOf σ : ℕ) : F) = 0 := by
    apply (algebraMap F K).injective
    rw [map_natCast, map_zero]
    exact hord_cast_K
  have hp_dvd : ringChar F ∣ orderOf σ := (ringChar.spec F (orderOf σ)).mp hord_cast_F
  have hp_ne : ringChar F ≠ 0 := by
    intro hp0
    rw [hp0, zero_dvd_iff] at hp_dvd
    exact hord_ne hp_dvd
  set p := ringChar F
  let m := orderOf σ / p
  have hm_mul : p * m = orderOf σ := Nat.mul_div_cancel' hp_dvd
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hm_mul
    exact hord_ne hm_mul.symm
  have hm_dvd : m ∣ orderOf σ := ⟨p, by rw [mul_comm, hm_mul]⟩
  let τ : K ≃ₐ[F] K := σ ^ m
  have hτ_ord : orderOf τ = p := by
    rw [orderOf_pow_of_dvd hm_ne hm_dvd]
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hm_ne) (by rw [← hm_mul, mul_comm])
  let H : Subgroup (K ≃ₐ[F] K) := Subgroup.zpowers τ
  let E : IntermediateField F K := IntermediateField.fixedField H
  refine ⟨E, ?_⟩
  have hfin : Module.finrank E K = Fintype.card H :=
    IntermediateField.finrank_fixedField_eq_card H
  have hcard : Fintype.card H = p := by
    rw [Fintype.card_zpowers, hτ_ord]
  rw [← Module.finrank_eq_rank, hfin, hcard]
