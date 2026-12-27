import Mathlib

/--
The field $K = \mathbb{Q}(\sqrt{p_1}, \dots, \sqrt{p_r})$
for a finite list of integers $p_1, \dots, p_r$.
-/
abbrev RatAdjoinSqrt {I : Type} (p : I → ℕ) : Type :=
  Algebra.adjoin ℚ (Set.range (fun i ↦ Real.sqrt (p i)))

private noncomputable def sqrtSubalg (S : Finset ℕ) : Subalgebra ℚ ℝ :=
  Algebra.adjoin ℚ ((fun n : ℕ ↦ Real.sqrt n) '' (S : Set ℕ))

private lemma mem_sqrtSubalg_insert (S : Finset ℕ) (p : ℕ) (x : ℝ) :
    x ∈ sqrtSubalg (insert p S) ↔
      ∃ a ∈ sqrtSubalg S, ∃ b ∈ sqrtSubalg S, x = a + b * Real.sqrt p := by
  constructor
  · intro hx
    let A : Subalgebra ℚ ℝ :=
      { carrier := {y : ℝ | ∃ a ∈ sqrtSubalg S, ∃ b ∈ sqrtSubalg S, y = a + b * Real.sqrt p}
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂ + (p : ℝ) * (b₁ * b₂), ?_, a₁ * b₂ + b₁ * a₂, ?_, ?_⟩
          · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha₁ ha₂)
              (Subalgebra.mul_mem _ (by
                have : (p : ℝ) = algebraMap ℚ ℝ (p : ℚ) := by simp
                rw [this]; exact algebraMap_mem _ _) (Subalgebra.mul_mem _ hb₁ hb₂))
          · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha₁ hb₂)
              (Subalgebra.mul_mem _ hb₁ ha₂)
          · have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg p)
            calc
              (a₁ + b₁ * Real.sqrt p) * (a₂ + b₂ * Real.sqrt p)
                  = a₁ * a₂ + (b₁ * b₂) * (Real.sqrt p * Real.sqrt p) +
                      (a₁ * b₂ + b₁ * a₂) * Real.sqrt p := by ring
              _ = a₁ * a₂ + (p : ℝ) * (b₁ * b₂) + (a₁ * b₂ + b₁ * a₂) * Real.sqrt p := by
                  rw [hsq]; ring
        one_mem' := ⟨1, Subalgebra.one_mem _, 0, Subalgebra.zero_mem _, by ring⟩
        add_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ + a₂, Subalgebra.add_mem _ ha₁ ha₂, b₁ + b₂, Subalgebra.add_mem _ hb₁ hb₂, by ring⟩
        zero_mem' := ⟨0, Subalgebra.zero_mem _, 0, Subalgebra.zero_mem _, by ring⟩
        algebraMap_mem' := fun q ↦ ⟨algebraMap ℚ ℝ q, algebraMap_mem _ q, 0, Subalgebra.zero_mem _, by ring⟩ }
    have hle : sqrtSubalg (insert p S) ≤ A := by
      refine Algebra.adjoin_le ?_
      rintro y ⟨q, hq, rfl⟩
      rw [Finset.mem_coe, Finset.mem_insert] at hq
      rcases hq with rfl | hqS
      · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, by ring⟩
      · exact ⟨Real.sqrt q, Algebra.subset_adjoin ⟨q, hqS, rfl⟩, 0, Subalgebra.zero_mem _, by ring⟩
    exact hle hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hsub : sqrtSubalg S ≤ sqrtSubalg (insert p S) := by
      apply Algebra.adjoin_mono
      apply Set.image_subset
      intro q hq
      exact Finset.mem_insert_of_mem hq
    have hp : Real.sqrt p ∈ sqrtSubalg (insert p S) :=
      Algebra.subset_adjoin ⟨p, Finset.mem_insert_self p S, rfl⟩
    exact Subalgebra.add_mem _ (hsub ha) (Subalgebra.mul_mem _ (hsub hb) hp)

private lemma sqrt_prod_not_mem_rat (T : Finset ℕ) (hT : T.Nonempty) (hTp : ∀ q ∈ T, q.Prime) :
    Real.sqrt ((∏ q ∈ T, q : ℕ) : ℝ) ∉ sqrtSubalg ∅ := by
  intro hmem
  have hbot : sqrtSubalg ∅ = ⊥ := by
    simp [sqrtSubalg]
  rw [hbot, Algebra.mem_bot] at hmem
  rcases hmem with ⟨r, hr⟩
  set N : ℕ := ∏ q ∈ T, q
  have hsqR : (N : ℝ) = ((r ^ 2 : ℚ) : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    rw [← h1, ← hr]
    push_cast
    rfl
  have hsqQ : (N : ℚ) = r ^ 2 := Rat.cast_injective hsqR
  have hN_mul : N * r.den ^ 2 = r.num.natAbs ^ 2 := by
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
    have h2 : (N : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 := by
      rw [hsqQ, ← mul_pow, Rat.mul_den_eq_num]
    have h3 : (((N : ℤ) * (r.den : ℤ) ^ 2 : ℤ) : ℚ) = ((r.num ^ 2 : ℤ) : ℚ) := by
      push_cast; exact h2
    have h4 : (N : ℤ) * (r.den : ℤ) ^ 2 = r.num ^ 2 := Int.cast_injective (α := ℚ) h3
    have h5 : ((N * r.den ^ 2 : ℕ) : ℤ) = ((r.num.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact h4
    exact Int.ofNat.inj h5
  obtain ⟨q, hqT⟩ := hT
  have hq : q.Prime := hTp q hqT
  haveI : Fact q.Prime := ⟨hq⟩
  have hN_pos : 0 < N := Finset.prod_pos fun x hx ↦ (hTp x hx).pos
  have hden_pos : 0 < r.den := r.den_pos
  have hnum_ne : r.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hN_mul
    have : 0 < N * r.den ^ 2 := mul_pos hN_pos (pow_pos hden_pos 2)
    omega
  have hN_split : N = q * ∏ x ∈ T.erase q, x := (Finset.mul_prod_erase T id hqT).symm
  have hrest_pos : 0 < ∏ x ∈ T.erase q, x :=
    Finset.prod_pos fun x hx ↦ (hTp x (Finset.mem_of_mem_erase hx)).pos
  have hndvd : ¬ q ∣ ∏ x ∈ T.erase q, x := by
    rw [hq.prime.dvd_finset_prod_iff]
    rintro ⟨x, hx, hqx⟩
    have hxp : x.Prime := hTp x (Finset.mem_of_mem_erase hx)
    have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
    exact hxq ((Nat.prime_dvd_prime_iff_eq hq hxp).mp hqx).symm
  have hvN : padicValNat q N = 1 := by
    rw [hN_split, padicValNat.mul hq.ne_zero hrest_pos.ne', padicValNat.self hq.one_lt,
      padicValNat.eq_zero_of_not_dvd hndvd]
  have hv_eq := congrArg (padicValNat q) hN_mul
  rw [padicValNat.mul hN_pos.ne' (pow_ne_zero 2 hden_pos.ne'),
    padicValNat.pow 2 hden_pos.ne', padicValNat.pow 2 hnum_ne, hvN] at hv_eq
  omega

private lemma sqrtSubalg_inv_and_not_mem (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∀ x ∈ sqrtSubalg S, x⁻¹ ∈ sqrtSubalg S) ∧
    (∀ T : Finset ℕ, T.Nonempty → (∀ q ∈ T, q.Prime) → Disjoint S T →
      Real.sqrt ((∏ q ∈ T, q : ℕ) : ℝ) ∉ sqrtSubalg S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, fun T hT hTp _ ↦ sqrt_prod_not_mem_rat T hT hTp⟩
    intro x hx
    have hbot : sqrtSubalg ∅ = ⊥ := by simp [sqrtSubalg]
    rw [hbot, Algebra.mem_bot] at hx ⊢
    rcases hx with ⟨r, rfl⟩
    exact ⟨r⁻¹, map_inv₀ (algebraMap ℚ ℝ) r⟩
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
    obtain ⟨hinvS, hnotS⟩ := ih hS'
    have hsqrtp_not : Real.sqrt (p : ℝ) ∉ sqrtSubalg S := by
      have h1 := hnotS {p} (Finset.singleton_nonempty p) (by simpa using hp)
        (Finset.disjoint_singleton_right.mpr hpS)
      simpa using h1
    have hinv_ins : ∀ x ∈ sqrtSubalg (insert p S), x⁻¹ ∈ sqrtSubalg (insert p S) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simpa using Subalgebra.zero_mem _
      · obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sqrtSubalg_insert S p x).mp hx
        set d : ℝ := a ^ 2 - b ^ 2 * (p : ℝ)
        have hd_mem : d ∈ sqrtSubalg S := by
          have hp_mem : (p : ℝ) ∈ sqrtSubalg S := by
            have : (p : ℝ) = algebraMap ℚ ℝ (p : ℚ) := by simp
            rw [this]; exact algebraMap_mem _ _
          exact Subalgebra.sub_mem _ (Subalgebra.pow_mem _ ha 2)
            (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb 2) hp_mem)
        have hd_ne : d ≠ 0 := by
          intro hd0
          have heq : a ^ 2 = b ^ 2 * (p : ℝ) := sub_eq_zero.mp hd0
          by_cases hb0 : b = 0
          · subst hb0
            have ha0 : a = 0 := by
              have : a ^ 2 = 0 := by simpa using heq
              exact pow_eq_zero this
            exact hx0 (by simp [ha0])
          · have hsq : (a * b⁻¹) ^ 2 = Real.sqrt (p : ℝ) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg p), mul_pow, inv_pow, heq]
              field_simp [hb0]
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
            · exact hsqrtp_not (hpos ▸ Subalgebra.mul_mem _ ha (hinvS b hb))
            · have : Real.sqrt (p : ℝ) = -(a * b⁻¹) := by linarith
              exact hsqrtp_not (this ▸ Subalgebra.neg_mem _ (Subalgebra.mul_mem _ ha (hinvS b hb)))
        have hinv_eq : (a + b * Real.sqrt (p : ℝ))⁻¹ = (a * d⁻¹) + (-b * d⁻¹) * Real.sqrt (p : ℝ) := by
          have hmul : (a + b * Real.sqrt (p : ℝ)) * ((a * d⁻¹) + (-b * d⁻¹) * Real.sqrt (p : ℝ)) = 1 := by
            have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg p)
            calc
              (a + b * Real.sqrt p) * (a * d⁻¹ + -b * d⁻¹ * Real.sqrt p)
                  = (a ^ 2 - b ^ 2 * (Real.sqrt p * Real.sqrt p)) * d⁻¹ := by ring
              _ = d * d⁻¹ := by rw [hsq]
              _ = 1 := mul_inv_cancel₀ hd_ne
          exact inv_eq_of_mul_eq_one_right hmul
        rw [hinv_eq, mem_sqrtSubalg_insert]
        exact ⟨a * d⁻¹, Subalgebra.mul_mem _ ha (hinvS d hd_mem),
          -b * d⁻¹, Subalgebra.mul_mem _ (Subalgebra.neg_mem _ hb) (hinvS d hd_mem), rfl⟩
    refine ⟨hinv_ins, ?_⟩
    intro T hT hTp hdisj hmem
    set N : ℕ := ∏ q ∈ T, q
    obtain ⟨a, ha, b, hb, hEq⟩ := (mem_sqrtSubalg_insert S p _).mp hmem
    have hsq : (N : ℝ) = a ^ 2 + b ^ 2 * (p : ℝ) + (2 * a * b) * Real.sqrt (p : ℝ) := by
      have h1 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      have h2 : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      calc
        (N : ℝ) = Real.sqrt (N : ℝ) ^ 2 := h1.symm
        _ = (a + b * Real.sqrt p) ^ 2 := by rw [hEq]
        _ = a ^ 2 + b ^ 2 * (Real.sqrt p ^ 2) + (2 * a * b) * Real.sqrt p := by ring
        _ = a ^ 2 + b ^ 2 * (p : ℝ) + (2 * a * b) * Real.sqrt p := by rw [h2]
    by_cases hab : a * b = 0
    · rcases mul_eq_zero.mp hab with rfl | rfl
      · have hEq' : Real.sqrt (N : ℝ) = b * Real.sqrt (p : ℝ) := by simpa using hEq
        have hpT : p ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self p S)
        have hdisj' : Disjoint S (insert p T) := by
          rw [Finset.disjoint_insert_right]
          exact ⟨hpS, Finset.disjoint_of_subset_left (Finset.subset_insert p S) hdisj⟩
        have hprod : ∏ q ∈ insert p T, q = p * N := Finset.prod_insert hpT
        have hsqrt_pN : Real.sqrt ((∏ q ∈ insert p T, q : ℕ) : ℝ) = b * (p : ℝ) := by
          rw [hprod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), hEq']
          have hsqp : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg p)
          calc
            Real.sqrt p * (b * Real.sqrt p) = b * (Real.sqrt p * Real.sqrt p) := by ring
            _ = b * p := by rw [hsqp]
        have hmem_pN : Real.sqrt ((∏ q ∈ insert p T, q : ℕ) : ℝ) ∈ sqrtSubalg S := by
          rw [hsqrt_pN]
          have hp_mem : (p : ℝ) ∈ sqrtSubalg S := by
            have : (p : ℝ) = algebraMap ℚ ℝ (p : ℚ) := by simp
            rw [this]; exact algebraMap_mem _ _
          exact Subalgebra.mul_mem _ hb hp_mem
        have hTp' : ∀ q ∈ insert p T, q.Prime := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqT
          · exact hp
          · exact hTp q hqT
        exact hnotS (insert p T) (Finset.insert_nonempty p T) hTp' hdisj' hmem_pN
      · have hEq' : Real.sqrt (N : ℝ) = a := by simpa using hEq
        exact hnotS T hT hTp (Finset.disjoint_of_subset_left (Finset.subset_insert p S) hdisj)
          (hEq' ▸ ha)
    · have h2ab_ne : (2 : ℝ) * a * b ≠ 0 := by
        intro h0
        apply hab
        linarith [show (2 : ℝ) * (a * b) = 0 by linarith]
      have h2ab_mem : (2 : ℝ) * a * b ∈ sqrtSubalg S := by
        have h2 : (2 : ℝ) ∈ sqrtSubalg S := by
          have : (2 : ℝ) = algebraMap ℚ ℝ (2 : ℚ) := by simp
          rw [this]; exact algebraMap_mem _ _
        exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h2 ha) hb
      have hN_mem : (N : ℝ) ∈ sqrtSubalg S := by
        have : (N : ℝ) = algebraMap ℚ ℝ (N : ℚ) := by simp
        rw [this]; exact algebraMap_mem _ _
      have hp_mem : (p : ℝ) ∈ sqrtSubalg S := by
        have : (p : ℝ) = algebraMap ℚ ℝ (p : ℚ) := by simp
        rw [this]; exact algebraMap_mem _ _
      have hrhs_mem : (N : ℝ) - (a ^ 2 + b ^ 2 * (p : ℝ)) ∈ sqrtSubalg S :=
        Subalgebra.sub_mem _ hN_mem (Subalgebra.add_mem _ (Subalgebra.pow_mem _ ha 2)
          (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb 2) hp_mem))
      have hsqrtp_eq : Real.sqrt (p : ℝ) = ((N : ℝ) - (a ^ 2 + b ^ 2 * (p : ℝ))) * ((2 : ℝ) * a * b)⁻¹ := by
        have hsub : (2 : ℝ) * a * b * Real.sqrt p = (N : ℝ) - (a ^ 2 + b ^ 2 * (p : ℝ)) := by linarith
        rw [← hsub]
        field_simp [h2ab_ne]
      exact hsqrtp_not (hsqrtp_eq ▸ Subalgebra.mul_mem _ hrhs_mem (hinvS _ h2ab_mem))

/--
Let $p_1, \dots, p_r$ be $r$ different prime numbers.
Prove that the Galois group of $K =\mathbb{Q}(\sqrt{p_1}, \dots, \sqrt{p_r})$ over $\mathbb{Q}$
is $(\mathbb{Z}/2\mathbb{Z})^r$, here $\mathbb{Z}/2\mathbb{Z}$ is the cyclic group of order 2.
-/
theorem galoisGroup_iso_of_distinct_primes {I : Type} [Finite I] (p : I → ℕ)
    (hp : ∀ (i : I), (p i).Prime) (h_inj : p.Injective) :
    Nonempty ((RatAdjoinSqrt p ≃ₐ[ℚ] RatAdjoinSqrt p) ≃* (Multiplicative (I → (ZMod 2)))) := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  let gen : I → RatAdjoinSqrt p := fun i ↦ ⟨Real.sqrt (p i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hgen_sq : ∀ i, gen i ^ 2 = algebraMap ℚ (RatAdjoinSqrt p) (p i) := by
    intro i
    apply Subtype.ext
    simp [gen, Real.sq_sqrt (Nat.cast_nonneg (p i))]
  have hgen_ne : ∀ i, gen i ≠ -gen i := by
    intro i h
    have h1 : Real.sqrt (p i : ℝ) = -Real.sqrt (p i : ℝ) := congrArg Subtype.val h
    have hpos : (0 : ℝ) < Real.sqrt (p i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp i).pos)
    linarith
  have hsigma_pm : ∀ (σ : RatAdjoinSqrt p ≃ₐ[ℚ] RatAdjoinSqrt p) (i : I),
      σ (gen i) = gen i ∨ σ (gen i) = -gen i := by
    intro σ i
    have hsq : (σ (gen i)) ^ 2 = (gen i) ^ 2 := by
      rw [← map_pow, hgen_sq, AlgEquiv.commutes]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  let Φ : (RatAdjoinSqrt p ≃ₐ[ℚ] RatAdjoinSqrt p) →* Multiplicative (I → ZMod 2) :=
    { toFun := fun σ ↦ Multiplicative.ofAdd (fun i ↦ if σ (gen i) = gen i then (0 : ZMod 2) else 1)
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext i
        simp
      map_mul' := fun σ τ ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply, AlgEquiv.mul_apply]
        rcases hsigma_pm τ i with hτ | hτ <;> rcases hsigma_pm σ i with hσ | hσ
        · simp [hτ, hσ]
        · simp [hτ, hσ, (hgen_ne i).symm]
        · simp [hτ, map_neg, hσ, (hgen_ne i).symm]
        · simp [hτ, map_neg, hσ, (hgen_ne i).symm]
          decide }
  have hΦ_inj : Function.Injective Φ := by
    intro σ τ hst
    have hgen_eq : ∀ i, σ (gen i) = τ (gen i) := by
      intro i
      have hi : (if σ (gen i) = gen i then (0 : ZMod 2) else 1) =
          (if τ (gen i) = gen i then (0 : ZMod 2) else 1) :=
        congrFun (congrArg Multiplicative.toAdd hst) i
      rcases hsigma_pm σ i with hσ | hσ <;> rcases hsigma_pm τ i with hτ | hτ
      · rw [hσ, hτ]
      · simp [hσ, hτ, (hgen_ne i).symm] at hi
      · simp [hσ, hτ, (hgen_ne i).symm] at hi
      · rw [hσ, hτ]
    ext x
    have hx : x.1 ∈ Algebra.adjoin ℚ (Set.range (fun i ↦ Real.sqrt (p i))) := x.2
    suffices ∀ y (hy : y ∈ Algebra.adjoin ℚ (Set.range (fun i ↦ Real.sqrt (p i)))),
        (σ ⟨y, hy⟩ : ℝ) = (τ ⟨y, hy⟩ : ℝ) by
      exact this x.1 x.2
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro z ⟨i, rfl⟩
      exact congrArg Subtype.val (hgen_eq i)
    · intro q
      have h1 : (⟨algebraMap ℚ ℝ q, algebraMap_mem _ q⟩ : RatAdjoinSqrt p) =
          algebraMap ℚ (RatAdjoinSqrt p) q := rfl
      rw [h1, AlgEquiv.commutes, AlgEquiv.commutes]
    · intro a b ha hb iha ihb
      have h1 : (⟨a + b, Subalgebra.add_mem _ ha hb⟩ : RatAdjoinSqrt p) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [h1, map_add, map_add]
      exact congrArg₂ (· + ·) iha ihb
    · intro a b ha hb iha ihb
      have h1 : (⟨a * b, Subalgebra.mul_mem _ ha hb⟩ : RatAdjoinSqrt p) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [h1, map_mul, map_mul]
      exact congrArg₂ (· * ·) iha ihb
  have hS_eq : Algebra.adjoin ℚ (Set.range (fun i ↦ Real.sqrt (p i))) =
      sqrtSubalg (Finset.univ.image p) := by
    congr 1
    ext x
    simp [Set.mem_image]
  -- Construct the generator automorphism flipping only `i₀`.
  have hflip : ∀ i₀ : I, ∃ σ : RatAdjoinSqrt p ≃ₐ[ℚ] RatAdjoinSqrt p,
      Φ σ = Multiplicative.ofAdd (Pi.single i₀ (1 : ZMod 2)) := by
    intro i₀
    let S₀ : Finset ℕ := (Finset.univ.erase i₀).image p
    have hS₀_prime : ∀ q ∈ S₀, q.Prime := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      exact hp j
    have hp0_not_mem : p i₀ ∉ S₀ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
      exact (Finset.mem_erase.mp hj).1 (h_inj hjeq)
    have hins_eq : insert (p i₀) S₀ = Finset.univ.image p := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, S₀,
        Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨j, _, rfl⟩)
        · exact ⟨i₀, rfl⟩
        · exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        by_cases hj : j = i₀
        · left; rw [hj]
        · right; exact ⟨j, ⟨hj, trivial⟩, rfl⟩
    obtain ⟨hinvS₀, hnotS₀⟩ := sqrtSubalg_inv_and_not_mem S₀ hS₀_prime
    have hsqrt_not : Real.sqrt (p i₀ : ℝ) ∉ sqrtSubalg S₀ := by
      have h1 := hnotS₀ {p i₀} (Finset.singleton_nonempty _) (by simpa using hp i₀)
        (Finset.disjoint_singleton_right.mpr hp0_not_mem)
      simpa using h1
    have huniq : ∀ a₁ ∈ sqrtSubalg S₀, ∀ b₁ ∈ sqrtSubalg S₀,
        ∀ a₂ ∈ sqrtSubalg S₀, ∀ b₂ ∈ sqrtSubalg S₀,
        a₁ + b₁ * Real.sqrt (p i₀) = a₂ + b₂ * Real.sqrt (p i₀) → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
      by_cases hb : b₁ = b₂
      · subst hb; exact ⟨by linarith, rfl⟩
      · exfalso
        have hdiff_ne : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
        have hdiff_mem : b₁ - b₂ ∈ sqrtSubalg S₀ := Subalgebra.sub_mem _ hb₁ hb₂
        have hsqrt_eq : Real.sqrt (p i₀) = (a₂ - a₁) * (b₁ - b₂)⁻¹ := by
          have h1 : (b₁ - b₂) * Real.sqrt (p i₀) = a₂ - a₁ := by linarith
          rw [← h1]
          field_simp [hdiff_ne]
        exact hsqrt_not (hsqrt_eq ▸ Subalgebra.mul_mem _ (Subalgebra.sub_mem _ ha₂ ha₁) (hinvS₀ _ hdiff_mem))
    have hdecomp : ∀ x : RatAdjoinSqrt p,
        ∃ a ∈ sqrtSubalg S₀, ∃ b ∈ sqrtSubalg S₀, (x : ℝ) = a + b * Real.sqrt (p i₀) := by
      intro x
      have hx : (x : ℝ) ∈ sqrtSubalg (insert (p i₀) S₀) := by
        rw [hins_eq, ← hS_eq]; exact x.2
      exact (mem_sqrtSubalg_insert S₀ (p i₀) x).mp hx
    let getA : RatAdjoinSqrt p → ℝ := fun x ↦ (hdecomp x).choose
    let getB : RatAdjoinSqrt p → ℝ := fun x ↦ (hdecomp x).choose_spec.2.choose
    have hgetA : ∀ x, getA x ∈ sqrtSubalg S₀ := fun x ↦ (hdecomp x).choose_spec.1
    have hgetB : ∀ x, getB x ∈ sqrtSubalg S₀ := fun x ↦ (hdecomp x).choose_spec.2.choose_spec.1
    have hgetEq : ∀ x : RatAdjoinSqrt p, (x : ℝ) = getA x + getB x * Real.sqrt (p i₀) :=
      fun x ↦ (hdecomp x).choose_spec.2.choose_spec.2
    have hget_unique : ∀ (x : RatAdjoinSqrt p) (a b : ℝ),
        a ∈ sqrtSubalg S₀ → b ∈ sqrtSubalg S₀ → (x : ℝ) = a + b * Real.sqrt (p i₀) →
        getA x = a ∧ getB x = b :=
      fun x a b ha hb h ↦ huniq (getA x) (hgetA x) (getB x) (hgetB x) a ha b hb ((hgetEq x).symm.trans h)
    let flipVal : RatAdjoinSqrt p → RatAdjoinSqrt p := fun x ↦
      ⟨getA x - getB x * Real.sqrt (p i₀), by
        rw [hS_eq, ← hins_eq, mem_sqrtSubalg_insert]
        exact ⟨getA x, hgetA x, -getB x, Subalgebra.neg_mem _ (hgetB x), by ring⟩⟩
    have hflip_eval : ∀ (x : RatAdjoinSqrt p) (a b : ℝ),
        a ∈ sqrtSubalg S₀ → b ∈ sqrtSubalg S₀ → (x : ℝ) = a + b * Real.sqrt (p i₀) →
        (flipVal x : ℝ) = a - b * Real.sqrt (p i₀) := by
      intro x a b ha hb h
      obtain ⟨hA, hB⟩ := hget_unique x a b ha hb h
      show getA x - getB x * Real.sqrt (p i₀) = a - b * Real.sqrt (p i₀)
      rw [hA, hB]
    have hflip_invol : ∀ x, flipVal (flipVal x) = x := by
      intro x
      apply Subtype.ext
      have h1 : (flipVal (flipVal x) : ℝ) = getA x - (-getB x) * Real.sqrt (p i₀) :=
        hflip_eval (flipVal x) (getA x) (-getB x) (hgetA x) (Subalgebra.neg_mem _ (hgetB x)) (by
          show getA x - getB x * Real.sqrt (p i₀) = getA x + -getB x * Real.sqrt (p i₀); ring)
      rw [h1, hgetEq x]; ring
    let σ : RatAdjoinSqrt p ≃ₐ[ℚ] RatAdjoinSqrt p :=
      { toFun := flipVal
        invFun := flipVal
        left_inv := hflip_invol
        right_inv := hflip_invol
        map_add' := fun x y ↦ by
          apply Subtype.ext
          have hxy : ((x + y : RatAdjoinSqrt p) : ℝ) =
              (getA x + getA y) + (getB x + getB y) * Real.sqrt (p i₀) := by
            show (x : ℝ) + (y : ℝ) = _
            rw [hgetEq x, hgetEq y]; ring
          have h1 := hflip_eval (x + y) (getA x + getA y) (getB x + getB y)
            (Subalgebra.add_mem _ (hgetA x) (hgetA y))
            (Subalgebra.add_mem _ (hgetB x) (hgetB y)) hxy
          show (flipVal (x + y) : ℝ) = (flipVal x : ℝ) + (flipVal y : ℝ)
          rw [h1]
          show getA x + getA y - (getB x + getB y) * Real.sqrt (p i₀) =
            (getA x - getB x * Real.sqrt (p i₀)) + (getA y - getB y * Real.sqrt (p i₀))
          ring
        map_mul' := fun x y ↦ by
          apply Subtype.ext
          have hp_mem : (p i₀ : ℝ) ∈ sqrtSubalg S₀ := by
            have : (p i₀ : ℝ) = algebraMap ℚ ℝ (p i₀ : ℚ) := by simp
            rw [this]; exact algebraMap_mem _ _
          have hsq : Real.sqrt (p i₀ : ℝ) * Real.sqrt (p i₀ : ℝ) = (p i₀ : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg (p i₀))
          have hxy : ((x * y : RatAdjoinSqrt p) : ℝ) =
              (getA x * getA y + (p i₀ : ℝ) * (getB x * getB y)) +
                (getA x * getB y + getB x * getA y) * Real.sqrt (p i₀) := by
            show (x : ℝ) * (y : ℝ) = _
            rw [hgetEq x, hgetEq y]
            calc
              (getA x + getB x * Real.sqrt (p i₀)) * (getA y + getB y * Real.sqrt (p i₀))
                  = getA x * getA y + (getB x * getB y) * (Real.sqrt (p i₀) * Real.sqrt (p i₀)) +
                      (getA x * getB y + getB x * getA y) * Real.sqrt (p i₀) := by ring
              _ = _ := by rw [hsq]; ring
          have h1 := hflip_eval (x * y)
            (getA x * getA y + (p i₀ : ℝ) * (getB x * getB y))
            (getA x * getB y + getB x * getA y)
            (Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hgetA x) (hgetA y))
              (Subalgebra.mul_mem _ hp_mem (Subalgebra.mul_mem _ (hgetB x) (hgetB y))))
            (Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hgetA x) (hgetB y))
              (Subalgebra.mul_mem _ (hgetB x) (hgetA y))) hxy
          show (flipVal (x * y) : ℝ) = (flipVal x : ℝ) * (flipVal y : ℝ)
          rw [h1]
          show getA x * getA y + (p i₀ : ℝ) * (getB x * getB y) -
              (getA x * getB y + getB x * getA y) * Real.sqrt (p i₀) =
            (getA x - getB x * Real.sqrt (p i₀)) * (getA y - getB y * Real.sqrt (p i₀))
          calc
            getA x * getA y + (p i₀ : ℝ) * (getB x * getB y) -
                (getA x * getB y + getB x * getA y) * Real.sqrt (p i₀)
                = getA x * getA y + (Real.sqrt (p i₀) * Real.sqrt (p i₀)) * (getB x * getB y) -
                    (getA x * getB y + getB x * getA y) * Real.sqrt (p i₀) := by rw [hsq]
            _ = (getA x - getB x * Real.sqrt (p i₀)) * (getA y - getB y * Real.sqrt (p i₀)) := by ring
        commutes' := fun q ↦ by
          apply Subtype.ext
          have h1 := hflip_eval (algebraMap ℚ (RatAdjoinSqrt p) q) (algebraMap ℚ ℝ q) 0
            (algebraMap_mem _ q) (Subalgebra.zero_mem _) (by simp)
          simpa using h1 }
    refine ⟨σ, ?_⟩
    apply Multiplicative.toAdd.injective
    ext j
    simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    by_cases hj : j = i₀
    · subst hj
      have hneg : σ (gen j) = -gen j := by
        apply Subtype.ext
        have h1 := hflip_eval (gen j) 0 1 (Subalgebra.zero_mem _) (Subalgebra.one_mem _)
          (by simp [gen])
        simpa [gen, σ] using h1
      simp [hneg, (hgen_ne j).symm]
    · have hfix : σ (gen j) = gen j := by
        apply Subtype.ext
        have hjS₀ : Real.sqrt (p j) ∈ sqrtSubalg S₀ :=
          Algebra.subset_adjoin ⟨p j, Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩, rfl⟩
        have h1 := hflip_eval (gen j) (Real.sqrt (p j)) 0 hjS₀ (Subalgebra.zero_mem _)
          (by simp [gen])
        simpa [gen, σ] using h1
      simp [hfix, Pi.single_eq_of_ne hj]
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    set f : I → ZMod 2 := Multiplicative.toAdd y
    suffices ∀ (s : Finset I), ∃ σ, Φ σ = Multiplicative.ofAdd (∑ i ∈ s, Pi.single i (f i)) by
      obtain ⟨σ, hσ⟩ := this Finset.univ
      refine ⟨σ, ?_⟩
      rw [hσ]
      have hsum : (∑ i ∈ Finset.univ, Pi.single i (f i)) = f := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      exact ofAdd_toAdd y
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨τ, hτ⟩ := ih
      rw [Finset.sum_insert ha]
      have hfa : f a = 0 ∨ f a = 1 := by
        generalize f a = z
        fin_cases z <;> simp
      rcases hfa with h0 | h1
      · refine ⟨τ, ?_⟩
        rw [hτ, h0, Pi.single_zero, zero_add]
      · obtain ⟨σa, hσa⟩ := hflip a
        refine ⟨σa * τ, ?_⟩
        rw [map_mul, hσa, hτ, ← ofAdd_add, h1]
  exact ⟨MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩
