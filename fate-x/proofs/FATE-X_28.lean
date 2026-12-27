import Mathlib

open scoped Pointwise

section PrivateF28
attribute [-instance] DivisionRing.toRatAlgebra

private lemma f28_zpow_fix {A B : Type*} [Field A] [Field B] [Algebra A B]
    (σ : B ≃ₐ[A] B) (x : B) (hx : σ x = x) (n : ℤ) : (σ ^ n) x = x := by
  have hnat : ∀ k : ℕ, (σ ^ k) x = x := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  have hinv : σ⁻¹ x = x :=
    (congrArg σ.symm hx).symm.trans (σ.symm_apply_apply x)
  have hnat_inv : ∀ k : ℕ, ((σ⁻¹) ^ k) x = x := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hinv]
  cases n with
  | ofNat k => simpa using hnat k
  | negSucc k => rw [zpow_negSucc, ← inv_pow]; exact hnat_inv (k + 1)

private lemma f28_normal_of_isAlgClosed {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [IsAlgClosed Ω] : Normal F Ω :=
  { toIsAlgebraic := inferInstance
    splits' := fun _ => IsAlgClosed.splits_codomain _ }

private lemma f28_exists_normalClosure {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω]
    (E : IntermediateField ℚ Ω) [FiniteDimensional ℚ E] :
    ∃ M : IntermediateField ℚ Ω, E ≤ M ∧ FiniteDimensional ℚ M ∧ Normal ℚ M := by
  haveI : Normal ℚ Ω := f28_normal_of_isAlgClosed
  exact ⟨normalClosure ℚ E Ω, IntermediateField.le_normalClosure E,
    normalClosure.is_finiteDimensional ℚ E Ω, normalClosure.normal ℚ E Ω⟩

private lemma f28_exists_primitive_root {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {n : ℕ} (hn : 0 < n) : ∃ ζ : Ω, IsPrimitiveRoot ζ n := by
  have hdeg : (Polynomial.cyclotomic n Ω).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero n Ω),
      Polynomial.natDegree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n Ω) hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero hn).mp hζ⟩

private lemma f28_eq_pow_of_pow_eq_one {Ω : Type} [Field Ω] {ζ x : Ω} {n : ℕ}
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hx : x ^ n = 1) : ∃ k : ℕ, ζ ^ k = x := by
  classical
  let S : Finset Ω := (Finset.range n).image (fun k => ζ ^ k)
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hinj : Set.InjOn (fun k : ℕ => ζ ^ k) (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    dsimp only at hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have haux : ∀ a b : ℕ, a < n → b < n → a ≤ b → ζ ^ a = ζ ^ b → a = b := by
      intro a b ha hb hle hab
      have hpow : ζ ^ (b - a) = 1 := by
        have h1 : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, ← hab]
        exact mul_left_cancel₀ (pow_ne_zero a hζ_ne0) h1
      have hdvd : n ∣ b - a := hζ.dvd_of_pow_eq_one (b - a) hpow
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    rcases le_total i j with hle | hle
    · exact haux i j hi hj hle hij
    · exact (haux j i hj hi hle hij.symm).symm
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  let P : Polynomial Ω := Polynomial.X ^ n - 1
  have hP_ne0 : P ≠ 0 := by
    have : P = Polynomial.X ^ n - Polynomial.C (1 : Ω) := by simp [P]
    rw [this]
    exact Polynomial.X_pow_sub_C_ne_zero hn 1
  have hP_deg : P.natDegree = n := by
    have : P = Polynomial.X ^ n - Polynomial.C (1 : Ω) := by simp [P]
    rw [this]
    exact Polynomial.natDegree_X_pow_sub_C
  have hsub : S ⊆ P.roots.toFinset := by
    intro y hy
    simp only [S, Finset.mem_image, Finset.mem_range] at hy
    rcases hy with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hcard_le : P.roots.toFinset.card ≤ n := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = n := hP_deg
  have heq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hxmem : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]
    simp [P, hx]
  rw [← heq] at hxmem
  simp only [S, Finset.mem_image, Finset.mem_range] at hxmem
  rcases hxmem with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

private lemma f28_X_pow_two_pow_sub_C_irreducible {F : Type} [Field F]
    (r : ℕ) {i a : F} (hi : i ^ 2 = -1) (ha : ∀ b : F, b ^ 2 ≠ a) :
    Irreducible (Polynomial.X ^ (2 ^ r) - Polynomial.C a) := by
  induction r generalizing F with
  | zero => simpa using Polynomial.irreducible_X_sub_C a
  | succ r IH =>
    rw [pow_succ]
    apply X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime Nat.prime_two ha)
    intro E _ _ x hx
    have hx_int : IsIntegral F x := not_not.mp fun h => by
      simpa only [Polynomial.degree_zero, Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2),
        WithBot.natCast_ne_bot] using congrArg Polynomial.degree (hx.symm.trans (dif_neg h))
    apply IH (i := algebraMap F (IntermediateField.adjoin F {x}) i)
      (by rw [← map_pow, hi, map_neg, map_one])
    intro b hb
    apply ha (i * Algebra.norm F b)
    rw [mul_pow, hi, ← map_pow, hb, ← IntermediateField.adjoin.powerBasis_gen hx_int,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    simp [IntermediateField.minpoly_gen, hx]

private lemma f28_exists_prime_not_pow {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω]
    (E : IntermediateField ℚ Ω) [FiniteDimensional ℚ E] (q : ℕ) (hq : q.Prime) :
    ∃ l : ℕ, l.Prime ∧ ∀ x : E, x ^ q ≠ (l : E) := by
  classical
  by_contra hall
  push_neg at hall
  obtain ⟨E', hEE', hE'_fin, hE'_norm⟩ := f28_exists_normalClosure E
  haveI : FiniteDimensional ℚ E' := hE'_fin
  haveI : Normal ℚ E' := hE'_norm
  haveI : IsGalois ℚ E' := ⟨⟩
  have hex : ∀ l : {n : ℕ // n.Prime}, ∃ β : E', β ^ q = (l.1 : E') := by
    intro l
    obtain ⟨x, hx⟩ := hall l.1 l.2
    refine ⟨⟨x.1, hEE' x.2⟩, ?_⟩
    apply Subtype.ext
    simpa using congrArg Subtype.val hx
  let β : {n : ℕ // n.Prime} → E' := fun l => Classical.choose (hex l)
  have hβ : ∀ l : {n : ℕ // n.Prime}, (β l) ^ q = (l.1 : E') :=
    fun l => Classical.choose_spec (hex l)
  have hβ_ne0 : ∀ l : {n : ℕ // n.Prime}, β l ≠ 0 := by
    intro l h0
    have hl0 : (l.1 : E') = 0 := by rw [← hβ l, h0, zero_pow hq.ne_zero]
    have : l.1 = 0 := Nat.cast_eq_zero.mp hl0
    exact l.2.ne_zero this
  let μq := {ζ : E' // ζ ^ q = 1}
  haveI : Finite μq := by
    let P : Polynomial E' := Polynomial.X ^ q - Polynomial.C 1
    have hP_ne0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hq.pos 1
    have hfin : (P.roots.toFinset : Set E').Finite := Finset.finite_toSet _
    have hsub : {ζ : E' | ζ ^ q = 1} ⊆ (P.roots.toFinset : Set E') := by
      intro ζ hζ
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]
      simp [P, show ζ ^ q = 1 from hζ]
    exact (hfin.subset hsub).to_subtype
  haveI : Fintype (E' ≃ₐ[ℚ] E') := AlgEquiv.fintype ℚ E'
  haveI : Finite (E' ≃ₐ[ℚ] E') := Finite.of_fintype _
  haveI : Infinite {n : ℕ // n.Prime} := Nat.infinite_setOf_prime.to_subtype
  let φ : {n : ℕ // n.Prime} → ((E' ≃ₐ[ℚ] E') → μq) := fun l σ =>
    ⟨σ (β l) / β l, by
      rw [div_pow, ← map_pow, hβ l, map_natCast, div_self (Nat.cast_ne_zero.mpr l.2.ne_zero)]⟩
  obtain ⟨l₁, l₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite φ
  have hfix : ∀ σ : E' ≃ₐ[ℚ] E', σ (β l₁ / β l₂) = β l₁ / β l₂ := by
    intro σ
    have hσ := congrArg (fun f => (f σ).1) heq
    dsimp [φ] at hσ
    rw [map_div₀]
    have h1 := hβ_ne0 l₁
    have h2 := hβ_ne0 l₂
    field_simp [h1, h2] at hσ ⊢
    linear_combination hσ
  have hbot : IntermediateField.fixedField (⊤ : Subgroup (E' ≃ₐ[ℚ] E')) = ⊥ :=
    (IsGalois.tfae.out 0 1).mp (inferInstance : IsGalois ℚ E')
  have hmem_bot : β l₁ / β l₂ ∈ (⊥ : IntermediateField ℚ E') := by
    rw [← hbot, IntermediateField.mem_fixedField_iff]
    intro σ _
    exact hfix σ
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hmem_bot
  have hrq : algebraMap ℚ E' (r ^ q) = algebraMap ℚ E' ((l₁.1 : ℚ) / (l₂.1 : ℚ)) := by
    rw [map_pow, hr, div_pow, hβ l₁, hβ l₂, map_div₀, map_natCast, map_natCast]
  have hrq_rat : r ^ q = (l₁.1 : ℚ) / (l₂.1 : ℚ) := (algebraMap ℚ E').injective hrq
  have hmul_rat : (r.num : ℚ) ^ q * (l₂.1 : ℚ) = (l₁.1 : ℚ) * (r.den : ℚ) ^ q := by
    have hden_ne0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hl2_ne0 : (l₂.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr l₂.2.ne_zero
    have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hr_eq, div_pow] at hrq_rat
    field_simp [pow_ne_zero q hden_ne0, hl2_ne0] at hrq_rat
    linarith
  have hmul_int : r.num ^ q * (l₂.1 : ℤ) = (l₁.1 : ℤ) * (r.den : ℤ) ^ q := by
    exact_mod_cast hmul_rat
  have hmul_nat : r.num.natAbs ^ q * l₂.1 = l₁.1 * r.den ^ q := by
    have h := congrArg Int.natAbs hmul_int
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hnum_ne0 : r.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne_zero, zero_mul] at hmul_nat
    have hpos : 0 < l₁.1 * r.den ^ q := mul_pos l₁.2.pos (pow_pos r.pos q)
    omega
  have hl1_ne_l2 : l₁.1 ≠ l₂.1 := fun h => hne (Subtype.ext h)
  have hfac := congrArg (fun n => n.factorization l₁.1) hmul_nat
  dsimp only at hfac
  rw [Nat.factorization_mul (pow_ne_zero q hnum_ne0) l₂.2.ne_zero,
    Nat.factorization_mul l₁.2.ne_zero (pow_ne_zero q r.den_nz),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    l₁.2.factorization_self, l₂.2.factorization,
    Finsupp.single_eq_of_ne hl1_ne_l2.symm] at hfac
  have hmod := congrArg (· % q) hfac
  have hq_gt1 : 1 < q := hq.one_lt
  simp only [add_zero, Nat.mul_mod_right, Nat.add_mod, Nat.mod_eq_of_lt hq_gt1, zero_add] at hmod
  omega

private lemma f28_central_fixes_prime_pow_root {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω]
    (L : IntermediateField ℚ Ω) [FiniteDimensional ℚ L]
    (g : Ω ≃ₐ[L] Ω) (hg : ∀ σ : Ω ≃ₐ[L] Ω, σ * g = g * σ)
    (q r : ℕ) (hq : q.Prime) (hr : 1 ≤ r) (ξ : Ω) (hξ : ξ ^ (q ^ r) = 1) :
    g ξ = ξ := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  by_cases h21 : q = 2 ∧ r = 1
  · rcases h21 with ⟨rfl, rfl⟩
    have hsq : ξ * ξ = 1 := by simpa [pow_two] using hξ
    have h1 : ξ = 1 ∨ ξ = -1 := sq_eq_one_iff.mp (by simpa [pow_two] using hsq)
    rcases h1 with rfl | rfl
    · exact map_one g
    · rw [map_neg, map_one]
  · have hqr_pos : 0 < q ^ r := pow_pos hq.pos r
    obtain ⟨ζ, hζ⟩ := f28_exists_primitive_root (Ω := Ω) hqr_pos
    obtain ⟨k, rfl⟩ := f28_eq_pow_of_pow_eq_one hqr_pos hζ hξ
    suffices hζ_fix : g ζ = ζ by rw [map_pow, hζ_fix]
    let F' : IntermediateField ℚ Ω := L ⊔ IntermediateField.adjoin ℚ {ζ}
    haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({ζ} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
    haveI : FiniteDimensional ℚ F' := IntermediateField.finiteDimensional_sup L _
    have hζF' : ζ ∈ F' :=
      (le_sup_right : IntermediateField.adjoin ℚ {ζ} ≤ F')
        (IntermediateField.mem_adjoin_simple_self ℚ ζ)
    obtain ⟨l, hl_prime, hl_not_pow⟩ := f28_exists_prime_not_pow F' q hq
    have hirr : Irreducible (Polynomial.X ^ (q ^ r) - Polynomial.C (l : F') : Polynomial F') := by
      by_cases hq2 : q = 2
      · subst hq2
        have hr2 : 2 ≤ r := by omega
        let i : F' := ⟨ζ ^ (2 ^ (r - 2)), Subalgebra.pow_mem F'.toSubalgebra hζF' _⟩
        have hi_sq : i ^ 2 = -1 := by
          have hi4 : (i ^ 2) ^ 2 = 1 := by
            apply Subtype.ext
            simp only [i, SubmonoidClass.coe_pow, OneMemClass.coe_one, ← pow_mul]
            have hexp : 2 ^ (r - 2) * (2 * 2) = 2 ^ r := by
              have : 2 ^ (r - 2) * (2 * 2) = 2 ^ (r - 2 + 2) := by ring
              rw [this, Nat.sub_add_cancel hr2]
            rw [hexp, hζ.pow_eq_one]
          have hi2_ne1 : i ^ 2 ≠ 1 := by
            intro h1
            have h1' : ζ ^ (2 ^ (r - 1)) = 1 := by
              have hval := congrArg Subtype.val h1
              simp only [i, SubmonoidClass.coe_pow, OneMemClass.coe_one, ← pow_mul] at hval
              have hexp : 2 ^ (r - 2) * 2 = 2 ^ (r - 1) := by
                rw [← pow_succ, show r - 2 + 1 = r - 1 by omega]
              rwa [hexp] at hval
            have hdvd := hζ.dvd_of_pow_eq_one (2 ^ (r - 1)) h1'
            have hlt : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
            have hle := Nat.le_of_dvd (pow_pos (by norm_num) _) hdvd
            omega
          exact (sq_eq_one_iff.mp hi4).resolve_left hi2_ne1
        exact f28_X_pow_two_pow_sub_C_irreducible r hi_sq hl_not_pow
      · exact X_pow_sub_C_irreducible_of_prime_pow hq hq2 r hl_not_pow
    obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq (l : Ω) hqr_pos
    have hθ_ne0 : θ ≠ 0 := by
      intro h0
      rw [h0, zero_pow hqr_pos.ne'] at hθ
      exact hl_prime.ne_zero (Nat.cast_eq_zero.mp hθ.symm)
    have hmin : minpoly F' θ = Polynomial.X ^ (q ^ r) - Polynomial.C (l : F') := by
      symm
      apply minpoly.eq_of_irreducible_of_monic hirr
      · simp [Polynomial.aeval_def, hθ]
      · exact Polynomial.monic_X_pow_sub_C (l : F') hqr_pos.ne'
    haveI : Algebra.IsAlgebraic F' Ω :=
      Algebra.IsAlgebraic.extendScalars (R := ℚ) (algebraMap ℚ F').injective
    haveI : Normal F' Ω := f28_normal_of_isAlgClosed
    have hroot : Polynomial.aeval (ζ * θ) (minpoly F' θ) = 0 := by
      rw [hmin]
      simp [Polynomial.aeval_def, mul_pow, hζ.pow_eq_one, hθ]
    obtain ⟨τF', hτF'⟩ :=
      minpoly.exists_algEquiv_of_root' (K := F') (L := Ω) (Algebra.IsAlgebraic.isAlgebraic θ) hroot
    let τ : Ω ≃ₐ[L] Ω :=
      { τF'.toRingEquiv with
        commutes' := fun x => τF'.commutes ⟨x.1, (le_sup_left : L ≤ F') x.2⟩ }
    have hτζ : τ ζ = ζ := τF'.commutes ⟨ζ, hζF'⟩
    have hτθ : τ θ = ζ * θ := hτF'
    have hgθ_pow : (g θ / θ) ^ (q ^ r) = 1 := by
      rw [div_pow, ← map_pow, hθ, map_natCast, div_self (Nat.cast_ne_zero.mpr hl_prime.ne_zero)]
    obtain ⟨m, hm⟩ := f28_eq_pow_of_pow_eq_one hqr_pos hζ hgθ_pow
    have hgθ : g θ = ζ ^ m * θ := by
      rw [hm, div_mul_cancel₀ _ hθ_ne0]
    have hcomm := congrArg (fun (e : Ω ≃ₐ[L] Ω) => e θ) (hg τ)
    change τ (g θ) = g (τ θ) at hcomm
    rw [hgθ, hτθ, map_mul, map_pow, hτζ, hτθ, map_mul, hgθ] at hcomm
    have hcancel : ζ ^ m * θ ≠ 0 := mul_ne_zero (pow_ne_zero m (hζ.ne_zero hqr_pos.ne')) hθ_ne0
    have hcomm' : ζ * (ζ ^ m * θ) = g ζ * (ζ ^ m * θ) := by
      calc ζ * (ζ ^ m * θ) = ζ ^ m * (ζ * θ) := by ring
        _ = g ζ * (ζ ^ m * θ) := hcomm
    exact (mul_right_cancel₀ hcancel hcomm').symm

private lemma f28_kummer_contradiction {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω]
    (F : IntermediateField ℚ Ω) [FiniteDimensional ℚ F]
    (hF : Ω ≃ₐ[F] Ω) (hhF_cent : ∀ σ : Ω ≃ₐ[F] Ω, σ * hF = hF * σ)
    (q : ℕ) (hq : q.Prime) (ζ : Ω) (hζ : IsPrimitiveRoot ζ q)
    (β : Ω) (hβ_ne0 : β ≠ 0) (hhF_β : hF β = ζ * β) (hβq_mem : β ^ q ∈ F) : False := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  let k : ℕ := Module.finrank ℚ F + 1
  have hqk_pos : 0 < q ^ k := pow_pos hq.pos k
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq β hqk_pos
  have hγ_ne0 : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hqk_pos.ne'] at hγ
    exact hβ_ne0 hγ.symm
  let η : Ω := hF γ / γ
  have hη_pow_qk : η ^ (q ^ k) = ζ := by
    rw [div_pow, ← map_pow, hγ, hhF_β, mul_div_cancel_right₀ _ hβ_ne0]
  have hη_prim : IsPrimitiveRoot η (q ^ (k + 1)) := by
    have hpow1 : η ^ (q ^ (k + 1)) = 1 := by
      rw [pow_succ, pow_mul, hη_pow_qk, hζ.pow_eq_one]
    have hdvd : orderOf η ∣ q ^ (k + 1) := orderOf_dvd_of_pow_eq_one hpow1
    obtain ⟨t, ht_le, ht_eq⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    have ht_ne : t ≤ k → False := by
      intro htk
      have hdvd_k : orderOf η ∣ q ^ k := ht_eq ▸ Nat.pow_dvd_pow q htk
      have h1 : η ^ (q ^ k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_k
      rw [hη_pow_qk] at h1
      exact hζ.ne_one hq.one_lt h1
    have ht_gt : k < t := by
      by_contra hle
      exact ht_ne (not_lt.mp hle)
    have ht_eq' : t = k + 1 := by omega
    have hord : orderOf η = q ^ (k + 1) := by rw [ht_eq, ht_eq']
    exact hord ▸ IsPrimitiveRoot.orderOf η
  have hη_nmem_F : η ∉ F := by
    intro hηF
    let ηF : F := ⟨η, hηF⟩
    have hηF_prim : IsPrimitiveRoot ηF (q ^ (k + 1)) := by
      have hinj : Function.Injective (algebraMap F Ω) := Subtype.val_injective
      exact (IsPrimitiveRoot.map_iff_of_injective hinj).mp hη_prim
    haveI : NeZero ((q ^ (k + 1) : ℕ) : ℚ) :=
      ⟨Nat.cast_ne_zero.mpr (pow_ne_zero (k + 1) hq.ne_zero)⟩
    have hmin_cyc : Polynomial.cyclotomic (q ^ (k + 1)) ℚ = minpoly ℚ ηF :=
      hηF_prim.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (pow_pos hq.pos (k + 1)))
    have hdeg : (minpoly ℚ ηF).natDegree = q ^ k * (q - 1) := by
      rw [← hmin_cyc, Polynomial.natDegree_cyclotomic,
        Nat.totient_prime_pow hq (Nat.succ_pos k)]
      simp
    have hdeg_le : (minpoly ℚ ηF).natDegree ≤ Module.finrank ℚ F := by
      have hint : IsIntegral ℚ ηF := IsIntegral.of_finite ℚ ηF
      rw [← IntermediateField.adjoin.finrank hint]
      exact Submodule.finrank_le (IntermediateField.adjoin ℚ {ηF}).toSubmodule
    have hpow_ge : 2 ^ k ≤ q ^ k * (q - 1) := by
      have h1 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
      have h2 : 1 ≤ q - 1 := by have := hq.two_le; omega
      nlinarith
    have h2k_gt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  haveI : Algebra.IsAlgebraic F Ω :=
    Algebra.IsAlgebraic.extendScalars (R := ℚ) (algebraMap ℚ F).injective
  haveI : Normal F Ω := f28_normal_of_isAlgClosed
  haveI : IsGalois F Ω := ⟨⟩
  have hbotF : IntermediateField.fixedField (⊤ : Subgroup (Ω ≃ₐ[F] Ω)) = ⊥ :=
    InfiniteGalois.fixedField_bot
  obtain ⟨σ, hση⟩ : ∃ σ : Ω ≃ₐ[F] Ω, σ η ≠ η := by
    by_contra hall
    push_neg at hall
    have hmem : η ∈ (⊥ : IntermediateField F Ω) := by
      rw [← hbotF, IntermediateField.mem_fixedField_iff]
      intro σ _
      exact hall σ
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    exact hη_nmem_F (hc ▸ c.2)
  let ξ : Ω := σ γ / γ
  have hξ_pow : ξ ^ (q ^ (k + 1)) = 1 := by
    have hγ_pow : γ ^ (q ^ (k + 1)) = β ^ q := by
      rw [pow_succ, pow_mul, hγ]
    rw [div_pow, ← map_pow, hγ_pow]
    have hσβ : σ (β ^ q) = β ^ q := σ.commutes ⟨β ^ q, hβq_mem⟩
    rw [hσβ, div_self (pow_ne_zero q hβ_ne0)]
  have hhF_ξ : hF ξ = ξ :=
    f28_central_fixes_prime_pow_root F hF hhF_cent q (k + 1) hq (Nat.succ_pos k) ξ hξ_pow
  have hcomm := congrArg (fun (e : Ω ≃ₐ[F] Ω) => e γ) (hhF_cent σ)
  change σ (hF γ) = hF (σ γ) at hcomm
  have hhF_γ : hF γ = η * γ := (div_mul_cancel₀ _ hγ_ne0).symm
  have hσ_γ : σ γ = ξ * γ := (div_mul_cancel₀ _ hγ_ne0).symm
  rw [hhF_γ, hσ_γ, map_mul, map_mul, hσ_γ, hhF_ξ, hhF_γ] at hcomm
  have hξ_ne0 : ξ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero (k + 1) hq.ne_zero)] at hξ_pow
    exact zero_ne_one hξ_pow
  have hcomm' : σ η * (ξ * γ) = η * (ξ * γ) := by
    calc σ η * (ξ * γ) = ξ * (η * γ) := hcomm
      _ = η * (ξ * γ) := by ring
  exact hση (mul_right_cancel₀ (mul_ne_zero hξ_ne0 hγ_ne0) hcomm')

private lemma f28_resolvent_from_galois {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω]
    (M F : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] [Normal ℚ M] [FiniteDimensional ℚ F]
    (hF : Ω ≃ₐ[F] Ω) (hM : M ≃ₐ[ℚ] M)
    (hhM_agree : ∀ x : M, (hM x : Ω) = hF x.1)
    (q : ℕ) (hq : q.Prime) (hhM_ord : orderOf hM = q)
    (hM0_le_F : ∀ x : M, hM x = x → x.1 ∈ F)
    (ζ : Ω) (hζ : IsPrimitiveRoot ζ q) (hζF : ζ ∈ F) :
    ∃ β : Ω, β ≠ 0 ∧ hF β = ζ * β ∧ β ^ q ∈ F := by
  classical
  haveI : IsGalois ℚ M := ⟨⟩
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hq.ne_zero
  have hhM_pow_q : hM ^ q = 1 := hhM_ord ▸ pow_orderOf_eq_one hM
  have hhM_pow_agree : ∀ (n : ℕ) (x : M), ((hM ^ n) x : Ω) = (hF ^ n) x.1 := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ']
      change (hM ((hM ^ n) x) : Ω) = hF ((hF ^ n) x.1)
      rw [hhM_agree, ih x]
  let φ : Fin q → (M →* Ω) := fun j =>
    M.val.toRingHom.toMonoidHom.comp (hM ^ j.1).toAlgHom.toRingHom.toMonoidHom
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ hj
    have heq : hM ^ j₁.1 = hM ^ j₂.1 := by
      ext x
      have h := congrArg (fun (f : M →* Ω) => f x) hj
      simpa [φ] using h
    ext
    have hmod := pow_injOn_Iio_orderOf (x := hM)
    rw [hhM_ord] at hmod
    exact hmod j₁.2 j₂.2 heq
  have hlin : LinearIndependent Ω (fun j : Fin q => (φ j : M → Ω)) :=
    (linearIndependent_monoidHom M Ω).comp φ hφ_inj
  have hsum_ne0 : ∑ j : Fin q, (ζ ^ j.1)⁻¹ • (φ j : M → Ω) ≠ 0 := by
    intro h0
    have hc := Fintype.linearIndependent_iff.mp hlin (fun j : Fin q => (ζ ^ j.1)⁻¹) h0 ⟨0, hq.pos⟩
    simp at hc
  obtain ⟨x, hx_ne0⟩ : ∃ x : M, (∑ j : Fin q, (ζ ^ j.1)⁻¹ * ((hM ^ j.1) x : Ω)) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hsum_ne0
    ext y
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ] using hall y
  let β : Ω := ∑ j : Fin q, (ζ ^ j.1)⁻¹ * ((hM ^ j.1) x : Ω)
  have hhF_ζ : hF ζ = ζ := hF.commutes ⟨ζ, hζF⟩
  have hhF_β : hF β = ζ * β := by
    have h1 : hF β = ∑ j : Fin q, (ζ ^ j.1)⁻¹ * ((hM ^ (j.1 + 1)) x : Ω) := by
      simp only [β, map_sum, map_mul, map_inv₀, map_pow, hhF_ζ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hhM_agree, pow_succ']
      rfl
    have h2 : ζ * β = ∑ j : Fin q, (ζ * (ζ ^ j.1)⁻¹) * ((hM ^ j.1) x : Ω) := by
      simp only [β, Finset.mul_sum, mul_assoc]
    rw [h1, h2]
    let e : Fin q ≃ Fin q :=
      { toFun := fun j => ⟨(j.1 + 1) % q, Nat.mod_lt _ hq.pos⟩
        invFun := fun j => ⟨(j.1 + (q - 1)) % q, Nat.mod_lt _ hq.pos⟩
        left_inv := fun ⟨j, hj⟩ => by
          ext; dsimp
          have : (j + 1) % q + (q - 1) ≡ j + q [MOD q] := by
            have h1 := Nat.ModEq.add_right (q - 1) (Nat.mod_modEq (j + 1) q)
            have h2 : j + 1 + (q - 1) = j + q := by omega
            rwa [h2] at h1
          rw [Nat.ModEq] at this
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        right_inv := fun ⟨j, hj⟩ => by
          ext; dsimp
          have : (j + (q - 1)) % q + 1 ≡ j + q [MOD q] := by
            have h1 := Nat.ModEq.add_right 1 (Nat.mod_modEq (j + (q - 1)) q)
            have h2 : j + (q - 1) + 1 = j + q := by omega
            rwa [h2] at h1
          rw [Nat.ModEq] at this
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [e]
    by_cases hj : j.1 + 1 < q
    · rw [Nat.mod_eq_of_lt hj]
      congr 1
      rw [pow_succ, mul_inv, mul_comm (ζ ^ j.1)⁻¹, mul_inv_cancel_left₀ hζ_ne0]
    · have hjq : j.1 + 1 = q := by omega
      rw [hjq, Nat.mod_self, pow_zero, inv_one, mul_one, hhM_pow_q, pow_zero, AlgEquiv.one_apply]
      have hinv : (ζ ^ j.1)⁻¹ = ζ := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ, hjq, hζ.pow_eq_one]
      rw [hinv]
  have hhF_pow_β : ∀ r : ℕ, (hF ^ r) β = ζ ^ r * β := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hhF_ζ, hhF_β]
      ring
  have hβq_mem : β ^ q ∈ F := by
    haveI : Algebra.IsAlgebraic F Ω :=
      Algebra.IsAlgebraic.extendScalars (R := ℚ) (algebraMap ℚ F).injective
    haveI : Normal F Ω := f28_normal_of_isAlgClosed
    haveI : IsGalois F Ω := ⟨⟩
    have hbotF : IntermediateField.fixedField (⊤ : Subgroup (Ω ≃ₐ[F] Ω)) = ⊥ :=
      InfiniteGalois.fixedField_bot
    have hmem : β ^ q ∈ (⊥ : IntermediateField F Ω) := by
      rw [← hbotF, IntermediateField.mem_fixedField_iff]
      intro σ _
      let σQ : Ω ≃ₐ[ℚ] Ω := σ.restrictScalars ℚ
      let σM : M ≃ₐ[ℚ] M := AlgEquiv.restrictNormalHom M σQ
      have hσM_fix : σM ∈ (IntermediateField.fixedField (Subgroup.zpowers hM)).fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro y hy
        have hhy : hM y = y :=
          (IntermediateField.mem_fixedField_iff (Subgroup.zpowers hM) y).mp hy
            hM (Subgroup.mem_zpowers hM)
        apply Subtype.ext
        have h1 : (σM y : Ω) = σ y.1 := AlgEquiv.restrictNormalHom_apply M σQ y
        rw [h1]
        exact σ.commutes ⟨y.1, hM0_le_F y hhy⟩
      rw [IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers hM)] at hσM_fix
      have hfin_hM : IsOfFinOrder hM :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨q, hq.pos, hhM_pow_q⟩
      rw [← hfin_hM.mem_powers_iff_mem_zpowers] at hσM_fix
      rcases hσM_fix with ⟨r, hr⟩
      have hσβ : σ β = (hF ^ r) β := by
        have hσζ : σ ζ = ζ := σ.commutes ⟨ζ, hζF⟩
        have hfrζ : (hF ^ r) ζ = ζ := (hF ^ r).commutes ⟨ζ, hζF⟩
        simp only [β, map_sum, map_mul, map_inv₀, map_pow, hσζ, hfrζ]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have h1 : σ ((hM ^ j.1) x : Ω) = (σM ((hM ^ j.1) x) : Ω) :=
          (AlgEquiv.restrictNormalHom_apply M σQ ((hM ^ j.1) x)).symm
        rw [h1, ← hr, hhM_pow_agree r ((hM ^ j.1) x)]
      rw [map_pow, hσβ, hhF_pow_β r, mul_pow, ← pow_mul, mul_comm r q, pow_mul, hζ.pow_eq_one,
        one_pow, one_mul]
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    exact hc ▸ c.2
  exact ⟨β, hx_ne0, hhF_β, hβq_mem⟩

private lemma f28_center_trivial {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω]
    (L : IntermediateField ℚ Ω) [FiniteDimensional ℚ L]
    (g : Ω ≃ₐ[L] Ω) (hg : ∀ σ : Ω ≃ₐ[L] Ω, σ * g = g * σ) : g = 1 := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  by_contra hg1
  obtain ⟨α, hα⟩ := DFunLike.exists_ne hg1
  change g α ≠ α at hα
  let Lα : IntermediateField ℚ Ω := L ⊔ IntermediateField.adjoin ℚ {α}
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set Ω)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  haveI : FiniteDimensional ℚ Lα := IntermediateField.finiteDimensional_sup L _
  obtain ⟨M, hLαM, hM_fin, hM_norm⟩ := f28_exists_normalClosure Lα
  haveI : FiniteDimensional ℚ M := hM_fin
  haveI : Normal ℚ M := hM_norm
  have hLM : L ≤ M := le_trans le_sup_left hLαM
  have hαM : α ∈ M := hLαM ((le_sup_right : IntermediateField.adjoin ℚ {α} ≤ Lα)
    (IntermediateField.mem_adjoin_simple_self ℚ α))
  let gQ : Ω ≃ₐ[ℚ] Ω := g.restrictScalars ℚ
  let gM : M ≃ₐ[ℚ] M := AlgEquiv.restrictNormalHom M gQ
  have hgM_ne1 : gM ≠ 1 := by
    intro h1
    have h2 : (gM ⟨α, hαM⟩ : Ω) = α := by
      have := congrArg (fun (e : M ≃ₐ[ℚ] M) => (e ⟨α, hαM⟩ : Ω)) h1
      simpa using this
    dsimp only [gM] at h2
    rw [AlgEquiv.restrictNormalHom_apply] at h2
    exact hα h2
  haveI : Fintype (M ≃ₐ[ℚ] M) := AlgEquiv.fintype ℚ M
  haveI : Finite (M ≃ₐ[ℚ] M) := Finite.of_fintype _
  let m := orderOf gM
  have hm_ne1 : m ≠ 1 := fun h1 => hgM_ne1 (orderOf_eq_one_iff.mp h1)
  have hm_pos : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_of_finite gM)
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm_ne1
  let h : Ω ≃ₐ[L] Ω := g ^ (m / q)
  have hh_cent : ∀ σ : Ω ≃ₐ[L] Ω, σ * h = h * σ := fun σ => Commute.pow_right (hg σ) (m / q)
  let hQ : Ω ≃ₐ[ℚ] Ω := h.restrictScalars ℚ
  let hM : M ≃ₐ[ℚ] M := AlgEquiv.restrictNormalHom M hQ
  have hhM_eq : hM = gM ^ (m / q) := by
    have hpow : hQ = gQ ^ (m / q) := by
      ext x
      have : ∀ k : ℕ, ((g ^ k).restrictScalars ℚ) x = (gQ ^ k) x := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', pow_succ']; exact congrArg g ih
      exact this (m / q)
    rw [show hM = AlgEquiv.restrictNormalHom M hQ from rfl, hpow, map_pow]
  have hhM_ord : orderOf hM = q := by
    have hpow : hM ^ q = 1 := by
      rw [hhM_eq, ← pow_mul, Nat.div_mul_cancel hqm]
      exact pow_orderOf_eq_one gM
    have hdvd : orderOf hM ∣ q := orderOf_dvd_of_pow_eq_one hpow
    rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hqeq
    · exfalso
      have hgpow : gM ^ (m / q) = 1 := hhM_eq ▸ orderOf_eq_one_iff.mp h1
      have hmdvd : m ∣ m / q := orderOf_dvd_of_pow_eq_one hgpow
      have hdiv_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_pos hqm) hq.pos
      have hle : m ≤ m / q := Nat.le_of_dvd hdiv_pos hmdvd
      have hlt : m / q < m := Nat.div_lt_self hm_pos hq.one_lt
      omega
    · exact hqeq
  let M0 : IntermediateField ℚ Ω :=
    IntermediateField.lift (IntermediateField.fixedField (Subgroup.zpowers hM))
  have hM0_le_M : M0 ≤ M := IntermediateField.lift_le _
  haveI : FiniteDimensional ℚ M0 := by
    letI : Algebra M0 M := RingHom.toAlgebra (IntermediateField.inclusion hM0_le_M)
    exact FiniteDimensional.left ℚ M0 M
  have hL_le_M0 : L ≤ M0 := by
    intro x hxL
    rw [IntermediateField.mem_lift (⟨x, hLM hxL⟩ : M), IntermediateField.mem_fixedField_iff]
    rintro _ ⟨n, rfl⟩
    have h1 : hM ⟨x, hLM hxL⟩ = ⟨x, hLM hxL⟩ := by
      apply Subtype.ext
      rw [AlgEquiv.restrictNormalHom_apply]
      exact h.commutes ⟨x, hxL⟩
    exact f28_zpow_fix hM ⟨x, hLM hxL⟩ h1 n
  have hh_fixes_M0 : ∀ x ∈ M0, h x = x := by
    intro x hx
    have hxM : x ∈ M := hM0_le_M hx
    have hx_in := (IntermediateField.mem_lift (⟨x, hxM⟩ : M)).mp hx
    have hfix := (IntermediateField.mem_fixedField_iff (Subgroup.zpowers hM) ⟨x, hxM⟩).mp hx_in
      hM (Subgroup.mem_zpowers hM)
    have hval := congrArg Subtype.val hfix
    change (hM ⟨x, hxM⟩ : Ω) = x at hval
    rwa [AlgEquiv.restrictNormalHom_apply] at hval
  let h0 : Ω ≃ₐ[M0] Ω := { h.toRingEquiv with commutes' := fun x => hh_fixes_M0 x.1 x.2 }
  have hh0_cent : ∀ σ : Ω ≃ₐ[M0] Ω, σ * h0 = h0 * σ := by
    intro σ
    let σL : Ω ≃ₐ[L] Ω := { σ.toRingEquiv with commutes' := fun x => σ.commutes ⟨x.1, hL_le_M0 x.2⟩ }
    ext x
    exact congrArg (fun (e : Ω ≃ₐ[L] Ω) => e x) (hh_cent σL)
  obtain ⟨ζ, hζ⟩ := f28_exists_primitive_root (Ω := Ω) hq.pos
  have hh_ζ : h ζ = ζ :=
    f28_central_fixes_prime_pow_root M0 h0 hh0_cent q 1 hq le_rfl ζ
      (by simpa [pow_one] using hζ.pow_eq_one)
  let F : IntermediateField ℚ Ω := M0 ⊔ IntermediateField.adjoin ℚ {ζ}
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({ζ} : Set Ω)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup M0 _
  have hζF : ζ ∈ F :=
    (le_sup_right : IntermediateField.adjoin ℚ {ζ} ≤ F)
      (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have hh_fixes_F : ∀ x ∈ F, h x = x := by
    intro x hx
    have hle : F ≤ IntermediateField.fixedField (Subgroup.zpowers hQ) := by
      refine sup_le ?_ ?_
      · intro y hy
        rw [IntermediateField.mem_fixedField_iff]
        rintro _ ⟨n, rfl⟩
        exact f28_zpow_fix hQ y (hh_fixes_M0 y hy) n
      · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
        rintro _ ⟨n, rfl⟩
        exact f28_zpow_fix hQ ζ hh_ζ n
    exact (IntermediateField.mem_fixedField_iff _ x).mp (hle hx) hQ (Subgroup.mem_zpowers hQ)
  let hF : Ω ≃ₐ[F] Ω := { h.toRingEquiv with commutes' := fun x => hh_fixes_F x.1 x.2 }
  have hhF_cent : ∀ σ : Ω ≃ₐ[F] Ω, σ * hF = hF * σ := by
    intro σ
    let σ0 : Ω ≃ₐ[M0] Ω :=
      { σ.toRingEquiv with commutes' := fun x => σ.commutes ⟨x.1, (le_sup_left : M0 ≤ F) x.2⟩ }
    ext x
    exact congrArg (fun (e : Ω ≃ₐ[M0] Ω) => e x) (hh0_cent σ0)
  have hM0_le_F : ∀ x : M, hM x = x → x.1 ∈ F := by
    intro x hx
    apply (le_sup_left : M0 ≤ F)
    rw [IntermediateField.mem_lift x, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨n, rfl⟩
    exact f28_zpow_fix hM x hx n
  obtain ⟨β, hβ_ne0, hhF_β, hβq_mem⟩ :=
    f28_resolvent_from_galois M F hF hM (fun x => AlgEquiv.restrictNormalHom_apply M hQ x)
      q hq hhM_ord hM0_le_F ζ hζ hζF
  exact f28_kummer_contradiction F hF hhF_cent q hq ζ hζ β hβ_ne0 hhF_β hβq_mem

end PrivateF28
attribute [instance] DivisionRing.toRatAlgebra

/--
Let $K/\mathbb{Q}$ be a finite extension.
Let $g$ be a nontrivial element of the absolute Galois group $G(K)$ of $K$.
Show that $g$ admits an infinite number of conjugates.
-/
theorem infinite_conj_of_ne_1_absoluteGaloisGroup (K : Type)
    [Field K] [Algebra ℚ K] [Module.Finite ℚ K] (g : Field.absoluteGaloisGroup K) (h : g ≠ 1) :
    {g' : Field.absoluteGaloisGroup K | IsConj g g'}.Infinite := by
  classical
  intro hfin
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  haveI : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
  haveI : Algebra.IsIntegral K (AlgebraicClosure K) :=
    Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
  haveI : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans (K := ℚ) (L := K) (A := AlgebraicClosure K)
  haveI : Normal K (AlgebraicClosure K) := f28_normal_of_isAlgClosed
  haveI : IsGalois K (AlgebraicClosure K) := ⟨⟩
  haveI : T2Space (Field.absoluteGaloisGroup K) :=
    krullTopology_t2 (K := K) (L := AlgebraicClosure K)
  haveI : TopologicalGroup (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (TopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  let C : Subgroup (Field.absoluteGaloisGroup K) := Subgroup.centralizer ({g} : Set _)
  have hC_closed : IsClosed (C : Set (Field.absoluteGaloisGroup K)) := by
    have hC_eq : (C : Set (Field.absoluteGaloisGroup K)) = {σ | σ * g = g * σ} := by
      ext σ
      simp [C, Subgroup.mem_centralizer_iff, eq_comm]
    rw [hC_eq]
    exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  haveI hC_finIdx : C.FiniteIndex := by
    let φ : Field.absoluteGaloisGroup K ⧸ C → {g' : Field.absoluteGaloisGroup K // IsConj g g'} :=
      Quotient.lift (fun σ => ⟨σ * g * σ⁻¹, isConj_iff.mpr ⟨σ, rfl⟩⟩) (by
        intro σ τ hrel
        apply Subtype.ext
        dsimp
        have hmem : σ⁻¹ * τ ∈ C := QuotientGroup.leftRel_apply.mp hrel
        have hcomm : g * (σ⁻¹ * τ) = (σ⁻¹ * τ) * g :=
          Subgroup.mem_centralizer_iff.mp hmem g (Set.mem_singleton g)
        have h1 : σ * g * σ⁻¹ = τ * g * τ⁻¹ := by
          have h2 := congrArg (fun x => σ * x * τ⁻¹) hcomm
          simpa [mul_assoc] using h2
        exact h1)
    have hφ_inj : Function.Injective φ := by
      intro q1 q2 hq12
      refine Quotient.inductionOn₂ q1 q2 (fun σ τ hst => ?_) hq12
      apply Quotient.sound
      change QuotientGroup.leftRel C σ τ
      rw [QuotientGroup.leftRel_apply]
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hst' : σ * g * σ⁻¹ = τ * g * τ⁻¹ := congrArg Subtype.val hst
      have h1 := congrArg (fun z => σ⁻¹ * z * τ) hst'
      simpa [mul_assoc] using h1
    haveI : Finite {g' : Field.absoluteGaloisGroup K // IsConj g g'} := hfin.to_subtype
    haveI : Finite (Field.absoluteGaloisGroup K ⧸ C) := Finite.of_injective φ hφ_inj
    exact Subgroup.finiteIndex_of_finite_quotient C
  have hC_open : IsOpen (C : Set (Field.absoluteGaloisGroup K)) := by
    rw [← isClosed_compl_iff]
    haveI : Finite (Field.absoluteGaloisGroup K ⧸ C) := Subgroup.finite_quotient_of_finiteIndex C
    let q1 : Field.absoluteGaloisGroup K ⧸ C := QuotientGroup.mk 1
    let S : Set (Field.absoluteGaloisGroup K ⧸ C) := {q | q ≠ q1}
    have hS_fin : S.Finite := Set.toFinite S
    have hcompl : (C : Set (Field.absoluteGaloisGroup K))ᶜ =
        ⋃ q ∈ S, Quotient.out q • (C : Set (Field.absoluteGaloisGroup K)) := by
      ext σ
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, S, Set.mem_setOf_eq]
      constructor
      · intro hσ
        refine ⟨QuotientGroup.mk σ, ?_, ?_⟩
        · intro h1
          have hmem : σ⁻¹ * 1 ∈ C := QuotientGroup.eq.mp h1
          simp only [mul_one, Subgroup.inv_mem_iff] at hmem
          exact hσ hmem
        · have hrel : (Quotient.out (QuotientGroup.mk (s := C) σ))⁻¹ * σ ∈ C := by
            rw [← QuotientGroup.leftRel_apply]
            exact Quotient.exact (Quotient.out_eq (QuotientGroup.mk (s := C) σ))
          exact ⟨(Quotient.out (QuotientGroup.mk (s := C) σ))⁻¹ * σ, hrel, by
            simp [smul_eq_mul]⟩
      · rintro ⟨q, hq1, c, hc, rfl⟩ hmem
        apply hq1
        have hqeq : q = QuotientGroup.mk (Quotient.out q) := (Quotient.out_eq q).symm
        rw [hqeq]
        apply QuotientGroup.eq.mpr
        simp only [mul_one, Subgroup.inv_mem_iff]
        have hmem' : Quotient.out q * c ∈ C := hmem
        have := C.mul_mem hmem' (C.inv_mem hc)
        simpa [mul_assoc] using this
    rw [hcompl]
    exact hS_fin.isClosed_biUnion fun q _ => hC_closed.leftCoset (Quotient.out q)
  let C_cl : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := ⟨C, hC_closed⟩
  let L : IntermediateField K (AlgebraicClosure K) := IntermediateField.fixedField C_cl.1
  have hfix : L.fixingSubgroup = C := InfiniteGalois.fixingSubgroup_fixedField C_cl
  haveI : FiniteDimensional K L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (hfix.symm ▸ hC_open)
  let Lq : IntermediateField ℚ (AlgebraicClosure K) := L.restrictScalars ℚ
  haveI : FiniteDimensional ℚ Lq := Module.Finite.trans K L
  have hgC : g ∈ C := by
    rw [Subgroup.mem_centralizer_iff]
    rintro x rfl
    rfl
  have hgL : g ∈ L.fixingSubgroup := hfix.symm ▸ hgC
  let gL : AlgebraicClosure K ≃ₐ[Lq] AlgebraicClosure K :=
    { g.toRingEquiv with commutes' := fun x => hgL x }
  have hgL_cent : ∀ σ : AlgebraicClosure K ≃ₐ[Lq] AlgebraicClosure K, σ * gL = gL * σ := by
    intro σ
    let σK : Field.absoluteGaloisGroup K :=
      { σ.toRingEquiv with
        commutes' := fun c => σ.commutes ⟨algebraMap K (AlgebraicClosure K) c, L.algebraMap_mem c⟩ }
    have hσL : σK ∈ L.fixingSubgroup := fun x => σ.commutes x
    have hσC : σK ∈ C := hfix ▸ hσL
    have hcomm : g * σK = σK * g :=
      Subgroup.mem_centralizer_iff.mp hσC g (Set.mem_singleton g)
    ext x
    exact congrArg (fun (e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) => e x) hcomm.symm
  have hLq_fin : @FiniteDimensional ℚ Lq _ _ Lq.module' := by
    convert (Module.Finite.trans K L : Module.Finite ℚ Lq)
  have hgL_eq1 : gL = 1 := @f28_center_trivial _ _ _ _ _ Lq hLq_fin gL hgL_cent
  apply h
  exact AlgEquiv.ext fun x =>
    congrArg (fun (e : AlgebraicClosure K ≃ₐ[Lq] AlgebraicClosure K) => e x) hgL_eq1
