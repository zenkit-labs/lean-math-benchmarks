import Mathlib

section
open Polynomial

private lemma galois_finrank_pow
    {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (p : ℕ) [hp : Fact (Nat.Prime p)]
    (h : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
      Module.finrank F E ≠ 1 → p ∣ Module.finrank F E) :
    ∃ k, Module.finrank F L = p ^ k := by
  classical
  let P : Sylow p (L ≃ₐ[F] L) := Classical.arbitrary (Sylow p (L ≃ₐ[F] L))
  let M := IntermediateField.fixedField P.toSubgroup
  have hcardL : Fintype.card (L ≃ₐ[F] L) = Module.finrank F L := IsGalois.card_aut_eq_finrank F L
  have hcardM : Module.finrank M L = Fintype.card P.toSubgroup :=
    IntermediateField.finrank_fixedField_eq_card P.toSubgroup
  have hPcard : Nat.card P = p ^ (Nat.card (L ≃ₐ[F] L)).factorization p := Sylow.card_eq_multiplicity P
  have hmul : Module.finrank F M * Module.finrank M L = Module.finrank F L :=
    Module.finrank_mul_finrank F M L
  have hNatG : Nat.card (L ≃ₐ[F] L) = Module.finrank F L := by
    rw [Nat.card_eq_fintype_card, hcardL]
  have hNatP : Nat.card P = Module.finrank M L := by
    rw [Nat.card_eq_fintype_card, hcardM]
  have hmul' : Module.finrank F M * p ^ ((Nat.card (L ≃ₐ[F] L)).factorization p) = Nat.card (L ≃ₐ[F] L) := by
    rw [← hPcard, hNatP, hmul, ← hNatG]
  have hnotdvd : ¬ p ∣ Module.finrank F M := by
    rintro ⟨t, ht⟩
    have hdvd : p ^ ((Nat.card (L ≃ₐ[F] L)).factorization p + 1) ∣ Nat.card (L ≃ₐ[F] L) := by
      refine ⟨t, ?_⟩
      calc Nat.card (L ≃ₐ[F] L)
          = Module.finrank F M * p ^ ((Nat.card (L ≃ₐ[F] L)).factorization p) := hmul'.symm
        _ = (p * t) * p ^ ((Nat.card (L ≃ₐ[F] L)).factorization p) := by rw [ht]
        _ = p ^ ((Nat.card (L ≃ₐ[F] L)).factorization p + 1) * t := by rw [pow_succ]; ring
    have hpos : Nat.card (L ≃ₐ[F] L) ≠ 0 := Nat.card_pos.ne'
    have hle := (hp.out.pow_dvd_iff_le_factorization hpos).mp hdvd
    omega
  have hM1 : Module.finrank F M = 1 := by
    by_contra hne
    exact hnotdvd (h M hne)
  refine ⟨(Nat.card (L ≃ₐ[F] L)).factorization p, ?_⟩
  rw [← hmul, hM1, one_mul, ← hNatP, hPcard]

private lemma separable_finrank_pow
    {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] (p : ℕ) [hp : Fact (Nat.Prime p)]
    (h : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
      Module.finrank F E ≠ 1 → p ∣ Module.finrank F E) :
    ∃ k, Module.finrank F K = p ^ k := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hK_deg : Module.finrank F K = (minpoly F α).natDegree := by
    have h1 : Module.finrank F K = Module.finrank F (IntermediateField.adjoin F ({α} : Set K)) :=
      (LinearEquiv.finrank_eq
        ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv).toLinearEquiv).symm
    rw [h1, IntermediateField.adjoin.finrank hα_int]
  set f : F[X] := minpoly F α
  have hf_sep : f.Separable := Algebra.IsSeparable.isSeparable F α
  have hf_irr : Irreducible f := minpoly.irreducible hα_int
  have hf_monic : f.Monic := minpoly.monic hα_int
  let L := f.SplittingField
  haveI : FiniteDimensional F L := Polynomial.IsSplittingField.finiteDimensional (K := F) (L := L) f
  haveI : IsGalois F L := IsGalois.of_separable_splitting_field hf_sep
  obtain ⟨m, hm⟩ := galois_finrank_pow (F := F) (L := L) p h
  have hfL_deg : (f.map (algebraMap F L)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap F L).injective]
    intro h0
    have hnd : f.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have hpos : 0 < f.natDegree := minpoly.natDegree_pos hα_int
    omega
  obtain ⟨β, hβ⟩ := Polynomial.exists_root_of_splits' (algebraMap F L) (Polynomial.SplittingField.splits f) hfL_deg
  have hβ_aeval : aeval β f = 0 := by
    rw [aeval_def]
    exact hβ
  have hβ_int : IsIntegral F β := ⟨f, hf_monic, hβ_aeval⟩
  have hmpβ : minpoly F β = f := (minpoly.eq_of_irreducible_of_monic hf_irr hβ_aeval hf_monic).symm
  have hFβ_deg : Module.finrank F (IntermediateField.adjoin F ({β} : Set L)) = f.natDegree := by
    rw [IntermediateField.adjoin.finrank hβ_int, hmpβ]
  have hdvd : Module.finrank F K ∣ p ^ m := by
    rw [hK_deg, ← hFβ_deg, ← hm]
    exact ⟨Module.finrank (IntermediateField.adjoin F ({β} : Set L)) L,
      (Module.finrank_mul_finrank F (IntermediateField.adjoin F ({β} : Set L)) L).symm⟩
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  exact ⟨k, hk⟩

private lemma purelyInseparable_finrank_pow (q : ℕ) :
    ∀ n : ℕ, ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
      [IsPurelyInseparable K E] [ExpChar K q],
      Module.finrank K E = n → ∃ m, n = q ^ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K E _ _ _ _ _ _ hn
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · have hne1 : Module.finrank K E ≠ 1 := by omega
      have hex : ∃ x : E, x ∉ (⊥ : IntermediateField K E) := by
        by_contra hall
        push_neg at hall
        have htop : (⊥ : IntermediateField K E) = ⊤ := eq_top_iff.mpr fun x _ => hall x
        have hfr : Module.finrank K (⊥ : IntermediateField K E) = Module.finrank K E := by
          rw [htop]
          exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
        rw [IntermediateField.finrank_bot] at hfr
        exact hne1 hfr.symm
      obtain ⟨x, hx⟩ := hex
      obtain ⟨k, a, hmp⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C K q x
      let L := IntermediateField.adjoin K ({x} : Set E)
      have hKL : Module.finrank K L = q ^ k := by
        have hint : IsIntegral K x := IsPurelyInseparable.isIntegral' K x
        rw [IntermediateField.adjoin.finrank hint, hmp, natDegree_X_pow_sub_C]
      have hKL_gt1 : 1 < Module.finrank K L := by
        have hpos : 0 < Module.finrank K L := Module.finrank_pos
        have hne : Module.finrank K L ≠ 1 := by
          intro hL1
          have hbot : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp hL1
          have hxL : x ∈ L := IntermediateField.mem_adjoin_simple_self K x
          rw [hbot] at hxL
          exact hx hxL
        omega
      have hmul : Module.finrank K L * Module.finrank L E = n := by
        rw [← hn]
        exact Module.finrank_mul_finrank K L E
      have hLE_pos : 0 < Module.finrank L E := Module.finrank_pos
      have hLE_lt : Module.finrank L E < n := by
        nlinarith
      haveI : IsPurelyInseparable L E := IsPurelyInseparable.tower_top K L E
      haveI : ExpChar L q := expChar_of_injective_algebraMap (algebraMap K L).injective q
      obtain ⟨m', hm'⟩ := ih (Module.finrank L E) hLE_lt L E rfl
      refine ⟨k + m', ?_⟩
      rw [← hmul, hKL, hm', pow_add]

private lemma coeff_X_sub_C_pow_pred {L : Type*} [Field L] (α : L) :
    ∀ n : ℕ, ((X - C α) ^ (n + 1)).coeff n = -((n + 1 : ℕ) : L) * α := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, coeff_mul_X_sub_C]
    have hmonic : ((X - C α) ^ (n + 1)).Monic := (monic_X_sub_C α).pow (n + 1)
    have hdeg : ((X - C α) ^ (n + 1)).natDegree = n + 1 := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hlead : ((X - C α) ^ (n + 1)).coeff (n + 1) = 1 := by
      simpa [leadingCoeff, hdeg] using hmonic.leadingCoeff
    rw [ih, hlead]
    push_cast
    ring

private lemma irreducible_X_pow_sub_C_charP {F : Type} [Field F] (q : ℕ) [CharP F q]
    (hq : Nat.Prime q) (a : F) (ha : ∀ b : F, b ^ q ≠ a) :
    Irreducible (X ^ q - C a : F[X]) := by
  set f : F[X] := X ^ q - C a
  have hqpos : 0 < q := hq.pos
  have hf_deg : f.natDegree = q := natDegree_X_pow_sub_C
  have hf_ne0 : f ≠ 0 := X_pow_sub_C_ne_zero hqpos a
  have hf_not_unit : ¬ IsUnit f := by
    rw [Polynomial.isUnit_iff]
    rintro ⟨c, _, hc⟩
    have : f.natDegree = 0 := by rw [← hc, natDegree_C]
    have := hq.one_lt
    omega
  refine ⟨hf_not_unit, ?_⟩
  intro g h hgh
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hg_nu, hh_nu⟩
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hf_ne0 hgh
  have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; exact hf_ne0 hgh
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hg_nu hg0
    apply hg_nu
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hg0))
  have hh_pos : 0 < h.natDegree := by
    by_contra h0
    have hdeg0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hh_nu hh0
    apply hh_nu
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hh0))
  have hsum : g.natDegree + h.natDegree = q := by
    rw [← hf_deg, hgh, natDegree_mul hg0 hh0]
  have hg_lt : g.natDegree < q := by omega
  let L := AlgebraicClosure F
  haveI : CharP L q := charP_of_injective_algebraMap (algebraMap F L).injective q
  have hfL_deg : (f.map (algebraMap F L)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap F L).injective, degree_X_pow_sub_C hqpos]
    exact_mod_cast hqpos.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map (algebraMap F L)) hfL_deg
  have hα_pow : α ^ q = algebraMap F L a := by
    have h1 : eval α (X ^ q - C (algebraMap F L a)) = 0 := by
      simpa [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hα
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h1
    exact h1
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  haveI : ExpChar L q := ExpChar.prime hq
  haveI : ExpChar L[X] q := expChar_of_injective_ringHom Polynomial.C_injective q
  have hfL_eq : f.map (algebraMap F L) = (X - C α) ^ q := by
    rw [sub_pow_expChar, ← C_pow, hα_pow]
    simp [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hdvd : g.map (algebraMap F L) ∣ (X - C α) ^ q := by
    rw [← hfL_eq, hgh, Polynomial.map_mul]
    exact dvd_mul_right _ _
  have hprime : Prime (X - C α : L[X]) := (Polynomial.irreducible_X_sub_C α).prime
  obtain ⟨d, hd_le, hassoc⟩ := (dvd_prime_pow hprime q).mp hdvd
  rcases hassoc.symm with ⟨u, hu⟩
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc0 : c ≠ 0 := isUnit_iff_ne_zero.mp hc_unit
  have hgL_eq : g.map (algebraMap F L) = C c * (X - C α) ^ d := by
    rw [← hu, ← hc_eq, mul_comm]
  have hd_eq : d = g.natDegree := by
    have h1 := congrArg Polynomial.natDegree hgL_eq
    rw [natDegree_map_eq_of_injective (algebraMap F L).injective,
        natDegree_C_mul hc0, natDegree_pow, natDegree_X_sub_C, mul_one] at h1
    exact h1.symm
  subst hd_eq
  have hc_lead : c = algebraMap F L g.leadingCoeff := by
    have h1 := congrArg Polynomial.leadingCoeff hgL_eq
    rw [leadingCoeff, natDegree_map_eq_of_injective (algebraMap F L).injective, coeff_map,
        leadingCoeff_mul, leadingCoeff_C, ((monic_X_sub_C α).pow _).leadingCoeff, mul_one] at h1
    exact h1.symm
  obtain ⟨m, hm⟩ : ∃ m, g.natDegree = m + 1 := Nat.exists_eq_succ_of_ne_zero hg_pos.ne'
  have hcoeff := congrArg (fun p : L[X] => p.coeff m) hgL_eq
  dsimp only at hcoeff
  rw [coeff_map, coeff_C_mul, hm, coeff_X_sub_C_pow_pred α m, hc_lead] at hcoeff
  have hd_ne0 : ((m + 1 : ℕ) : F) ≠ 0 := by
    intro hzero
    rw [CharP.cast_eq_zero_iff F q (m + 1)] at hzero
    have hle := Nat.le_of_dvd (Nat.succ_pos m) hzero
    omega
  have hg_lead_ne0 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  let b : F := -(g.coeff m) / (g.leadingCoeff * ((m + 1 : ℕ) : F))
  have hb : algebraMap F L b = α := by
    have hdenom : algebraMap F L (g.leadingCoeff * ((m + 1 : ℕ) : F)) ≠ 0 := by
      rw [map_ne_zero_iff _ (algebraMap F L).injective]
      exact mul_ne_zero hg_lead_ne0 hd_ne0
    rw [map_div₀, map_neg, hcoeff, map_mul, map_natCast]
    have hdenom' : algebraMap F L g.leadingCoeff * ((m + 1 : ℕ) : L) ≠ 0 := by
      simpa [map_mul, map_natCast] using hdenom
    have : -(algebraMap F L g.leadingCoeff * (-((m + 1 : ℕ) : L) * α)) =
        algebraMap F L g.leadingCoeff * ((m + 1 : ℕ) : L) * α := by ring
    rw [this, mul_div_cancel_left₀ _ hdenom']
  have hba : b ^ q = a := by
    apply (algebraMap F L).injective
    rw [map_pow, hb, hα_pow]
  exact ha b hba

end

/-- Let $p$ be a prime integer. Suppose that the degree of every finite extension of a field $F$
 is divisible by $p$. Prove that the degree of every finite extension of $F$ is a power of $p$. -/
theorem exists_finrank_eq_pow_of_dvd_finrank {F : Type} [Field F] (p : ℕ) [Fact (Nat.Prime p)]
    (h : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
    Module.finrank F E ≠ 1 → p ∣ Module.finrank F E)
    (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] :
    ∃ k, Module.finrank F E = p ^ k := by
  open Polynomial in
  let K := separableClosure F E
  haveI : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  haveI : Algebra.IsSeparable F K := inferInstance
  haveI : IsPurelyInseparable K E := inferInstance
  obtain ⟨k1, hk1⟩ := separable_finrank_pow (F := F) (K := K) p h
  have hmul : Module.finrank F K * Module.finrank K E = Module.finrank F E :=
    Module.finrank_mul_finrank F K E
  by_cases hKE : Module.finrank K E = 1
  · refine ⟨k1, ?_⟩
    rw [← hmul, hk1, hKE, mul_one]
  · have hnotperf : ¬ PerfectField F := by
      intro hperf
      haveI : Algebra.IsSeparable F E := ⟨fun x =>
        PerfectField.separable_iff_squarefree.mpr
          (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).squarefree⟩
      have h1 : Field.finInsepDegree F E = 1 := Algebra.IsSeparable.finInsepDegree_eq F E
      exact hKE h1
    obtain ⟨q, hq_exp⟩ := ExpChar.exists F
    cases hq_exp with
    | zero =>
      haveI : CharZero F := charZero_of_expChar_one' F
      exact (hnotperf inferInstance).elim
    | prime hq_prime =>
      haveI : ExpChar F q := ExpChar.prime hq_prime
      have hnot_surj : ¬ Function.Surjective (frobenius F q) := by
        intro hsurj
        haveI : PerfectRing F q := PerfectRing.ofSurjective F q hsurj
        haveI : PerfectField F := PerfectRing.toPerfectField F q
        exact hnotperf inferInstance
      obtain ⟨a, ha⟩ : ∃ a : F, ∀ b : F, b ^ q ≠ a := by
        simp only [Function.Surjective, frobenius_def, not_forall, not_exists] at hnot_surj
        exact hnot_surj
      have hirr : Irreducible (X ^ q - C a : F[X]) :=
        irreducible_X_pow_sub_C_charP q hq_prime a ha
      let L := AlgebraicClosure F
      have hfL_deg : ((X ^ q - C a : F[X]).map (algebraMap F L)).degree ≠ 0 := by
        rw [degree_map_eq_of_injective (algebraMap F L).injective, degree_X_pow_sub_C hq_prime.pos]
        exact_mod_cast hq_prime.pos.ne'
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root ((X ^ q - C a : F[X]).map (algebraMap F L)) hfL_deg
      have hmp : minpoly F α = X ^ q - C a := by
        apply (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C a hq_prime.ne_zero)).symm
        rw [aeval_def, ← eval_map]
        exact hα
      let E' := IntermediateField.adjoin F ({α} : Set L)
      have hE'int : IsIntegral F α :=
        ⟨X ^ q - C a, monic_X_pow_sub_C a hq_prime.ne_zero, by rw [← eval_map]; exact hα⟩
      haveI : FiniteDimensional F E' := IntermediateField.adjoin.finiteDimensional hE'int
      have hE'deg : Module.finrank F E' = q := by
        rw [IntermediateField.adjoin.finrank hE'int, hmp, natDegree_X_pow_sub_C]
      have hdvd_q : p ∣ q := by
        have hne1 : Module.finrank F E' ≠ 1 := by rw [hE'deg]; exact hq_prime.ne_one
        have := h E' hne1
        rwa [hE'deg] at this
      have hqp : q = p := ((Nat.prime_dvd_prime_iff_eq Fact.out hq_prime).mp hdvd_q).symm
      subst hqp
      haveI : ExpChar K q := expChar_of_injective_algebraMap (algebraMap F K).injective q
      obtain ⟨k2, hk2⟩ := purelyInseparable_finrank_pow q (Module.finrank K E) K E rfl
      refine ⟨k1 + k2, ?_⟩
      rw [← hmul, hk1, hk2, pow_add]
