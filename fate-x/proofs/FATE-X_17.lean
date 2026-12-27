import Mathlib

private lemma sqrt_two_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

section AbstractExtension

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private lemma exists_ratFunc_intermediateField (x : E) :
    ∃ L : IntermediateField K E, x ∈ L ∧
      ∀ z ∈ L, ∃ p q : Polynomial K,
        Polynomial.aeval x q ≠ 0 ∧ z = Polynomial.aeval x p / Polynomial.aeval x q := by
  let ev : Polynomial K →+* E := (Polynomial.aeval x).toRingHom
  refine ⟨{
      carrier := {z : E | ∃ p q : Polynomial K, ev q ≠ 0 ∧ z = ev p / ev q}
      zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, map_one, zero_div]⟩
      one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + q₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : ev p = 0
        · refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
          rw [hp, zero_div, inv_zero, map_zero, map_one, zero_div]
        · exact ⟨q, p, hp, by rw [inv_div]⟩
      algebraMap_mem' := fun a =>
        ⟨Polynomial.C a, 1, by rw [map_one]; exact one_ne_zero, by
          change algebraMap K E a = Polynomial.aeval x (Polynomial.C a) / Polynomial.aeval x 1
          rw [Polynomial.aeval_C, map_one, div_one]⟩ }, ?_, fun _ hz => hz⟩
  refine ⟨Polynomial.X, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
  change x = Polynomial.aeval x Polynomial.X / Polynomial.aeval x 1
  rw [Polynomial.aeval_X, map_one, div_one]

private lemma algebraic_over_K
    (α : E) (hα2 : α ^ 2 = 2) (h_nmem : α ∉ Set.range (algebraMap K E))
    (h : ∀ (L : IntermediateField K E), α ∉ L → L = ⊥)
    (x : E) : IsAlgebraic K x := by
  by_contra htrans
  obtain ⟨L, hxL, hLmem⟩ := exists_ratFunc_intermediateField (K := K) x
  have hxK : x ∉ (⊥ : IntermediateField K E) := by
    intro hxK
    rw [IntermediateField.mem_bot] at hxK
    obtain ⟨a, rfl⟩ := hxK
    apply htrans
    refine ⟨Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro hzero
      have hdeg := congr_arg Polynomial.natDegree hzero
      simp [Polynomial.natDegree_X_sub_C] at hdeg
    · simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_self]
  have hL_ne_bot : L ≠ ⊥ := fun heq => hxK (heq ▸ hxL)
  have hαL : α ∈ L := by
    by_contra hnot
    exact hL_ne_bot (h L hnot)
  obtain ⟨p, q, hq_eval, heq⟩ := hLmem α hαL
  let r : Polynomial K := p ^ 2 - Polynomial.C (2 : K) * q ^ 2
  have hr_eval : Polynomial.aeval x r = 0 := by
    simp only [r, map_sub, map_pow, map_mul, Polynomial.aeval_C]
    have hsq : (Polynomial.aeval x p / Polynomial.aeval x q) ^ 2 = 2 := by
      rw [← heq, hα2]
    have hsq' : (Polynomial.aeval x p) ^ 2 = 2 * (Polynomial.aeval x q) ^ 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hq_eval)] at hsq
      exact hsq
    have h2 : (algebraMap K E) (2 : K) = (2 : E) := map_ofNat (algebraMap K E) 2
    rw [h2, hsq', sub_self]
  have hr0 : r = 0 := by
    by_contra hr_ne
    exact htrans ⟨r, hr_ne, hr_eval⟩
  have hpq : p ^ 2 = Polynomial.C (2 : K) * q ^ 2 := sub_eq_zero.mp hr0
  have hq0 : q ≠ 0 := fun h0 => hq_eval (by simp [h0])
  have hlead := congr_arg Polynomial.leadingCoeff hpq
  rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_pow] at hlead
  have hql : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  let c : K := p.leadingCoeff / q.leadingCoeff
  have hc2 : c ^ 2 = 2 := by
    dsimp [c]
    rw [div_pow, hlead, mul_div_cancel_right₀ (2 : K) (pow_ne_zero 2 hql)]
  have hc2E : (algebraMap K E c) ^ 2 = α ^ 2 := by
    rw [hα2, ← map_pow, hc2, map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc2E with hc_pos | hc_neg
  · exact h_nmem ⟨c, hc_pos⟩
  · exact h_nmem ⟨-c, by rw [map_neg, hc_neg, neg_neg]⟩

private lemma eq_two_pow_of_prime_dvd_eq_two :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ m : ℕ, n = 2 ^ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hprime
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · have hp : n.minFac.Prime := Nat.minFac_prime h1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have h2 : n.minFac = 2 := hprime n.minFac hp hdvd
      have h2dvd : 2 ∣ n := h2 ▸ hdvd
      obtain ⟨k, rfl⟩ := h2dvd
      have hk_pos : 0 < k := by omega
      have hk_lt : k < 2 * k := by omega
      obtain ⟨m, hm⟩ :=
        ih k hk_lt hk_pos (fun p hp hpk => hprime p hp (dvd_mul_of_dvd_right hpk 2))
      exact ⟨m + 1, by rw [hm, pow_succ']⟩

private lemma cyclic_subgroup_eq_of_card_eq
    {G : Type*} [Group G] [Fintype G] (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (H₁ H₂ : Subgroup G) [Fintype H₁] [Fintype H₂]
    (hcard : Fintype.card H₁ = Fintype.card H₂) :
    H₁ = H₂ := by
  classical
  have hchar : ∀ (H : Subgroup G) [Fintype H],
      H = Subgroup.zpowers (σ ^ (Fintype.card G / Fintype.card H)) := by
    intro H _
    let n := Fintype.card G
    let d := Fintype.card H
    let q := n / d
    have hord : orderOf σ = n :=
      (orderOf_eq_card_of_forall_mem_zpowers hgen).trans Nat.card_eq_fintype_card
    have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
    have hd_dvd : d ∣ n := by
      simpa [d, n, Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
    have hmul : d * q = n := Nat.mul_div_cancel' hd_dvd
    have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
    have hq_pos : 0 < q := by nlinarith
    have hq_dvd : q ∣ orderOf σ := ⟨d, by rw [hord, ← hmul, mul_comm]⟩
    have hle : H ≤ Subgroup.zpowers (σ ^ q) := by
      intro x hx
      obtain ⟨k, rfl⟩ := hgen x
      have hxpow : (⟨σ ^ k, hx⟩ : H) ^ d = 1 := pow_card_eq_one
      have hpow : (σ ^ k) ^ d = 1 := by
        simpa using congr_arg Subtype.val hxpow
      have hzpow : σ ^ (k * (d : ℤ)) = 1 := by
        rw [zpow_mul, zpow_natCast, hpow]
      have hdvd_z : (orderOf σ : ℤ) ∣ k * (d : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hzpow
      have hqd_z : (q : ℤ) * (d : ℤ) ∣ k * (d : ℤ) := by
        have hord_z : (orderOf σ : ℤ) = (q : ℤ) * (d : ℤ) := by
          rw [hord, ← hmul, mul_comm]
          push_cast
          rfl
        rwa [← hord_z]
      have hq_dvd_k : (q : ℤ) ∣ k :=
        Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr hd_pos.ne') hqd_z
      obtain ⟨r, rfl⟩ := hq_dvd_k
      refine ⟨r, ?_⟩
      dsimp only
      rw [← zpow_natCast, ← zpow_mul]
    have hcard_z : Fintype.card (Subgroup.zpowers (σ ^ q)) = d := by
      rw [Fintype.card_zpowers, orderOf_pow_of_dvd hq_pos.ne' hq_dvd, hord]
      exact Nat.div_eq_of_eq_mul_left hq_pos hmul.symm
    have hbij : Function.Bijective (Set.inclusion hle) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Set.inclusion_injective hle, hcard_z.symm⟩
    ext x
    refine ⟨fun hx => hle hx, fun hx => ?_⟩
    obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
    have hyx' : y = x := congr_arg Subtype.val hyx
    exact hyx' ▸ hy
  rw [hchar H₁, hchar H₂, hcard]

private lemma galois_cyclic_and_two_pow
    [CharZero K]
    (α : E) (hα2 : α ^ 2 = 2) (h_nmem : α ∉ Set.range (algebraMap K E))
    (h : ∀ (L : IntermediateField K E), α ∉ L → L = ⊥)
    (M : IntermediateField K E) [FiniteDimensional K M] [IsGalois K M]
    (hαM : α ∈ M) :
    ∃ σ : M ≃ₐ[K] M,
      (∀ g : M ≃ₐ[K] M, g ∈ Subgroup.zpowers σ) ∧
      ∃ m : ℕ, Fintype.card (M ≃ₐ[K] M) = 2 ^ m := by
  classical
  let αM : M := ⟨α, hαM⟩
  have hα_sq : αM ^ 2 = 2 := by
    apply Subtype.ext
    simpa [αM] using hα2
  have h2M_ne : (2 : M) ≠ 0 := by
    intro h0
    have : algebraMap K M (2 : K) = 0 := by rwa [map_ofNat]
    exact two_ne_zero ((algebraMap K M).injective (by rw [this, map_zero]))
  have hα_ne0 : αM ≠ 0 := by
    intro h0
    have h2 : (2 : M) = 0 := by rw [← hα_sq, h0]; simp
    exact h2M_ne h2
  let H₀ : Subgroup (M ≃ₐ[K] M) :=
    { carrier := {g | g αM = αM}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by change a (b αM) = αM; rw [hb, ha]
      inv_mem' := fun {a} ha => by
        show a.symm αM = αM
        exact (AlgEquiv.symm_apply_eq a).mpr ha.symm }
  have hH₀_ne_top : H₀ ≠ ⊤ := by
    intro htop
    have hfix : αM ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[K] M)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g _
      have hg : g ∈ H₀ := htop ▸ Subgroup.mem_top g
      exact hg
    have hbot : IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[K] M)) = ⊥ := by
      have htop_eq : (⊤ : Subgroup (M ≃ₐ[K] M)) =
          IntermediateField.fixingSubgroup (⊥ : IntermediateField K M) := by
        ext g
        simp only [Subgroup.mem_top, true_iff, IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        rw [IntermediateField.mem_bot] at hx
        obtain ⟨c, rfl⟩ := hx
        exact g.commutes c
      rw [htop_eq]
      exact IsGalois.fixedField_fixingSubgroup ⊥
    rw [hbot, IntermediateField.mem_bot] at hfix
    obtain ⟨c, hc⟩ := hfix
    have hval : algebraMap K E c = α := congr_arg Subtype.val hc
    exact h_nmem ⟨c, hval⟩
  have hsub_H₀ : ∀ H : Subgroup (M ≃ₐ[K] M), H < ⊤ → H ≤ H₀ := by
    intro H hH_lt
    let F : IntermediateField K M := IntermediateField.fixedField H
    let L : IntermediateField K E := F.map M.val
    have hL_ne_bot : L ≠ ⊥ := by
      intro hL_bot
      have hF_bot : F = ⊥ := by
        apply le_antisymm _ bot_le
        intro x hx
        have hxL : (x : E) ∈ L := ⟨x, hx, rfl⟩
        rw [hL_bot, IntermediateField.mem_bot] at hxL
        obtain ⟨c, hc⟩ := hxL
        rw [IntermediateField.mem_bot]
        exact ⟨c, Subtype.ext hc⟩
      have hH_top : H = ⊤ := by
        rw [← IntermediateField.fixingSubgroup_fixedField H]
        change F.fixingSubgroup = ⊤
        rw [hF_bot]
        ext g
        simp only [Subgroup.mem_top, iff_true, IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        rw [IntermediateField.mem_bot] at hx
        obtain ⟨c, rfl⟩ := hx
        exact g.commutes c
      exact hH_lt.ne hH_top
    have hαL : α ∈ L := by
      by_contra hnot
      exact hL_ne_bot (h L hnot)
    obtain ⟨y, hyF, hy_eq⟩ := hαL
    have hyα : y = αM := Subtype.ext hy_eq
    rw [hyα] at hyF
    intro g hg
    exact (IntermediateField.mem_fixedField_iff H αM).mp hyF g hg
  have hex : ∃ σ : M ≃ₐ[K] M, σ ∉ H₀ := by
    by_contra hall
    push_neg at hall
    apply hH₀_ne_top
    ext g
    simp [hall g]
  obtain ⟨σ, hσ⟩ := hex
  have hgen : ∀ g : M ≃ₐ[K] M, g ∈ Subgroup.zpowers σ := by
    have htop : Subgroup.zpowers σ = ⊤ := by
      by_contra hne
      have hle : Subgroup.zpowers σ ≤ H₀ := hsub_H₀ _ (lt_top_iff_ne_top.mpr hne)
      exact hσ (hle (Subgroup.mem_zpowers σ))
    intro g
    rw [htop]
    trivial
  have hσ_neg : σ αM = -αM := by
    have hsq : (σ αM) ^ 2 = αM ^ 2 := by
      rw [← map_pow, hα_sq, map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact absurd hpos hσ
    · exact hneg
  have hσ_pow : ∀ k : ℕ, (σ ^ k) αM = (-1 : M) ^ k * αM := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (σ ^ (k + 1)) αM = σ ((σ ^ k) αM) := by rw [pow_succ', AlgEquiv.mul_apply]
        _ = σ ((-1 : M) ^ k * αM) := by rw [ih]
        _ = (-1 : M) ^ k * σ αM := by rw [map_mul, map_pow, map_neg, map_one]
        _ = (-1 : M) ^ k * (-αM) := by rw [hσ_neg]
        _ = -((-1 : M) ^ k * αM) := by rw [mul_neg]
        _ = (-1 : M) ^ (k + 1) * αM := by rw [pow_succ', neg_one_mul, neg_mul]
  have hprime_eq_two : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (M ≃ₐ[K] M) → p = 2 := by
    intro p hp hdvd
    by_contra hp2
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hord : orderOf σ = Fintype.card (M ≃ₐ[K] M) :=
      (orderOf_eq_card_of_forall_mem_zpowers hgen).trans Nat.card_eq_fintype_card
    have hord_pow : orderOf (σ ^ p) = orderOf σ / p :=
      orderOf_pow_of_dvd hp.ne_zero (hord.symm ▸ hdvd)
    have hlt_card : Fintype.card (Subgroup.zpowers (σ ^ p)) < Fintype.card (M ≃ₐ[K] M) := by
      rw [Fintype.card_zpowers, hord_pow, hord]
      exact Nat.div_lt_self Fintype.card_pos hp.one_lt
    have hne_top : Subgroup.zpowers (σ ^ p) ≠ ⊤ := by
      intro htop
      have hcard_top : Nat.card (Subgroup.zpowers (σ ^ p)) = Nat.card (M ≃ₐ[K] M) := by
        rw [htop]
        exact Nat.card_congr Subgroup.topEquiv.toEquiv
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_top
      omega
    have hmem_H₀ : σ ^ p ∈ H₀ :=
      (hsub_H₀ _ (lt_top_iff_ne_top.mpr hne_top)) (Subgroup.mem_zpowers (σ ^ p))
    have heq1 : (σ ^ p) αM = αM := hmem_H₀
    have heq2 : (σ ^ p) αM = -αM := by
      rw [hσ_pow p, hodd.neg_one_pow, neg_one_mul]
    have h2α : (2 : M) * αM = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr (heq1.symm.trans heq2)
    exact (mul_eq_zero.mp h2α).elim h2M_ne hα_ne0
  obtain ⟨m, hm⟩ := eq_two_pow_of_prime_dvd_eq_two _ Fintype.card_pos hprime_eq_two
  exact ⟨σ, hgen, m, hm⟩

private lemma unique_intermediateField_of_finrank
    [CharZero K] [IsAlgClosed E]
    (α : E) (hα2 : α ^ 2 = 2) (h_nmem : α ∉ Set.range (algebraMap K E))
    (h : ∀ (L : IntermediateField K E), α ∉ L → L = ⊥)
    (L₁ L₂ : IntermediateField K E) [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    (hfin : Module.finrank K L₁ = Module.finrank K L₂) :
    L₁ = L₂ := by
  classical
  haveI : Algebra.IsAlgebraic K E := ⟨algebraic_over_K α hα2 h_nmem h⟩
  haveI : Normal K E :=
    { toIsAlgebraic := inferInstance
      splits' := fun x => IsAlgClosed.splits_codomain (minpoly K x) }
  have hα_int : IsIntegral K α :=
    isAlgebraic_iff_isIntegral.mp (algebraic_over_K α hα2 h_nmem h α)
  let Kα : IntermediateField K E := IntermediateField.adjoin K {α}
  haveI : FiniteDimensional K Kα := IntermediateField.adjoin.finiteDimensional hα_int
  haveI : FiniteDimensional K ↥(L₁ ⊔ L₂) := IntermediateField.finiteDimensional_sup L₁ L₂
  let F0 : IntermediateField K E := (L₁ ⊔ L₂) ⊔ Kα
  haveI : FiniteDimensional K F0 := IntermediateField.finiteDimensional_sup (L₁ ⊔ L₂) Kα
  let M : IntermediateField K E := normalClosure K F0 E
  haveI : FiniteDimensional K M := normalClosure.is_finiteDimensional K F0 E
  haveI : Normal K M := normalClosure.normal K F0 E
  haveI : Algebra.IsSeparable K M := Algebra.IsSeparable.of_integral K M
  haveI : IsGalois K M := ⟨⟩
  have hFM : F0 ≤ M := IntermediateField.le_normalClosure F0
  have hL₁M : L₁ ≤ M := (le_sup_left.trans le_sup_left).trans hFM
  have hL₂M : L₂ ≤ M := (le_sup_right.trans le_sup_left).trans hFM
  have hαM : α ∈ M :=
    (le_sup_right.trans hFM) (IntermediateField.subset_adjoin K _ rfl)
  let L₁' : IntermediateField K M := IntermediateField.restrict hL₁M
  let L₂' : IntermediateField K M := IntermediateField.restrict hL₂M
  let e₁ : ↥L₁ ≃ₐ[K] ↥L₁' := IntermediateField.restrict_algEquiv hL₁M
  let e₂ : ↥L₂ ≃ₐ[K] ↥L₂' := IntermediateField.restrict_algEquiv hL₂M
  haveI : FiniteDimensional K ↥L₁' := LinearEquiv.finiteDimensional e₁.toLinearEquiv
  haveI : FiniteDimensional K ↥L₂' := LinearEquiv.finiteDimensional e₂.toLinearEquiv
  have hfin' : Module.finrank K ↥L₁' = Module.finrank K ↥L₂' := by
    rw [← LinearEquiv.finrank_eq e₁.toLinearEquiv, ← LinearEquiv.finrank_eq e₂.toLinearEquiv, hfin]
  have hmul₁ := Module.finrank_mul_finrank K ↥L₁' ↥M
  have hmul₂ := Module.finrank_mul_finrank K ↥L₂' ↥M
  have hpos : 0 < Module.finrank K ↥L₁' := Module.finrank_pos
  have htop_eq : Module.finrank ↥L₁' ↥M = Module.finrank ↥L₂' ↥M :=
    Nat.eq_of_mul_eq_mul_left hpos (by rw [hmul₁, hfin', hmul₂])
  have hcard_fix :
      Fintype.card (IntermediateField.fixingSubgroup L₁') =
      Fintype.card (IntermediateField.fixingSubgroup L₂') := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank L₁',
      IsGalois.card_fixingSubgroup_eq_finrank L₂', htop_eq]
  obtain ⟨σ, hgen, _, _⟩ := galois_cyclic_and_two_pow α hα2 h_nmem h M hαM
  have hfix_eq : IntermediateField.fixingSubgroup L₁' = IntermediateField.fixingSubgroup L₂' :=
    cyclic_subgroup_eq_of_card_eq σ hgen _ _ hcard_fix
  have hL'_eq : L₁' = L₂' := by
    rw [← IsGalois.fixedField_fixingSubgroup L₁', ← IsGalois.fixedField_fixingSubgroup L₂', hfix_eq]
  rw [← IntermediateField.lift_restrict hL₁M, ← IntermediateField.lift_restrict hL₂M]
  exact congr_arg IntermediateField.lift hL'_eq

private lemma rank_le_aleph0_abs
    [CharZero K] [IsAlgClosed E]
    (α : E) (hα2 : α ^ 2 = 2) (h_nmem : α ∉ Set.range (algebraMap K E))
    (h : ∀ (L : IntermediateField K E), α ∉ L → L = ⊥) :
    Module.rank K E ≤ Cardinal.aleph0 := by
  classical
  let P : ℕ → Prop := fun d =>
    ∃ L : IntermediateField K E, FiniteDimensional K L ∧ Module.finrank K L = d
  let S : ℕ → Set E := fun d =>
    if hd : P d then
      let L := Classical.choose hd
      haveI : FiniteDimensional K L := (Classical.choose_spec hd).1
      Set.range (fun i : Fin (Module.finrank K L) => ((Module.finBasis K L i : L) : E))
    else ∅
  have hS_cnt : ∀ d : ℕ, (S d).Countable := by
    intro d
    dsimp [S]
    split_ifs with hd
    · exact Set.countable_range _
    · exact Set.countable_empty
  let B : Set E := ⋃ d : ℕ, S d
  have hB_cnt : B.Countable := Set.countable_iUnion hS_cnt
  have hspan : Submodule.span K B = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_int : IsIntegral K x :=
      isAlgebraic_iff_isIntegral.mp (algebraic_over_K α hα2 h_nmem h x)
    let L : IntermediateField K E := IntermediateField.adjoin K {x}
    haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hx_int
    let d := Module.finrank K L
    have hd : P d := ⟨L, inferInstance, rfl⟩
    let L₀ := Classical.choose hd
    haveI hL₀_fd : FiniteDimensional K L₀ := (Classical.choose_spec hd).1
    have hL₀_fin : Module.finrank K L₀ = d := (Classical.choose_spec hd).2
    have hL_eq : L₀ = L :=
      unique_intermediateField_of_finrank α hα2 h_nmem h L₀ L hL₀_fin
    have hxL₀ : x ∈ L₀ := by
      rw [hL_eq]
      exact IntermediateField.subset_adjoin K _ rfl
    have hSd : S d = Set.range (fun i : Fin (Module.finrank K L₀) =>
        ((Module.finBasis K L₀ i : L₀) : E)) := by
      dsimp [S]
      rw [dif_pos hd]
    let b := Module.finBasis K L₀
    have hrepr : (⟨x, hxL₀⟩ : L₀) = ∑ i, b.repr ⟨x, hxL₀⟩ i • b i := (b.sum_repr ⟨x, hxL₀⟩).symm
    have hx_sum : x = ∑ i, b.repr ⟨x, hxL₀⟩ i • ((b i : L₀) : E) := by
      have := congr_arg Subtype.val hrepr
      simpa using this
    rw [hx_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    apply Submodule.subset_span
    refine Set.mem_iUnion.mpr ⟨d, ?_⟩
    rw [hSd]
    exact ⟨i, rfl⟩
  calc
    Module.rank K E = Module.rank K (⊤ : Submodule K E) := (rank_top K E).symm
    _ = Module.rank K (Submodule.span K B) := by rw [hspan]
    _ ≤ Cardinal.mk B := rank_span_le B
    _ ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt

private lemma span_one_and_elem_eq_top
    (F : Type*) [Field F] [Algebra F E] (hF : Module.finrank F E = 2)
    (β : E) (hβ : β ∉ Set.range (algebraMap F E)) :
    ∀ z : E, ∃ u v : F, z = algebraMap F E u + algebraMap F E v * β := by
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hF]; norm_num)
  have hli : LinearIndependent F ![(1 : E), β] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Algebra.smul_def, mul_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1E : algebraMap F E (g 1) ≠ 0 :=
        fun h0 => h1 ((algebraMap F E).injective (by rw [h0, map_zero]))
      have hβ_eq : algebraMap F E (-(g 0) / g 1) = β := by
        rw [map_div₀, map_neg, div_eq_iff h1E]
        linear_combination -hg
      exact hβ ⟨-(g 0) / g 1, hβ_eq⟩
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hg
      exact (algebraMap F E).injective (by rw [hg, map_zero])
    fin_cases i
    · exact hg0
    · exact hg1
  let S : Submodule F E := Submodule.span F (Set.range ![(1 : E), β])
  have hS_fin : Module.finrank F S = 2 := by
    rw [finrank_span_eq_card hli]
    simp
  have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq (hS_fin.trans hF.symm)
  intro z
  have hzS : z ∈ S := by rw [hS_top]; trivial
  have hrange : Set.range ![(1 : E), β] = {(1 : E), β} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [show S = Submodule.span F {(1 : E), β} by rw [← hrange]] at hzS
  rw [Submodule.mem_span_pair] at hzS
  obtain ⟨u, v, huv⟩ := hzS
  refine ⟨u, v, ?_⟩
  rw [Algebra.smul_def, mul_one, Algebra.smul_def] at huv
  exact huv.symm

private lemma not_mem_I_of_finrank_two
    [CharZero E] [IsAlgClosed E]
    (F : Type*) [Field F] [Algebra F E] (hF : Module.finrank F E = 2)
    (i : E) (hi2 : i ^ 2 = -1) :
    i ∉ Set.range (algebraMap F E) := by
  rintro ⟨iF, hiF⟩
  have hnot_surj : ¬ Function.Surjective (algebraMap F E) := by
    intro hsurj
    let e : F ≃ₐ[F] E := AlgEquiv.ofBijective (Algebra.ofId F E)
      ⟨(algebraMap F E).injective, hsurj⟩
    have h1 : Module.finrank F E = 1 := by
      rw [← LinearEquiv.finrank_eq e.toLinearEquiv, Module.finrank_self]
    omega
  obtain ⟨a, ha⟩ : ∃ a : E, a ∉ Set.range (algebraMap F E) := by
    by_contra hall
    push_neg at hall
    exact hnot_surj hall
  obtain ⟨c, d, ha_sq⟩ := span_one_and_elem_eq_top F hF a ha (a ^ 2)
  let β : E := a - algebraMap F E (d / 2)
  have hβ : β ∉ Set.range (algebraMap F E) := by
    rintro ⟨b, hb⟩
    apply ha
    refine ⟨b + d / 2, ?_⟩
    rw [map_add, hb]
    dsimp [β]
    ring
  let eF : F := c + d ^ 2 / 4
  have he : algebraMap F E eF = β ^ 2 := by
    have hd2 : algebraMap F E (d / 2) = algebraMap F E d / 2 := by
      rw [map_div₀, map_ofNat]
    have hd4 : algebraMap F E (d ^ 2 / 4) = algebraMap F E d ^ 2 / 4 := by
      rw [map_div₀, map_pow, map_ofNat]
    dsimp [eF, β]
    rw [map_add, hd4, hd2]
    linear_combination -ha_sq
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq β (by norm_num : 0 < 2)
  obtain ⟨u, v, hγ_eq⟩ := span_one_and_elem_eq_top F hF β hβ γ
  have hβ_eq : β = (algebraMap F E u ^ 2 + algebraMap F E v ^ 2 * algebraMap F E eF) +
      (2 * algebraMap F E u * algebraMap F E v) * β := by
    calc
      β = γ ^ 2 := hγ.symm
      _ = (algebraMap F E u + algebraMap F E v * β) ^ 2 := by rw [hγ_eq]
      _ = (algebraMap F E u ^ 2 + algebraMap F E v ^ 2 * β ^ 2) +
            (2 * algebraMap F E u * algebraMap F E v) * β := by ring
      _ = (algebraMap F E u ^ 2 + algebraMap F E v ^ 2 * algebraMap F E eF) +
            (2 * algebraMap F E u * algebraMap F E v) * β := by rw [he]
  have h2uv : (2 : E) * algebraMap F E u * algebraMap F E v = 1 := by
    by_contra hne
    have hcoeff_ne : (2 : E) * algebraMap F E u * algebraMap F E v - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hβ_sol : algebraMap F E (-(u ^ 2 + v ^ 2 * eF) / (2 * u * v - 1)) = β := by
      rw [map_div₀, map_neg, map_add, map_pow, map_mul, map_pow, map_sub, map_mul, map_mul,
        map_ofNat, map_one, div_eq_iff hcoeff_ne]
      linear_combination hβ_eq
    exact hβ ⟨-(u ^ 2 + v ^ 2 * eF) / (2 * u * v - 1), hβ_sol⟩
  have huv0 : algebraMap F E u ^ 2 + algebraMap F E v ^ 2 * algebraMap F E eF = 0 := by
    linear_combination -hβ_eq - β * h2uv
  have hv_ne : algebraMap F E v ≠ 0 := by
    intro hv0
    rw [hv0, mul_zero] at h2uv
    exact zero_ne_one h2uv
  let wF : F := u / (iF * v)
  have hw_sq : algebraMap F E wF ^ 2 = β ^ 2 := by
    dsimp [wF]
    rw [map_div₀, map_mul, hiF, div_pow, mul_pow, hi2]
    have hI_ne : (-1 : E) * algebraMap F E v ^ 2 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 hv_ne)
    rw [div_eq_iff hI_ne]
    rw [he] at huv0
    linear_combination huv0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with hpos | hneg
  · exact hβ ⟨wF, hpos⟩
  · exact hβ ⟨-wF, by rw [map_neg, hneg, neg_neg]⟩

private lemma rank_ge_aleph0_abs
    [CharZero K] [CharZero E] [IsAlgClosed E]
    (α : E) (hα2 : α ^ 2 = 2) (h_nmem : α ∉ Set.range (algebraMap K E))
    (h : ∀ (L : IntermediateField K E), α ∉ L → L = ⊥) :
    Cardinal.aleph0 ≤ Module.rank K E := by
  classical
  by_contra hlt
  push_neg at hlt
  haveI : Module.Finite K E := Module.rank_lt_aleph0_iff.mp hlt
  haveI : Algebra.IsAlgebraic K E := ⟨algebraic_over_K α hα2 h_nmem h⟩
  haveI : Normal K E :=
    { toIsAlgebraic := inferInstance
      splits' := fun x => IsAlgClosed.splits_codomain (minpoly K x) }
  haveI : Algebra.IsSeparable K E := Algebra.IsSeparable.of_integral K E
  haveI : IsGalois K E := ⟨⟩
  haveI : FiniteDimensional K (⊤ : IntermediateField K E) :=
    LinearEquiv.finiteDimensional (IntermediateField.topEquiv (F := K) (E := E)).toLinearEquiv.symm
  haveI : IsGalois K (⊤ : IntermediateField K E) :=
    (IntermediateField.topEquiv (F := K) (E := E)).transfer_galois.mpr inferInstance
  obtain ⟨σ₀, hgen₀, m, hm₀⟩ :=
    galois_cyclic_and_two_pow α hα2 h_nmem h (⊤ : IntermediateField K E) trivial
  let eTop : (⊤ : IntermediateField K E) ≃ₐ[K] E := IntermediateField.topEquiv
  let eG : ((⊤ : IntermediateField K E) ≃ₐ[K] (⊤ : IntermediateField K E)) ≃* (E ≃ₐ[K] E) :=
    { toFun := fun g => (eTop.symm.trans g).trans eTop
      invFun := fun g => (eTop.trans g).trans eTop.symm
      left_inv := fun g => by ext x; simp
      right_inv := fun g => by ext x; simp
      map_mul' := fun g₁ g₂ => by ext x; simp }
  let σ : E ≃ₐ[K] E := eG σ₀
  have hgen : ∀ g : E ≃ₐ[K] E, g ∈ Subgroup.zpowers σ := by
    intro g
    obtain ⟨k, hk⟩ := hgen₀ (eG.symm g)
    change σ₀ ^ k = eG.symm g at hk
    refine ⟨k, ?_⟩
    have : eG (σ₀ ^ k) = g := by rw [hk]; simp
    simpa [σ, map_zpow] using this
  have hcardG : Fintype.card (E ≃ₐ[K] E) = 2 ^ m := by
    rw [← Fintype.card_congr eG.toEquiv, hm₀]
  have hfin_eq : Module.finrank K E = 2 ^ m := by
    rw [← IsGalois.card_aut_eq_finrank K E, hcardG]
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero] at hfin_eq
    have hK_top : (⊥ : IntermediateField K E).toSubmodule = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hfin_eq]
      change Module.finrank K (⊥ : IntermediateField K E) = 1
      rw [LinearEquiv.finrank_eq (IntermediateField.botEquiv K E).toLinearEquiv, Module.finrank_self]
    have hα_bot : α ∈ (⊥ : IntermediateField K E) := by
      change α ∈ (⊥ : IntermediateField K E).toSubmodule
      rw [hK_top]; trivial
    rw [IntermediateField.mem_bot] at hα_bot
    exact h_nmem hα_bot
  obtain ⟨i, hi2⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : E) (by norm_num : 0 < 2)
  by_cases hm1 : m = 1
  · have hfin2 : Module.finrank K E = 2 := by rw [hfin_eq, hm1, pow_one]
    have hI : i ∉ Set.range (algebraMap K E) := not_mem_I_of_finrank_two K hfin2 i hi2
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 + i) (by norm_num : 0 < 2)
    obtain ⟨u, v, hw_eq⟩ := span_one_and_elem_eq_top K hfin2 i hI w
    have hcalc : (1 : E) + i = (algebraMap K E u ^ 2 - algebraMap K E v ^ 2) +
        (2 * algebraMap K E u * algebraMap K E v) * i := by
      calc
        (1 : E) + i = w ^ 2 := hw.symm
        _ = (algebraMap K E u + algebraMap K E v * i) ^ 2 := by rw [hw_eq]
        _ = algebraMap K E u ^ 2 + algebraMap K E v ^ 2 * i ^ 2 +
              (2 * algebraMap K E u * algebraMap K E v) * i := by ring
        _ = (algebraMap K E u ^ 2 - algebraMap K E v ^ 2) +
              (2 * algebraMap K E u * algebraMap K E v) * i := by rw [hi2]; ring
    have h2uv : (2 : E) * algebraMap K E u * algebraMap K E v = 1 := by
      by_contra hne
      have hne0 : (2 : E) * algebraMap K E u * algebraMap K E v - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hI_sol : algebraMap K E ((1 - (u ^ 2 - v ^ 2)) / (2 * u * v - 1)) = i := by
        rw [map_div₀, map_sub, map_one, map_sub, map_pow, map_pow, map_sub, map_mul, map_mul,
          map_ofNat, map_one, div_eq_iff hne0]
        linear_combination hcalc
      exact hI ⟨(1 - (u ^ 2 - v ^ 2)) / (2 * u * v - 1), hI_sol⟩
    have hu2v2 : algebraMap K E u ^ 2 - algebraMap K E v ^ 2 = 1 := by
      linear_combination -hcalc - i * h2uv
    have hsum_sq : (algebraMap K E (u ^ 2 + v ^ 2)) ^ 2 = α ^ 2 := by
      rw [map_add, map_pow, map_pow, hα2]
      linear_combination (algebraMap K E u ^ 2 - algebraMap K E v ^ 2 + 1) * hu2v2 +
        (2 * algebraMap K E u * algebraMap K E v + 1) * h2uv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsum_sq with hpos | hneg
    · exact h_nmem ⟨u ^ 2 + v ^ 2, hpos⟩
    · exact h_nmem ⟨-(u ^ 2 + v ^ 2), by rw [map_neg, hneg, neg_neg]⟩
  · have hm2 : 2 ≤ m := by omega
    have hord : orderOf σ = 2 ^ m := by
      rw [(orderOf_eq_card_of_forall_mem_zpowers hgen).trans Nat.card_eq_fintype_card, hcardG]
    let τ : E ≃ₐ[K] E := σ ^ (2 ^ (m - 2))
    have hτ2_eq : τ ^ 2 = σ ^ (2 ^ (m - 1)) := by
      dsimp [τ]
      rw [← pow_mul]
      congr 1
      rw [← pow_succ]
      congr 1
      omega
    have hord_τ2 : orderOf (τ ^ 2) = 2 := by
      rw [hτ2_eq, orderOf_pow_of_dvd (by positivity) (by rw [hord]; exact pow_dvd_pow 2 (by omega)),
        hord]
      have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
    let H2 : Subgroup (E ≃ₐ[K] E) := Subgroup.zpowers (τ ^ 2)
    have hcard_H2 : Fintype.card H2 = 2 := by
      rw [Fintype.card_zpowers, hord_τ2]
    let F_if : IntermediateField K E := IntermediateField.fixedField H2
    have hF_fin : Module.finrank F_if E = 2 := by
      rw [IntermediateField.finrank_fixedField_eq_card, hcard_H2]
    have hI_nmem : i ∉ Set.range (algebraMap F_if E) :=
      not_mem_I_of_finrank_two F_if hF_fin i hi2
    have hI_sq : (τ i) ^ 2 = i ^ 2 := by
      rw [← map_pow, hi2, map_neg, map_one]
    have hτ2_I : (τ ^ 2) i = i := by
      rw [sq, AlgEquiv.mul_apply]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hI_sq with hpos | hneg
      · rw [hpos, hpos]
      · rw [hneg, map_neg, hneg, neg_neg]
    have hI_in_F : i ∈ F_if := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      obtain ⟨k, rfl⟩ := hg
      have hzpow : ∀ k : ℤ, ((τ ^ 2) ^ k) i = i := by
        intro k
        induction k using Int.induction_on with
        | hz => rfl
        | hp n ih =>
          rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hτ2_I, ih]
        | hn n ih =>
          have hinv : (τ ^ 2)⁻¹ i = i := by
            apply (τ ^ 2).injective
            rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hτ2_I]
          rw [zpow_sub, zpow_one, AlgEquiv.mul_apply, hinv, ih]
      exact hzpow k
    exact hI_nmem ⟨⟨i, hI_in_F⟩, rfl⟩

end AbstractExtension

/--
Let $K$ be a subfield of $\mathbb{C}$ maximal with respect to the property that $\sqrt 2 \notin K$.
Deduce that $[\mathbb{C} : K]$ is countable (and not finite).
-/
theorem countable_index_of_maximal_subfield_sqrt_2_nmem
    (K : Subfield ℂ) (h_nmem : (Real.sqrt 2 : ℂ) ∉ K)
    (h : ∀ (L : Subfield ℂ), K ≤ L → (Real.sqrt 2 : ℂ) ∉ L → K = L) :
    Module.rank K ℂ = Cardinal.aleph0 := by
  haveI : CharZero K := ⟨fun a b hab =>
    Nat.cast_injective (by simpa using congr_arg Subtype.val hab : (a : ℂ) = (b : ℂ))⟩
  have h_nmem' : (Real.sqrt 2 : ℂ) ∉ Set.range (algebraMap K ℂ) := by
    rintro ⟨c, hc⟩
    exact h_nmem (hc ▸ c.2)
  have h' : ∀ L : IntermediateField K ℂ, (Real.sqrt 2 : ℂ) ∉ L → L = ⊥ := by
    intro L hL
    have hKL : K ≤ L.toSubfield := fun a ha => L.algebraMap_mem ⟨a, ha⟩
    have heq : K = L.toSubfield := h L.toSubfield hKL hL
    ext x
    simp only [IntermediateField.mem_bot]
    constructor
    · intro hx
      have hxK : x ∈ K := heq.symm ▸ hx
      exact ⟨⟨x, hxK⟩, rfl⟩
    · rintro ⟨c, rfl⟩
      exact L.algebraMap_mem c
  apply le_antisymm
  · exact rank_le_aleph0_abs (K := K) (E := ℂ) (Real.sqrt 2 : ℂ) sqrt_two_sq h_nmem' h'
  · exact rank_ge_aleph0_abs (K := K) (E := ℂ) (Real.sqrt 2 : ℂ) sqrt_two_sq h_nmem' h'
