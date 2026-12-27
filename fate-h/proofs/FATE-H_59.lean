import Mathlib

open Polynomial

private lemma irreducible_X_pow_7_sub_12 :
    Irreducible (X ^ 7 - 12 : ℚ[X]) := by
  let f : ℤ[X] := X ^ 7 - C 12
  have hf_monic : f.Monic := monic_X_pow_sub_C (12 : ℤ) (by norm_num)
  have hf_deg : f.natDegree = 7 := natDegree_X_pow_sub_C
  have hf_degree : f.degree = 7 := by
    rw [degree_eq_natDegree hf_monic.ne_zero, hf_deg]
    rfl
  let I : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have h3_prime : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hI_prime : I.IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr h3_prime
  have hf_irr_int : Irreducible f := by
    apply irreducible_of_eisenstein_criterion hI_prime
    · rw [hf_monic.leadingCoeff]
      intro h1
      exact hI_prime.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
    · intro k hk
      rw [hf_degree] at hk
      have hk7 : k < 7 := WithBot.coe_lt_coe.mp hk
      have hcoeff : f.coeff k = if k = 0 then -12 else 0 := by
        simp only [f, coeff_sub, coeff_X_pow, coeff_C]
        rw [if_neg (by omega : k ≠ 7)]
        split_ifs <;> ring
      rw [hcoeff]
      split_ifs
      · rw [Ideal.mem_span_singleton]
        exact ⟨-4, by norm_num⟩
      · exact I.zero_mem
    · rw [hf_degree]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    · have hcoeff0 : f.coeff 0 = -12 := by
        simp [f]
      rw [hcoeff0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
    · exact hf_monic.isPrimitive
  have hmap : f.map (Int.castRingHom ℚ) = (X ^ 7 - 12 : ℚ[X]) := by
    simp [f]
  rw [← hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_monic.isPrimitive).mp
    hf_irr_int

private lemma separable_X_pow_7_sub_12 :
    Separable (X ^ 7 - 12 : ℚ[X]) :=
  irreducible_X_pow_7_sub_12.separable

private lemma no_rat_pow_7_eq_11_div_12_pow (k d : ℕ) (hd1 : 1 ≤ d) (hd6 : d ≤ 6) (q : ℚ) :
    q ^ 7 ≠ ((11 : ℚ) / (12 : ℚ) ^ k) ^ d := by
  intro hq
  have hq_abs : |q| ^ 7 = ((11 : ℚ) / (12 : ℚ) ^ k) ^ d := by
    have hpos : (0 : ℚ) ≤ ((11 : ℚ) / (12 : ℚ) ^ k) ^ d := by positivity
    calc
      |q| ^ 7 = |q ^ 7| := (abs_pow q 7).symm
      _ = |((11 : ℚ) / (12 : ℚ) ^ k) ^ d| := by rw [hq]
      _ = ((11 : ℚ) / (12 : ℚ) ^ k) ^ d := abs_of_nonneg hpos
  have hq_eq : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (q.den : ℚ))]
    congr 1
    rcases Int.natAbs_eq q.num with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg q.num.natAbs)]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg q.num.natAbs)]
  rw [hq_eq, div_pow, div_pow, ← pow_mul] at hq_abs
  have hden_ne : ((q.den : ℚ) ^ 7) ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr q.den_nz)
  have h12_ne : ((12 : ℚ) ^ (k * d)) ≠ 0 := by positivity
  have hmul_q : (q.num.natAbs : ℚ) ^ 7 * (12 : ℚ) ^ (k * d) = (q.den : ℚ) ^ 7 * (11 : ℚ) ^ d := by
    have h := (div_eq_div_iff hden_ne h12_ne).mp hq_abs
    linarith
  have hmul_nat : q.num.natAbs ^ 7 * 12 ^ (k * d) = q.den ^ 7 * 11 ^ d := by
    exact_mod_cast hmul_q
  have hnum_ne : q.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), zero_mul] at hmul_nat
    have hpos : 0 < q.den ^ 7 * 11 ^ d := by
      have : 0 < q.den := q.pos
      positivity
    omega
  have hfac : (q.num.natAbs ^ 7 * 12 ^ (k * d)).factorization 11 =
      (q.den ^ 7 * 11 ^ d).factorization 11 :=
    congrArg (fun n : ℕ => n.factorization 11) hmul_nat
  rw [Nat.factorization_mul (pow_ne_zero _ hnum_ne) (by positivity),
      Nat.factorization_mul (pow_ne_zero _ q.den_nz) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hfac
  have h12_fac : (12 : ℕ).factorization 11 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h11_fac : (11 : ℕ).factorization 11 = 1 :=
    Nat.Prime.factorization_self (by norm_num : Nat.Prime 11)
  rw [h12_fac, h11_fac, mul_zero, add_zero, mul_one] at hfac
  omega

/--
Show that \( x^7 - 11 \) has no root in the splitting field of \(x^7 - 12\) over \(\mathbb{Q}\).
-/
theorem rootSet_isEmpty_in_splittingField :
    (.X ^ 7 - 11 : Polynomial ℚ).rootSet ((.X ^ 7 - 12 : Polynomial ℚ).SplittingField) = ⊥ := by
  classical
  set P : ℚ[X] := X ^ 7 - 12
  set Q : ℚ[X] := X ^ 7 - 11
  let L := P.SplittingField
  have hP_C : P = X ^ 7 - C (12 : ℚ) := by
    simp only [P, map_ofNat]
  rw [Set.bot_eq_empty, Set.eq_empty_iff_forall_not_mem]
  intro β hβ_mem
  have hβ_aeval : aeval β Q = 0 := (mem_rootSet.mp hβ_mem).2
  have hβ7 : β ^ 7 = 11 := by
    have h : β ^ 7 - 11 = 0 := by simpa [Q, map_ofNat] using hβ_aeval
    linear_combination h
  have hP_irr : Irreducible P := irreducible_X_pow_7_sub_12
  have hP_sep : P.Separable := separable_X_pow_7_sub_12
  have hP_monic : P.Monic := by
    rw [hP_C]
    exact monic_X_pow_sub_C 12 (by norm_num)
  have hP_deg : P.natDegree = 7 := by
    rw [hP_C]
    exact natDegree_X_pow_sub_C
  haveI : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L P
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hP_sep
  -- Step 1: Extract two distinct roots α, α' of P in L and form ζ = α' / α
  let PL : L[X] := P.map (algebraMap ℚ L)
  have hPL_splits : P.Splits (algebraMap ℚ L) := SplittingField.splits P
  have hPL_sep : PL.Separable := hP_sep.map
  have hPL_nodup : PL.roots.Nodup := nodup_roots hPL_sep
  have hPL_card : PL.roots.card = 7 := by
    have hcard := natDegree_eq_card_roots hPL_splits
    rw [hP_deg] at hcard
    exact hcard.symm
  have hPL_ne0 : PL ≠ 0 := map_ne_zero hP_monic.ne_zero
  have hroots_ne : PL.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hPL_card; norm_num at hPL_card
  obtain ⟨α, hα_mem⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have hcons : α ::ₘ PL.roots.erase α = PL.roots := Multiset.cons_erase hα_mem
  have herase_card : (PL.roots.erase α).card = 6 := by
    have := congrArg Multiset.card hcons
    rw [Multiset.card_cons, hPL_card] at this
    omega
  have herase_ne : PL.roots.erase α ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at herase_card; norm_num at herase_card
  obtain ⟨α', hα'_erase⟩ := Multiset.exists_mem_of_ne_zero herase_ne
  have hα'_ne : α' ≠ α := by
    intro heq
    rw [← hcons, Multiset.nodup_cons] at hPL_nodup
    exact hPL_nodup.1 (heq ▸ hα'_erase)
  have hα'_mem : α' ∈ PL.roots := Multiset.mem_of_mem_erase hα'_erase
  have hroot_eq_12 : ∀ x ∈ PL.roots, x ^ 7 = 12 := by
    intro x hx
    have h := (mem_roots hPL_ne0).mp hx
    rw [IsRoot.def] at h
    have h' : x ^ 7 - 12 = 0 := by
      simpa [PL, P, map_ofNat] using h
    linear_combination h'
  have hα7 : α ^ 7 = 12 := hroot_eq_12 α hα_mem
  have hα'7 : α' ^ 7 = 12 := hroot_eq_12 α' hα'_mem
  have hα_ne0 : α ≠ 0 := by
    intro h0; rw [h0] at hα7; norm_num at hα7
  let ζ : L := α' / α
  have hζ7 : ζ ^ 7 = 1 := by
    simp only [ζ, div_pow, hα'7, hα7]
    norm_num
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    apply hα'_ne
    have : α' / α = 1 := h1
    exact (div_eq_one_iff_eq hα_ne0).mp this
  -- Step 2: Every 7th root of unity in L is a power of ζ
  have hordζ : orderOf ζ = 7 := by
    have hdvd : orderOf ζ ∣ 7 := orderOf_dvd_of_pow_eq_one hζ7
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdvd with h1 | h7
    · exact False.elim (hζ_ne1 (orderOf_eq_one_iff.mp h1))
    · exact h7
  have hζ_inj : Function.Injective (fun i : Fin 7 => ζ ^ (i : ℕ)) := by
    have hstep : ∀ a b : Fin 7, ζ ^ (a : ℕ) = ζ ^ (b : ℕ) → (a : ℕ) < (b : ℕ) → False := by
      intro a b hab hlt
      have hdiff_pow : ζ ^ ((b : ℕ) - (a : ℕ)) = 1 := by
        have hζ_ne0 : ζ ≠ 0 := by
          intro h0; rw [h0] at hζ7; norm_num at hζ7
        have hpow_ne0 : ζ ^ (a : ℕ) ≠ 0 := pow_ne_zero _ hζ_ne0
        apply mul_left_cancel₀ hpow_ne0
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one]
        exact hab.symm
      have hdvd := orderOf_dvd_of_pow_eq_one hdiff_pow
      rw [hordζ] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    intro i j hij
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstep i j hij hlt
    · exact hstep j i hij.symm hgt
  have hroots_unity : ∀ x : L, x ^ 7 = 1 → ∃ i : Fin 7, ζ ^ (i : ℕ) = x := by
    let U : L[X] := X ^ 7 - 1
    have hU_C : U = X ^ 7 - C (1 : L) := by simp [U]
    have hU_ne0 : U ≠ 0 := by
      rw [hU_C]
      exact (monic_X_pow_sub_C (1 : L) (by norm_num)).ne_zero
    have hU_deg : U.natDegree = 7 := by
      rw [hU_C]
      exact natDegree_X_pow_sub_C
    let S : Finset L := Finset.univ.image (fun i : Fin 7 => ζ ^ (i : ℕ))
    have hS_card : S.card = 7 := by
      rw [Finset.card_image_of_injective _ hζ_inj, Finset.card_univ, Fintype.card_fin]
    have hS_sub : S ⊆ U.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hU_ne0, IsRoot.def]
      simp only [U, eval_sub, eval_pow, eval_X, eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hζ7, one_pow, sub_self]
    have hU_card_le : U.roots.toFinset.card ≤ 7 := by
      calc
        U.roots.toFinset.card ≤ U.roots.card := Multiset.toFinset_card_le _
        _ ≤ U.natDegree := card_roots' U
        _ = 7 := hU_deg
    have hS_eq : S = U.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    intro x hx7
    have hx_mem : x ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, mem_roots hU_ne0, IsRoot.def]
      simp [U, hx7]
    rcases Finset.mem_image.mp hx_mem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  -- Step 3: Define K = ℚ(ζ) and show 1 ≤ finrank ℚ K ≤ 6
  let K : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζ}
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_le6 : d ≤ 6 := by
    let Φ : ℚ[X] := ∑ i ∈ Finset.range 7, X ^ i
    have hΦ_mul : (X - 1) * Φ = X ^ 7 - 1 := by
      simp only [Φ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      ring
    have hΦ_aeval : aeval ζ Φ = 0 := by
      have h := congrArg (aeval ζ) hΦ_mul
      simp only [map_mul, map_sub, aeval_X, map_one, map_pow, hζ7, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hζ_ne1)
    have hΦ_ne0 : Φ ≠ 0 := by
      intro h0
      have h := congrArg (eval 0) h0
      simp [Φ, Finset.sum_range_succ] at h
    have hΦ_deg : Φ.natDegree ≤ 6 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      rw [natDegree_X_pow]
      have := Finset.mem_range.mp hi
      omega
    have hmin_dvd : minpoly ℚ ζ ∣ Φ := minpoly.dvd ℚ ζ hΦ_aeval
    have hmin_le : (minpoly ℚ ζ).natDegree ≤ Φ.natDegree := natDegree_le_of_dvd hmin_dvd hΦ_ne0
    have hd_eq : d = (minpoly ℚ ζ).natDegree :=
      IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ ζ)
    omega
  -- Step 4: Show K(α) = ⊤ and finrank K L = 7
  have hKα_top : IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub_roots : P.rootSet L ⊆ (IntermediateField.adjoin K ({α} : Set L) : Set L) := by
      intro r hr
      have hr7 : r ^ 7 = 12 := by
        have h := (mem_rootSet.mp hr).2
        have h' : r ^ 7 - 12 = 0 := by simpa [P, map_ofNat] using h
        linear_combination h'
      have hdiv7 : (r / α) ^ 7 = 1 := by
        rw [div_pow, hr7, hα7]; norm_num
      obtain ⟨i, hi⟩ := hroots_unity (r / α) hdiv7
      have hr_eq : r = ζ ^ (i : ℕ) * α := by
        rw [hi, div_mul_cancel₀ _ hα_ne0]
      rw [hr_eq]
      have hζ_in_K : ζ ∈ K := IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)
      have hζi_in : ζ ^ (i : ℕ) ∈ IntermediateField.adjoin K ({α} : Set L) :=
        (IntermediateField.adjoin K ({α} : Set L)).algebraMap_mem ⟨ζ ^ (i : ℕ), pow_mem hζ_in_K _⟩
      have hα_in : α ∈ IntermediateField.adjoin K ({α} : Set L) :=
        IntermediateField.subset_adjoin K {α} (Set.mem_singleton α)
      exact mul_mem hζi_in hα_in
    have htop_alg : Algebra.adjoin ℚ (P.rootSet L) = ⊤ := SplittingField.adjoin_rootSet P
    have hx_alg : x ∈ Algebra.adjoin ℚ (P.rootSet L) := by rw [htop_alg]; trivial
    have hle_sub : Algebra.adjoin ℚ (P.rootSet L) ≤
        ((IntermediateField.adjoin K ({α} : Set L)).restrictScalars ℚ).toSubalgebra :=
      Algebra.adjoin_le hsub_roots
    exact hle_sub hx_alg
  have hα_aeval : aeval α P = 0 := by
    simp [P, map_ofNat, hα7]
  have hfinrank_KL : Module.finrank K L = 7 := by
    have hKL_le : Module.finrank K L ≤ 7 := by
      have hmin_dvd : minpoly K α ∣ P.map (algebraMap ℚ K) := by
        apply minpoly.dvd
        rw [aeval_map_algebraMap]
        exact hα_aeval
      have hPK_ne0 : P.map (algebraMap ℚ K) ≠ 0 := map_ne_zero hP_monic.ne_zero
      have hPK_deg : (P.map (algebraMap ℚ K)).natDegree = 7 := by
        rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hP_deg]
      have hmin_le : (minpoly K α).natDegree ≤ 7 := by
        rw [← hPK_deg]
        exact natDegree_le_of_dvd hmin_dvd hPK_ne0
      have htop_fin : Module.finrank K L = Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) := by
        rw [hKα_top]
        exact (IntermediateField.topEquiv.toLinearEquiv.finrank_eq).symm
      rw [htop_fin, IntermediateField.adjoin.finrank (IsIntegral.of_finite K α)]
      exact hmin_le
    have hmin_Q_α : minpoly ℚ α = P :=
      (minpoly.eq_of_irreducible_of_monic hP_irr hα_aeval hP_monic).symm
    have h7_dvd_QL : 7 ∣ Module.finrank ℚ L := by
      have hα_fin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) = 7 := by
        rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ α), hmin_Q_α, hP_deg]
      have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) L
      rw [hα_fin] at hmul
      exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({α} : Set L)) L, hmul.symm⟩
    have hmul_KL : d * Module.finrank K L = Module.finrank ℚ L :=
      Module.finrank_mul_finrank ℚ K L
    rw [← hmul_KL] at h7_dvd_QL
    have h7_not_dvd_d : ¬ 7 ∣ d := by
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have h7_dvd_KL : 7 ∣ Module.finrank K L :=
      ((Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp h7_dvd_QL).resolve_left h7_not_dvd_d
    have hKL_pos : 0 < Module.finrank K L := Module.finrank_pos
    have h7_le_KL : 7 ≤ Module.finrank K L := Nat.le_of_dvd hKL_pos h7_dvd_KL
    omega
  -- Step 5: Pick non-identity σ ∈ Gal(L/K), show it generates Gal(L/K), and find k with σ(β/α^k) = β/α^k
  haveI : IsGalois K L := IsGalois.tower_top_intermediateField K
  have hcard_gal : Fintype.card (L ≃ₐ[K] L) = 7 := by
    rw [IsGalois.card_aut_eq_finrank K L, hfinrank_KL]
  have hcard_gt1 : 1 < Fintype.card (L ≃ₐ[K] L) := by omega
  obtain ⟨σ, hσ_ne1⟩ := Fintype.exists_ne_of_one_lt_card hcard_gt1 (1 : L ≃ₐ[K] L)
  have hordσ : orderOf σ = 7 := by
    have hdvd : orderOf σ ∣ 7 := by
      rw [← hcard_gal]
      exact orderOf_dvd_card
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdvd with h1 | h7
    · exact False.elim (hσ_ne1 (orderOf_eq_one_iff.mp h1))
    · exact h7
  have hσ_gen : ∀ τ : L ≃ₐ[K] L, ∃ m : ℕ, σ ^ m = τ := by
    have hσ_inj : Function.Injective (fun i : Fin 7 => σ ^ (i : ℕ)) := by
      have hstep : ∀ a b : Fin 7, σ ^ (a : ℕ) = σ ^ (b : ℕ) → (a : ℕ) < (b : ℕ) → False := by
        intro a b hab hlt
        have hdiff : σ ^ ((b : ℕ) - (a : ℕ)) = 1 := by
          apply mul_left_cancel (a := σ ^ (a : ℕ))
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one]
          exact hab.symm
        have hdvd := orderOf_dvd_of_pow_eq_one hdiff
        rw [hordσ] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      intro i j hij
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hstep i j hij hlt
      · exact hstep j i hij.symm hgt
    let T : Finset (L ≃ₐ[K] L) := Finset.univ.image (fun i : Fin 7 => σ ^ (i : ℕ))
    have hT_card : T.card = 7 := by
      rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_univ, Fintype.card_fin]
    have hT_univ : T = Finset.univ :=
      Finset.eq_univ_of_card T (by rw [hT_card, hcard_gal])
    intro τ
    have hτ_mem : τ ∈ T := by rw [hT_univ]; exact Finset.mem_univ τ
    rcases Finset.mem_image.mp hτ_mem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hσα_ne : σ α ≠ α := by
    intro hfix
    apply hσ_ne1
    let E : IntermediateField K L :=
      { carrier := { x : L | σ x = x }
        mul_mem' := fun {x y} hx hy => by change σ (x * y) = x * y; rw [map_mul, hx, hy]
        one_mem' := map_one σ
        add_mem' := fun {x y} hx hy => by change σ (x + y) = x + y; rw [map_add, hx, hy]
        zero_mem' := map_zero σ
        inv_mem' := fun {x} hx => by change σ x⁻¹ = x⁻¹; rw [map_inv₀, hx]
        algebraMap_mem' := fun k => σ.commutes k }
    have hle : IntermediateField.adjoin K ({α} : Set L) ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (show α ∈ E from hfix))
    ext x
    have hx_mem : x ∈ IntermediateField.adjoin K ({α} : Set L) := by rw [hKα_top]; trivial
    exact hle hx_mem
  have hσα7 : (σ α / α) ^ 7 = 1 := by
    rw [div_pow, ← map_pow, hα7]
    have h12 : σ (12 : L) = 12 := map_ofNat σ 12
    rw [h12, div_self (by norm_num)]
  obtain ⟨a, ha⟩ := hroots_unity (σ α / α) hσα7
  have hσα_eq : σ α = ζ ^ (a : ℕ) * α := by
    rw [ha, div_mul_cancel₀ _ hα_ne0]
  have ha0 : (a : ℕ) ≠ 0 := by
    intro h0
    apply hσα_ne
    rw [hσα_eq, h0, pow_zero, one_mul]
  have hβ_ne0 : β ≠ 0 := by
    intro h0; rw [h0] at hβ7; norm_num at hβ7
  have hσβ7 : (σ β / β) ^ 7 = 1 := by
    rw [div_pow, ← map_pow, hβ7]
    have h11 : σ (11 : L) = 11 := map_ofNat σ 11
    rw [h11, div_self (by norm_num)]
  obtain ⟨b, hb⟩ := hroots_unity (σ β / β) hσβ7
  have hσβ_eq : σ β = ζ ^ (b : ℕ) * β := by
    rw [hb, div_mul_cancel₀ _ hβ_ne0]
  have hmod : ∀ x y : Fin 7, (x : ℕ) ≠ 0 → ∃ k < 7, (k * (x : ℕ)) % 7 = (y : ℕ) := by decide
  obtain ⟨k, _, hk⟩ := hmod a b ha0
  have hζ_pow_mod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % 7) := by
    intro m
    have hdiv := Nat.div_add_mod m 7
    conv_lhs => rw [← hdiv]
    rw [pow_add, pow_mul, hζ7, one_pow, one_mul]
  let γ : L := β / α ^ k
  have hσγ : σ γ = γ := by
    simp only [γ, map_div₀, map_pow, hσβ_eq, hσα_eq, mul_pow]
    have hpow_eq : (ζ ^ (a : ℕ)) ^ k = ζ ^ (b : ℕ) := by
      rw [← pow_mul, mul_comm, hζ_pow_mod, hk]
    rw [hpow_eq]
    have hζb_ne : ζ ^ (b : ℕ) ≠ 0 := by
      apply pow_ne_zero
      intro h0; rw [h0] at hζ7; norm_num at hζ7
    exact mul_div_mul_left β (α ^ k) hζb_ne
  have hσ_pow_γ : ∀ m : ℕ, (σ ^ m) γ = γ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσγ, ih]
  have hγ_fixed : γ ∈ IntermediateField.fixedField
      (IntermediateField.fixingSubgroup (⊥ : IntermediateField K L)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ _
    obtain ⟨m, rfl⟩ := hσ_gen τ
    exact hσ_pow_γ m
  rw [IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L),
      IntermediateField.mem_bot] at hγ_fixed
  obtain ⟨γK, hγK⟩ := hγ_fixed
  -- Step 6: Take the norm of γK from K to ℚ to get a contradiction
  have hγK7 : γK ^ 7 = algebraMap ℚ K ((11 : ℚ) / (12 : ℚ) ^ k) := by
    apply (algebraMap K L).injective
    rw [map_pow, hγK]
    change (β / α ^ k) ^ 7 = algebraMap ℚ L ((11 : ℚ) / (12 : ℚ) ^ k)
    rw [div_pow, ← pow_mul, mul_comm k 7, pow_mul, hβ7, hα7]
    simp [map_div₀, map_pow]
  have hnorm := congrArg (Algebra.norm ℚ) hγK7
  rw [map_pow, Algebra.norm_algebraMap] at hnorm
  exact no_rat_pow_7_eq_11_div_12_pow k d hd_pos hd_le6 (Algebra.norm ℚ γK) hnorm
