import Mathlib

private lemma fx22_coeff_bound {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (k : ℕ) :
    ‖(∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff k‖ ≤ (2 : ℝ) ^ s.card := by
  classical
  revert k
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Polynomial.coeff_one, hk]
  | @insert a s ha ih =>
    intro k
    have hfs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa : ‖f a‖ ≤ 1 := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_not_mem ha, pow_succ]
    set P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
    have hcoeff : ((Polynomial.X - Polynomial.C (f a)) * P).coeff k =
        (if k = 0 then 0 else P.coeff (k - 1)) - f a * P.coeff k := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ m => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    have h1 : ‖(if k = 0 then (0 : ℂ) else P.coeff (k - 1))‖ ≤ (2 : ℝ) ^ s.card := by
      split_ifs
      · simp
      · exact ih hfs (k - 1)
    have h2 : ‖f a * P.coeff k‖ ≤ (2 : ℝ) ^ s.card := by
      rw [norm_mul]
      calc ‖f a‖ * ‖P.coeff k‖ ≤ 1 * (2 : ℝ) ^ s.card :=
            mul_le_mul hfa (ih hfs k) (norm_nonneg _) zero_le_one
        _ = (2 : ℝ) ^ s.card := one_mul _
    calc ‖(if k = 0 then 0 else P.coeff (k - 1)) - f a * P.coeff k‖
        ≤ ‖(if k = 0 then (0 : ℂ) else P.coeff (k - 1))‖ + ‖f a * P.coeff k‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ) ^ s.card + (2 : ℝ) ^ s.card := add_le_add h1 h2
      _ = (2 : ℝ) ^ s.card * 2 := by ring

private lemma fx22_coeff_int {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (g : ι → R)
    (hg : ∀ i ∈ s, IsIntegral ℤ (g i)) (k : ℕ) :
    IsIntegral ℤ ((∏ i ∈ s, (Polynomial.X - Polynomial.C (g i))).coeff k) := by
  classical
  revert k
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty]
    by_cases hk : k = 0
    · subst hk; simpa using isIntegral_one
    · simp [Polynomial.coeff_one, hk, isIntegral_zero]
  | @insert a s ha ih =>
    intro k
    have hgs : ∀ i ∈ s, IsIntegral ℤ (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hga : IsIntegral ℤ (g a) := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha]
    set P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (g i))
    have hcoeff : ((Polynomial.X - Polynomial.C (g a)) * P).coeff k =
        (if k = 0 then 0 else P.coeff (k - 1)) - g a * P.coeff k := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ m => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    apply IsIntegral.sub
    · split_ifs
      · exact isIntegral_zero
      · exact ih hgs (k - 1)
    · exact hga.mul (ih hgs k)

private lemma fx22_conj_mem (F : IntermediateField ℚ ℂ) [IsGalois ℚ F] (x : F) :
    star (x : ℂ) ∈ F := by
  classical
  let p : Polynomial ℚ := minpoly ℚ x
  have hnorm : Normal ℚ F := inferInstance
  have ⟨hint, hsplit⟩ := hnorm.out x
  have hp_ne : p ≠ 0 := minpoly.ne_zero hint
  have haeval_x : Polynomial.aeval (x : ℂ) p = 0 := by
    have h1 : Polynomial.aeval x p = 0 := minpoly.aeval ℚ x
    have h2 := congrArg (F.val : F →+* ℂ) h1
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂] using h2
  have haeval_conj : Polynomial.aeval (star (x : ℂ)) p = 0 := by
    have h2 := congrArg (starRingEnd ℂ) haeval_x
    rw [map_zero, Polynomial.aeval_def] at h2
    have h3 := Polynomial.hom_eval₂ p (algebraMap ℚ ℂ) (starRingEnd ℂ) (x : ℂ)
    rw [h3] at h2
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := by
      ext q; simp
    rw [hcomp] at h2
    simpa [Polynomial.aeval_def] using h2
  let q : Polynomial F := p.map (algebraMap ℚ F)
  have hq_split : q.Splits (RingHom.id F) := by
    dsimp only [q]
    exact (Polynomial.splits_id_iff_splits (algebraMap ℚ F)).mpr hsplit
  have hq_eq : q = Polynomial.C q.leadingCoeff *
      (q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
    Polynomial.eq_prod_roots_of_splits_id hq_split
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hp_ne
    exact Polynomial.map_injective (algebraMap ℚ F) (RingHom.injective _) (by simpa [q] using h0)
  have hlc_ne : (q.leadingCoeff : ℂ) ≠ 0 :=
    (map_ne_zero_iff F.val (RingHom.injective _)).mpr (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
  have h_eval_q : Polynomial.eval₂ F.val (star (x : ℂ)) q = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp : F.val.toRingHom.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := by
      ext q; simp
    simpa [hcomp, Polynomial.aeval_def] using haeval_conj
  rw [hq_eq, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h_eval_q
  have hprod_zero : Polynomial.eval₂ F.val (star (x : ℂ))
      (q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod = 0 := by
    rcases mul_eq_zero.mp h_eval_q with h1 | h2
    · exact absurd h1 hlc_ne
    · exact h2
  rw [Polynomial.eval₂_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
    Multiset.mem_map] at hprod_zero
  obtain ⟨r, _, hr⟩ := hprod_zero
  simp only [Function.comp_apply, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at hr
  rw [sub_eq_zero.mp hr]
  exact r.2

private lemma fx22_norm_conj (F : IntermediateField ℚ ℂ) [IsGalois ℚ F]
    (h : IsMulCommutative (F ≃ₐ[ℚ] F)) (x : F) (hx : ‖(x : ℂ)‖ = 1) (σ : F ≃ₐ[ℚ] F) :
    ‖(σ x : ℂ)‖ = 1 := by
  let τ : F ≃ₐ[ℚ] F :=
    { toFun := fun y => ⟨star (y : ℂ), fx22_conj_mem F y⟩
      invFun := fun y => ⟨star (y : ℂ), fx22_conj_mem F y⟩
      left_inv := fun y => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun y z => by ext; simp [mul_comm]
      map_add' := fun y z => by ext; simp
      commutes' := fun r => by ext; simp }
  have hmul : x * τ x = 1 := by
    apply Subtype.ext
    change (x : ℂ) * star (x : ℂ) = 1
    have h1 : star (x : ℂ) * (x : ℂ) = (‖(x : ℂ)‖ : ℂ) ^ 2 := Complex.conj_mul' (x : ℂ)
    rw [mul_comm, h1, hx]
    simp
  have hmul_σ : σ x * τ (σ x) = 1 := by
    have hcomm : σ * τ = τ * σ := h.is_comm.comm σ τ
    have h1 : σ (τ x) = τ (σ x) := DFunLike.congr_fun hcomm x
    calc σ x * τ (σ x) = σ x * σ (τ x) := by rw [h1]
      _ = σ (x * τ x) := (map_mul σ x (τ x)).symm
      _ = σ 1 := by rw [hmul]
      _ = 1 := map_one σ
  have hmul_c : (σ x : ℂ) * star (σ x : ℂ) = 1 := congrArg Subtype.val hmul_σ
  have h1 : star (σ x : ℂ) * (σ x : ℂ) = (‖(σ x : ℂ)‖ : ℂ) ^ 2 := Complex.conj_mul' (σ x : ℂ)
  rw [mul_comm, h1] at hmul_c
  have hsq : ‖(σ x : ℂ)‖ ^ 2 = 1 := by exact_mod_cast hmul_c
  nlinarith [norm_nonneg (σ x : ℂ)]

/--
Let $F$ be a field with $\mathbb{Q} \subseteq F \subseteq \mathbb{C}$, where $F/\mathbb{Q}$
is a finite \emph{abelian} Galois extension. Prove that $F$ contains only finitely many algebraic integers
(i.e. elements in $F$ whose minimal polynomial over $\mathbb{Q}$ have coefficients in $\mathbb{Z}$) having absolute value $1$,
and each of the algebraic integers is a root of unity.
-/
theorem finite_algebraic_integers_of_finite_module
    (F : IntermediateField ℚ ℂ) (h_fin : Module.Finite ℚ F) [IsGalois ℚ F]
    (h : IsMulCommutative (F ≃ₐ[ℚ] F)) : {x : F | IsIntegral ℤ x ∧ ‖(x : ℂ)‖ = 1}.Finite ∧
    (∀ x : F, IsIntegral ℤ x → ‖(x : ℂ)‖ = 1 → ∃ n,  x ^ n = 1) := by
  classical
  haveI : Module.Finite ℚ F := h_fin
  let sG : Finset (F ≃ₐ[ℚ] F) := Finset.univ
  let d : ℕ := sG.card
  let T : Set (Polynomial ℤ) :=
    {P : Polynomial ℤ | P.natDegree ≤ d ∧ P ≠ 0 ∧ ∀ k ≤ d, |P.coeff k| ≤ (2 : ℤ) ^ d}
  have hT_fin : T.Finite := by
    let B : Set ℤ := Set.Icc (-(2 : ℤ) ^ d) ((2 : ℤ) ^ d)
    have hB_fin : B.Finite := Set.finite_Icc _ _
    letI : Finite B := hB_fin.to_subtype
    let f : T → (Fin (d + 1) → B) := fun P k =>
      ⟨P.1.coeff k.1, abs_le.mp (P.2.2.2 k.1 (Nat.lt_succ_iff.mp k.2))⟩
    have hf_inj : Function.Injective f := by
      intro P Q hPQ
      apply Subtype.ext
      ext k
      by_cases hk : k ≤ d
      · exact congrArg (fun g => (g ⟨k, Nat.lt_succ_of_le hk⟩).1) hPQ
      · have h1 : P.1.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt P.2.1 (not_le.mp hk))
        have h2 : Q.1.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Q.2.1 (not_le.mp hk))
        rw [h1, h2]
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)
  have hS_fin : {x : F | IsIntegral ℤ x ∧ ‖(x : ℂ)‖ = 1}.Finite := by
    have hsub : {x : F | IsIntegral ℤ x ∧ ‖(x : ℂ)‖ = 1} ⊆
        ⋃ P ∈ T, {x : F | Polynomial.aeval x P = 0} := by
      intro x ⟨hx_int, hx_norm⟩
      let Q : Polynomial F := ∏ σ ∈ sG, (Polynomial.X - Polynomial.C (σ x))
      have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C (σ x))
      have hQ_deg : Q.natDegree = d := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C (σ x))]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, d]
      have hint_σ : ∀ σ : F ≃ₐ[ℚ] F, IsIntegral ℤ (σ x) := by
        intro σ
        obtain ⟨p, hp_monic, hp_eval⟩ := hx_int
        refine ⟨p, hp_monic, ?_⟩
        have h1 : σ.toRingHom (Polynomial.eval₂ (algebraMap ℤ F) x p) = 0 := by
          rw [hp_eval, map_zero]
        rw [Polynomial.hom_eval₂] at h1
        have hcomp : σ.toRingHom.comp (algebraMap ℤ F) = algebraMap ℤ F := RingHom.ext_int _ _
        rwa [hcomp] at h1
      have hQ_coeff_int : ∀ k, ∃ z : ℤ, (z : F) = Q.coeff k := by
        intro k
        have hfix : ∀ γ : F ≃ₐ[ℚ] F, γ (Q.coeff k) = Q.coeff k := by
          intro γ
          have hmap : Q.map γ.toRingHom = Q := by
            simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            exact Fintype.prod_equiv (Equiv.mulLeft γ) _ _ (fun σ => rfl)
          have := congrArg (fun R => R.coeff k) hmap
          simpa [Polynomial.coeff_map] using this
        have hmem_fixed : Q.coeff k ∈ IntermediateField.fixedField
            (IntermediateField.fixingSubgroup (⊥ : IntermediateField ℚ F)) := by
          rw [IntermediateField.mem_fixedField_iff]
          intro γ _
          exact hfix γ
        rw [IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ F)] at hmem_fixed
        rw [IntermediateField.mem_bot] at hmem_fixed
        obtain ⟨q, hq⟩ := hmem_fixed
        have hint_coeff : IsIntegral ℤ (Q.coeff k) :=
          fx22_coeff_int sG (fun σ => σ x) (fun σ _ => hint_σ σ) k
        rw [← hq] at hint_coeff
        have hint_q : IsIntegral ℤ q :=
          (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp hint_coeff
        obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
        refine ⟨z, ?_⟩
        rw [← hq, ← hz]
        exact map_intCast (algebraMap ℚ F) z
      choose c hc using hQ_coeff_int
      let P : Polynomial ℤ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.X ^ k
      have hP_coeff : ∀ k, P.coeff k = if k ≤ d then c k else 0 := by
        intro k
        simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hk
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk; simp [hbk.symm]
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem
        · apply Finset.sum_eq_zero
          intro b hb
          have hlt : b < d + 1 := Finset.mem_range.mp hb
          have hne : k ≠ b := by omega
          simp [hne]
      have hP_map : P.map (Int.castRingHom F) = Q := by
        apply Polynomial.ext
        intro k
        rw [Polynomial.coeff_map, hP_coeff]
        split_ifs with hk
        · exact hc k
        · symm
          rw [map_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg]; omega)
      have hP_deg : P.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hP_coeff, if_neg (not_le.mpr hk)]
      have hP_ne : P ≠ 0 := by
        intro h0
        have : Q = 0 := by rw [← hP_map, h0, Polynomial.map_zero]
        exact hQ_monic.ne_zero this
      have hP_bound : ∀ k ≤ d, |P.coeff k| ≤ (2 : ℤ) ^ d := by
        intro k hk
        rw [hP_coeff, if_pos hk]
        have hQ_map_C : Q.map F.val.toRingHom =
            ∏ σ ∈ sG, (Polynomial.X - Polynomial.C ((σ x : ℂ))) := by
          simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          rfl
        have hcb := fx22_coeff_bound sG (fun σ : F ≃ₐ[ℚ] F => (σ x : ℂ))
          (fun σ _ => le_of_eq (fx22_norm_conj F h x hx_norm σ)) k
        rw [← hQ_map_C, Polynomial.coeff_map] at hcb
        have hck : F.val.toRingHom (Q.coeff k) = (c k : ℂ) := by
          change ((Q.coeff k : F) : ℂ) = (c k : ℂ)
          rw [← hc k]
          simp
        rw [hck] at hcb
        have hnorm_int : ‖(c k : ℂ)‖ = ((|c k| : ℤ) : ℝ) := by
          rw [Complex.norm_intCast]
          norm_cast
        rw [hnorm_int] at hcb
        have hcast : ((|c k| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ d : ℤ) : ℝ) := by
          simpa [d] using hcb
        exact_mod_cast hcast
      refine Set.mem_biUnion (show P ∈ T from ⟨hP_deg, hP_ne, hP_bound⟩) ?_
      change Polynomial.aeval x P = 0
      have h1 : Polynomial.aeval x P = Q.eval x := by
        rw [← hP_map, Polynomial.aeval_def, Polynomial.eval_map]
        rfl
      rw [h1]
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : F ≃ₐ[ℚ] F)) (by simp)
    refine Set.Finite.subset ?_ hsub
    refine hT_fin.biUnion fun P hP => ?_
    have hP_map_ne : P.map (Int.castRingHom F) ≠ 0 := by
      intro h0
      apply hP.2.1
      exact Polynomial.map_injective (Int.castRingHom F) Int.cast_injective (by simpa using h0)
    have hsub_roots : {x : F | Polynomial.aeval x P = 0} ⊆
        ((P.map (Int.castRingHom F)).roots.toFinset : Set F) := by
      intro x hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_map_ne, Polynomial.IsRoot.def]
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx
    exact (Finset.finite_toSet _).subset hsub_roots
  refine ⟨hS_fin, ?_⟩
  intro x hx_int hx_norm
  have hpow_mem : ∀ k : ℕ, x ^ k ∈ {y : F | IsIntegral ℤ y ∧ ‖(y : ℂ)‖ = 1} := by
    intro k
    refine ⟨hx_int.pow k, ?_⟩
    change ‖((x : ℂ) ^ k)‖ = 1
    rw [norm_pow, hx_norm, one_pow]
  haveI : Finite {y : F | IsIntegral ℤ y ∧ ‖(y : ℂ)‖ = 1} := hS_fin.to_subtype
  obtain ⟨i, j, hij, heq'⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨x ^ k, hpow_mem k⟩ : {y : F | IsIntegral ℤ y ∧ ‖(y : ℂ)‖ = 1}))
  have heq : x ^ i = x ^ j := congrArg Subtype.val heq'
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0] at hx_norm
    simp at hx_norm
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, ?_⟩
    have h1 : x ^ i * x ^ (j - i) = x ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, heq.symm]
    exact mul_left_cancel₀ (pow_ne_zero i hx_ne) h1
  · refine ⟨i - j, ?_⟩
    have h1 : x ^ j * x ^ (i - j) = x ^ j * 1 := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, heq]
    exact mul_left_cancel₀ (pow_ne_zero j hx_ne) h1
