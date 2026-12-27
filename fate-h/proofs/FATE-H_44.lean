import Mathlib

open Polynomial

private lemma dvd_of_pow_sub_one_dvd {q d n : ℕ} (hq : 1 < q) (hd : 0 < d)
    (h : q ^ d - 1 ∣ q ^ n - 1) : d ∣ n := by
  have hq_pos : 0 < q := by omega
  have h1 : ∀ k : ℕ, q ^ d - 1 ∣ q ^ (d * k) - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1_le_d : 1 ≤ q ^ d := Nat.one_le_pow _ _ hq_pos
      have h1_le_dk : 1 ≤ q ^ (d * k) := Nat.one_le_pow _ _ hq_pos
      have hstep : q ^ (d * (k + 1)) - 1 = q ^ d * (q ^ (d * k) - 1) + (q ^ d - 1) := by
        have hm : q ^ (d * (k + 1)) = q ^ d * q ^ (d * k) := by
          rw [mul_add, mul_one, pow_add, mul_comm]
        rw [hm]
        zify [h1_le_d, h1_le_dk, Nat.mul_pos h1_le_d h1_le_dk]
        ring
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right ih _) dvd_rfl
  have hdiv := h1 (n / d)
  have hrem_lt : n % d < d := Nat.mod_lt n hd
  have h1_le_rem : 1 ≤ q ^ (n % d) := Nat.one_le_pow _ _ hq_pos
  have h1_le_dk : 1 ≤ q ^ (d * (n / d)) := Nat.one_le_pow _ _ hq_pos
  have heq : q ^ n - 1 = q ^ (n % d) * (q ^ (d * (n / d)) - 1) + (q ^ (n % d) - 1) := by
    have hsplit : q ^ n = q ^ (n % d) * q ^ (d * (n / d)) := by
      rw [← pow_add, add_comm, Nat.div_add_mod]
    rw [hsplit]
    zify [Nat.mul_pos h1_le_rem h1_le_dk, h1_le_rem, h1_le_dk]
    ring
  have hdvd_rem : q ^ d - 1 ∣ q ^ (n % d) - 1 := by
    rw [heq] at h
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdiv _)).mp h
  have hlt : q ^ (n % d) - 1 < q ^ d - 1 := by
    have hpow_lt : q ^ (n % d) < q ^ d := Nat.pow_lt_pow_right hq hrem_lt
    omega
  have hzero : q ^ (n % d) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_rem hlt
  have hmod : n % d = 0 := by
    by_contra hne
    have hge : q ≤ q ^ (n % d) := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (n % d) := Nat.pow_le_pow_right hq_pos (Nat.pos_of_ne_zero hne)
    omega
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma monic_X_pow_sub_X {F : Type*} [Field F] {m : ℕ} (hm : 1 < m) :
    (X ^ m - X : F[X]).Monic := by
  apply (monic_X_pow m).sub_of_left
  rw [degree_X_pow, degree_X]
  exact_mod_cast hm

private lemma separable_X_pow_card_pow_sub_X {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (hn : 0 < n) :
    (X ^ (Fintype.card F ^ n) - X : F[X]).Separable := by
  have hderiv : derivative (X ^ (Fintype.card F ^ n) - X : F[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X]
    have hcast : ((Fintype.card F ^ n : ℕ) : F) = 0 := by
      push_cast
      rw [FiniteField.cast_card_eq_zero, zero_pow hn.ne']
    rw [hcast, map_zero, zero_mul, zero_sub]
  refine ⟨0, -1, ?_⟩
  rw [hderiv]
  ring

private lemma dvd_X_pow_card_pow_sub_X_iff {F : Type*} [Field F] [Fintype F]
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) {n : ℕ} :
    P ∣ X ^ (Fintype.card F ^ n) - X ↔ P.natDegree ∣ n := by
  classical
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  let q := Fintype.card F
  let L := AdjoinRoot P
  have hP0 : P ≠ 0 := hPi.ne_zero
  let pb := AdjoinRoot.powerBasis hP0
  letI : Fintype L := Fintype.ofEquiv (Fin pb.dim → F) pb.basis.equivFun.symm.toEquiv
  have hcardL : Fintype.card L = q ^ P.natDegree := by
    have h1 : Fintype.card L = Fintype.card (Fin pb.dim → F) :=
      Fintype.card_congr pb.basis.equivFun.toEquiv
    rw [h1, Fintype.card_fun, Fintype.card_fin, AdjoinRoot.powerBasis_dim]
  have hdvd_iff : P ∣ X ^ (q ^ n) - X ↔ (AdjoinRoot.root P) ^ (q ^ n) = AdjoinRoot.root P := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, map_pow, aeval_X, sub_eq_zero]
  rw [hdvd_iff]
  constructor
  · intro hroot
    let p := ringChar F
    haveI : CharP F p := ringChar.charP F
    obtain ⟨m, hp_prime, hq_eq⟩ := FiniteField.card F p
    haveI : Fact p.Prime := ⟨hp_prime⟩
    haveI : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
    have hadd_pow : ∀ k (x y : L), (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro x y
        rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
    let φ : L →+* L :=
      { toFun := fun x => x ^ (p ^ ((m : ℕ) * n))
        map_one' := one_pow _
        map_mul' := fun x y => mul_pow x y _
        map_zero' := zero_pow (pow_ne_zero _ hp_prime.ne_zero)
        map_add' := fun x y => hadd_pow _ x y }
    have hφ_apply : ∀ x : L, φ x = x ^ (q ^ n) := by
      intro x
      change x ^ (p ^ ((m : ℕ) * n)) = x ^ (q ^ n)
      rw [pow_mul, ← hq_eq]
    have hφ_of : φ.comp (algebraMap F L) = algebraMap F L := by
      ext c
      simp only [RingHom.comp_apply, hφ_apply, ← map_pow]
      congr 1
      exact FiniteField.pow_card_pow n c
    have hφ_id : ∀ x : L, φ x = x := by
      intro x
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [← AdjoinRoot.aeval_eq g, aeval_def, Polynomial.hom_eval₂, hφ_of, hφ_apply, hroot]
    have hunits : ∀ u : Lˣ, u ^ (q ^ n - 1) = 1 := by
      intro u
      apply Units.ext
      have h1 : (u : L) ^ (q ^ n) = (u : L) := by
        simpa [hφ_apply] using hφ_id (u : L)
      have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow _ _ Fintype.card_pos
      have h2 : (u : L) ^ (q ^ n - 1) * (u : L) = 1 * (u : L) := by
        rw [← pow_succ, Nat.sub_add_cancel hqn_pos, h1, one_mul]
      simpa using mul_right_cancel₀ u.ne_zero h2
    have hdiv_units : Fintype.card L - 1 ∣ q ^ n - 1 :=
      (FiniteField.forall_pow_eq_one_iff L (q ^ n - 1)).mp hunits
    rw [hcardL] at hdiv_units
    have hq_gt : 1 < q := Fintype.one_lt_card
    have hd_pos : 0 < P.natDegree := by
      by_contra hle
      have hdeg0 : P.natDegree = 0 := by omega
      have hP1 : P = 1 := by
        rw [eq_C_of_natDegree_eq_zero hdeg0]
        have : P.coeff 0 = 1 := by simpa [leadingCoeff, hdeg0] using hPm.leadingCoeff
        rw [this, map_one]
      exact hPi.1 (hP1 ▸ isUnit_one)
    exact dvd_of_pow_sub_one_dvd hq_gt hd_pos hdiv_units
  · rintro ⟨k, hk⟩
    have hqn : q ^ n = Fintype.card L ^ k := by
      rw [hcardL, ← pow_mul, hk]
    rw [hqn]
    exact FiniteField.pow_card_pow k (AdjoinRoot.root P)

/-- Let $k$ be a finite field of size $q$. Show that the number of degree-$19$ monic irreducible
polynomials over $k$ is $\frac{q^{19} - q}{19}$. -/
theorem card_monic_and_irreducible_and_natDegree_eq_19 {F : Type} (q : ℕ) [Field F]
    [Fintype F] (hF : Fintype.card F = q) :
    Nat.card { P : F[X] | P.Monic ∧ Irreducible P ∧ P.natDegree = 19 } =
    (q ^ 19 - q) / 19 := by
  classical
  subst hF
  set q := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hq19_gt : 1 < q ^ 19 := one_lt_pow₀ hq_gt (by norm_num)
  let f : F[X] := X ^ (q ^ 19) - X
  have hf_monic : f.Monic := monic_X_pow_sub_X hq19_gt
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hf_deg : f.natDegree = q ^ 19 := by
    have hlt : (X : F[X]).natDegree < (X ^ (q ^ 19) : F[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      exact hq19_gt
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hf_sep : f.Separable := separable_X_pow_card_pow_sub_X 19 (by norm_num)
  have hf_sqf : Squarefree f := hf_sep.squarefree
  let nf := UniqueFactorizationMonoid.normalizedFactors f
  have hnf_nodup : nf.Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf_ne).mp hf_sqf
  have hnf_monic : ∀ P ∈ nf, P.Monic := by
    intro P hP
    have hPi : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
    have hnorm : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
    exact hnorm ▸ monic_normalize hPi.ne_zero
  have hnf_prod_monic : nf.prod.Monic := by
    have : ∀ s : Multiset F[X], (∀ P ∈ s, P.Monic) → s.prod.Monic := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; exact monic_one
      | cons a s ih =>
        intro hs
        rw [Multiset.prod_cons]
        exact (hs a (Multiset.mem_cons_self a s)).mul
          (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    exact this nf hnf_monic
  have hnf_prod : nf.prod = f := by
    have hassoc : Associated nf.prod f := UniqueFactorizationMonoid.prod_normalizedFactors hf_ne
    have hnorm : normalize nf.prod = normalize f :=
      normalize_eq_normalize_iff.mpr ⟨hassoc.dvd, hassoc.symm.dvd⟩
    rwa [hnf_prod_monic.normalize_eq_self, hf_monic.normalize_eq_self] at hnorm
  have hmem_nf : ∀ P : F[X], P ∈ nf ↔ P.Monic ∧ Irreducible P ∧ (P.natDegree = 1 ∨ P.natDegree = 19) := by
    intro P
    constructor
    · intro hP
      have hPi : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      have hPm : P.Monic := hnf_monic P hP
      have hPdvd : P ∣ f := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      have hdeg_dvd : P.natDegree ∣ 19 :=
        (dvd_X_pow_card_pow_sub_X_iff hPm hPi).mp hPdvd
      have hdeg_cases : P.natDegree = 1 ∨ P.natDegree = 19 :=
        (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hdeg_dvd
      exact ⟨hPm, hPi, hdeg_cases⟩
    · rintro ⟨hPm, hPi, hdeg⟩
      have hdeg_dvd : P.natDegree ∣ 19 := by
        rcases hdeg with h1 | h19
        · rw [h1]; exact one_dvd 19
        · rw [h19]
      have hPdvd : P ∣ f :=
        (dvd_X_pow_card_pow_sub_X_iff hPm hPi).mpr hdeg_dvd
      obtain ⟨Q, hQmem, hQassoc⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf_ne hPi hPdvd
      have hQeq : Q = P := by
        have h1 : normalize P = normalize Q :=
          normalize_eq_normalize_iff.mpr ⟨hQassoc.dvd, hQassoc.symm.dvd⟩
        rw [UniqueFactorizationMonoid.normalize_normalized_factor Q hQmem,
            hPm.normalize_eq_self] at h1
        exact h1.symm
      exact hQeq ▸ hQmem
  let S : Finset F[X] := nf.toFinset
  have hS_val : S.val = nf := Multiset.dedup_eq_self.mpr hnf_nodup
  have hsum_deg : ∑ P ∈ S, P.natDegree = q ^ 19 := by
    have h0 : (0 : F[X]) ∉ nf := UniqueFactorizationMonoid.zero_not_mem_normalizedFactors f
    have h1 : nf.prod.natDegree = (nf.map natDegree).sum := natDegree_multiset_prod nf h0
    rw [hnf_prod, hf_deg] at h1
    change (S.val.map natDegree).sum = q ^ 19
    rw [hS_val, ← h1]
  let S1 := S.filter (fun P => P.natDegree = 1)
  let S19 := S.filter (fun P => P.natDegree = 19)
  have hS_part : ∑ P ∈ S, P.natDegree = ∑ P ∈ S1, P.natDegree + ∑ P ∈ S19, P.natDegree := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun P => P.natDegree = 1)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext P
    simp only [S19, Finset.mem_filter, S, Multiset.mem_toFinset, hmem_nf]
    constructor
    · rintro ⟨⟨hPm, hPi, h1 | h19⟩, hne1⟩
      · exact absurd h1 hne1
      · exact ⟨⟨hPm, hPi, Or.inr h19⟩, h19⟩
    · rintro ⟨⟨hPm, hPi, _⟩, h19⟩
      exact ⟨⟨hPm, hPi, Or.inr h19⟩, by omega⟩
  have hS1_sum : ∑ P ∈ S1, P.natDegree = S1.card := by
    trans ∑ _P ∈ S1, 1
    · apply Finset.sum_congr rfl
      intro P hP
      exact (Finset.mem_filter.mp hP).2
    · simp
  have hS19_sum : ∑ P ∈ S19, P.natDegree = S19.card * 19 := by
    trans ∑ _P ∈ S19, 19
    · apply Finset.sum_congr rfl
      intro P hP
      exact (Finset.mem_filter.mp hP).2
    · simp
  have hS1_eq : S1 = Finset.univ.image (fun c : F => X - C c) := by
    ext P
    simp only [S1, Finset.mem_filter, S, Multiset.mem_toFinset, hmem_nf,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hPm, _, _⟩, hdeg1⟩
      refine ⟨-P.coeff 0, ?_⟩
      have hlin := eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
      have hc1 : P.coeff 1 = 1 := by
        simpa [leadingCoeff, hdeg1] using hPm.leadingCoeff
      rw [hc1, map_one, one_mul] at hlin
      rw [map_neg, sub_neg_eq_add, ← hlin]
    · rintro ⟨c, rfl⟩
      have hm : (X - C c : F[X]).Monic := monic_X_sub_C c
      have hd : (X - C c : F[X]).natDegree = 1 := natDegree_X_sub_C c
      have hd' : (X - C c : F[X]).degree = 1 := degree_X_sub_C c
      have hi : Irreducible (X - C c : F[X]) := hm.irreducible_of_degree_eq_one hd'
      exact ⟨⟨hm, hi, Or.inl hd⟩, hd⟩
  have hS1_card : S1.card = q := by
    rw [hS1_eq, Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro a b hab
      have h0 := congr_arg (fun P : F[X] => P.coeff 0) hab
      simpa using h0
  have hcount : q + S19.card * 19 = q ^ 19 := by
    calc q + S19.card * 19
        = S1.card + S19.card * 19 := by rw [hS1_card]
      _ = ∑ P ∈ S1, P.natDegree + ∑ P ∈ S19, P.natDegree := by rw [hS1_sum, hS19_sum]
      _ = ∑ P ∈ S, P.natDegree := hS_part.symm
      _ = q ^ 19 := hsum_deg
  have hset : ({ P : F[X] | P.Monic ∧ Irreducible P ∧ P.natDegree = 19 } : Set F[X]) =
      (S19 : Set F[X]) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.mem_coe, S19, Finset.mem_filter, S,
      Multiset.mem_toFinset, hmem_nf]
    tauto
  have hcard_eq : Nat.card { P : F[X] | P.Monic ∧ Irreducible P ∧ P.natDegree = 19 } = S19.card := by
    rw [hset]
    have heq : (S19 : Set F[X]) ≃ S19 := Equiv.refl _
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard_eq]
  omega
