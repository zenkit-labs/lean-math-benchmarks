import Mathlib

open MvPolynomial
/--
Let \( R = \mathbb{C}[x_1, \dots, x_n]/(x_1^2 + x_2^2 + \dots + x_n^2) \).
-/
abbrev R (n : ℕ) : Type :=
  MvPolynomial (Fin n) ℂ ⧸ Ideal.span {(∑ i : Fin n, X i ^ 2 : MvPolynomial (Fin n) ℂ)}

private noncomputable abbrev Q (n : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i : Fin n, X i ^ 2

private noncomputable abbrev IQ (n : ℕ) : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span {Q n}

private lemma hhc_of_hom {n m : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous m) (d : ℕ) :
    homogeneousComponent d p = if m = d then p else 0 := by
  rw [homogeneousComponent_of_mem hp]
  by_cases hmd : m = d
  · rw [if_pos hmd.symm, if_pos hmd]
  · rw [if_neg (Ne.symm hmd), if_neg hmd]

private lemma hhc_mul {n : ℕ} (d : ℕ) (p q : MvPolynomial (Fin n) ℂ) :
    homogeneousComponent d (p * q) =
      ∑ ij ∈ Finset.antidiagonal d, homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  induction p using MvPolynomial.induction_on' with
  | h1 a r =>
    induction q using MvPolynomial.induction_on' with
    | h1 b s =>
      rw [monomial_mul]
      have ha : (monomial a r : MvPolynomial (Fin n) ℂ).IsHomogeneous a.degree :=
        isHomogeneous_monomial r rfl
      have hb : (monomial b s : MvPolynomial (Fin n) ℂ).IsHomogeneous b.degree :=
        isHomogeneous_monomial s rfl
      have hab : (monomial (a + b) (r * s) : MvPolynomial (Fin n) ℂ).IsHomogeneous (a.degree + b.degree) := by
        apply isHomogeneous_monomial
        exact Finsupp.degree_add a b
      rw [hhc_of_hom hab d]
      have hsum : ∑ ij ∈ Finset.antidiagonal d,
          homogeneousComponent ij.1 (monomial a r) * homogeneousComponent ij.2 (monomial b s) =
          ∑ ij ∈ Finset.antidiagonal d,
            if ij = (a.degree, b.degree) then monomial (a + b) (r * s) else 0 := by
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [hhc_of_hom ha ij.1, hhc_of_hom hb ij.2]
        by_cases h1 : a.degree = ij.1
        · by_cases h2 : b.degree = ij.2
          · have hij : ij = (a.degree, b.degree) := Prod.ext h1.symm h2.symm
            rw [if_pos h1, if_pos h2, if_pos hij, monomial_mul]
          · have hij : ij ≠ (a.degree, b.degree) := fun he => h2 (congrArg Prod.snd he).symm
            rw [if_pos h1, if_neg h2, if_neg hij, mul_zero]
        · have hij : ij ≠ (a.degree, b.degree) := fun he => h1 (congrArg Prod.fst he).symm
          rw [if_neg h1, if_neg hij, zero_mul]
      rw [hsum, Finset.sum_ite_eq']
      simp only [Finset.mem_antidiagonal]
    | h2 q1 q2 ih1 ih2 =>
      rw [mul_add, map_add, ih1, ih2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [map_add, mul_add]
  | h2 p1 p2 ih1 ih2 =>
    rw [add_mul, map_add, ih1, ih2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [map_add, add_mul]

private lemma hQ_hom (n : ℕ) : (Q n).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  have hX : (X i : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ i
  simpa using hX.pow 2

private lemma hI_hom {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℂ) (hp : p ∈ IQ n) :
    homogeneousComponent d p ∈ IQ n := by
  rw [IQ, Ideal.mem_span_singleton] at hp
  obtain ⟨g, rfl⟩ := hp
  rw [mul_comm, hhc_mul]
  apply Ideal.sum_mem
  intro ij _
  rw [hhc_of_hom (hQ_hom n) ij.2]
  split_ifs
  · exact Ideal.mul_mem_left (IQ n) _ (Ideal.subset_span (Set.mem_singleton (Q n)))
  · rw [mul_zero]
    exact Ideal.zero_mem (IQ n)

private lemma hI_hom1 {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (hp : p ∈ IQ n) :
    homogeneousComponent 1 p = 0 := by
  rw [IQ, Ideal.mem_span_singleton] at hp
  obtain ⟨g, rfl⟩ := hp
  rw [mul_comm, hhc_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  rw [Finset.mem_antidiagonal] at hij
  rw [hhc_of_hom (hQ_hom n) ij.2, if_neg (by omega : 2 ≠ ij.2), mul_zero]

private noncomputable def rproj (n d : ℕ) : R n →+ R n :=
  QuotientAddGroup.lift (IQ n).toAddSubgroup
    ((Ideal.Quotient.mk (IQ n)).toAddMonoidHom.comp (homogeneousComponent d).toAddMonoidHom)
    (fun p hp => by
      change Ideal.Quotient.mk (IQ n) (homogeneousComponent d p) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI_hom d p hp))

private lemma rproj_mk {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    rproj n d (Ideal.Quotient.mk (IQ n) p) = Ideal.Quotient.mk (IQ n) (homogeneousComponent d p) := rfl

private lemma rproj_mul {n : ℕ} (d : ℕ) (x y : R n) :
    rproj n d (x * y) = ∑ ij ∈ Finset.antidiagonal d, rproj n ij.1 x * rproj n ij.2 y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, rproj_mk, hhc_mul, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [map_mul, rproj_mk, rproj_mk]

private lemma exists_rproj_bound {n : ℕ} (x : R n) : ∃ N : ℕ, ∀ d > N, rproj n d x = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨p.totalDegree, fun d hd => ?_⟩
  rw [rproj_mk, homogeneousComponent_eq_zero d p hd, map_zero]

private lemma sum_rproj {n : ℕ} (x : R n) (N : ℕ) (hN : ∀ d > N, rproj n d x = 0) :
    x = ∑ d ∈ Finset.range (N + 1), rproj n d x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let M := max N p.totalDegree
  have hp_sum : p = ∑ d ∈ Finset.range (M + 1), homogeneousComponent d p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    apply Finset.sum_subset
    · intro d hd
      simp only [Finset.mem_range] at hd ⊢
      omega
    · intro d _ hd
      simp only [Finset.mem_range, not_lt] at hd
      exact homogeneousComponent_eq_zero d p (by omega)
  have hx_sum : Ideal.Quotient.mk (IQ n) p =
      ∑ d ∈ Finset.range (M + 1), rproj n d (Ideal.Quotient.mk (IQ n) p) := by
    conv_lhs => rw [hp_sum]
    rw [map_sum]
    rfl
  conv_lhs => rw [hx_sum]
  symm
  apply Finset.sum_subset
  · intro d hd
    simp only [Finset.mem_range] at hd ⊢
    omega
  · intro d _ hd
    simp only [Finset.mem_range, not_lt] at hd
    exact hN d (by omega)

section
open Classical

private noncomputable def rdeg {n : ℕ} (x : R n) : ℕ :=
  Nat.find (exists_rproj_bound x)

private lemma rproj_gt_rdeg {n : ℕ} (x : R n) {d : ℕ} (hd : d > rdeg x) : rproj n d x = 0 :=
  Nat.find_spec (exists_rproj_bound x) d hd

private lemma rdeg_le {n : ℕ} {x : R n} {k : ℕ} (hk : ∀ d > k, rproj n d x = 0) : rdeg x ≤ k :=
  Nat.find_min' (exists_rproj_bound x) hk

end

private lemma rproj_rdeg_ne_zero {n : ℕ} {x : R n} (hx : x ≠ 0) : rproj n (rdeg x) x ≠ 0 := by
  intro h0
  rcases Nat.eq_zero_or_pos (rdeg x) with hz | hpos
  · have hall : ∀ d, rproj n d x = 0 := fun d => by
      by_cases hd : d = 0
      · subst hd; rwa [hz] at h0
      · exact rproj_gt_rdeg x (by omega)
    have hsum := sum_rproj x 0 (fun d _ => hall d)
    simp only [zero_add, Finset.sum_range_one, hall 0] at hsum
    exact hx hsum
  · have hmin : ¬ ∀ d > rdeg x - 1, rproj n d x = 0 := by
      intro hall
      have hle := rdeg_le hall
      omega
    push_neg at hmin
    obtain ⟨d, hd, hne⟩ := hmin
    have hd_cases : d = rdeg x ∨ d > rdeg x := by omega
    rcases hd_cases with rfl | hgt
    · exact hne h0
    · exact hne (rproj_gt_rdeg x hgt)

private lemma rdeg_mul {n : ℕ} [IsDomain (R n)] {x y : R n} (hx : x ≠ 0) (hy : y ≠ 0) :
    rdeg (x * y) = rdeg x + rdeg y := by
  have hgt : ∀ d > rdeg x + rdeg y, rproj n d (x * y) = 0 := by
    intro d hd
    rw [rproj_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : ij.1 > rdeg x
    · rw [rproj_gt_rdeg x h1, zero_mul]
    · rw [rproj_gt_rdeg y (by omega), mul_zero]
  have hne : rproj n (rdeg x + rdeg y) (x * y) ≠ 0 := by
    rw [rproj_mul, Finset.sum_eq_single (rdeg x, rdeg y)]
    · exact mul_ne_zero (rproj_rdeg_ne_zero hx) (rproj_rdeg_ne_zero hy)
    · intro ij hij hneq
      rw [Finset.mem_antidiagonal] at hij
      by_cases h1 : ij.1 > rdeg x
      · rw [rproj_gt_rdeg x h1, zero_mul]
      · have h2 : ij.2 > rdeg y := by
          by_contra h2'
          apply hneq
          exact Prod.ext (by omega) (by omega)
        rw [rproj_gt_rdeg y h2, mul_zero]
    · intro hnot
      have hmem : (rdeg x, rdeg y) ∈ Finset.antidiagonal (rdeg x + rdeg y) :=
        Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem hnot
  have hle : rdeg (x * y) ≤ rdeg x + rdeg y := rdeg_le hgt
  have hge : rdeg x + rdeg y ≤ rdeg (x * y) := by
    by_contra hlt
    push_neg at hlt
    exact hne (rproj_gt_rdeg (x * y) hlt)
  omega

private lemma rdeg_one (n : ℕ) : rdeg (1 : R n) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply rdeg_le
  intro d hd
  have h1eq : (1 : R n) = Ideal.Quotient.mk (IQ n) (1 : MvPolynomial (Fin n) ℂ) :=
    (map_one (Ideal.Quotient.mk (IQ n))).symm
  rw [h1eq, rproj_mk, hhc_of_hom (isHomogeneous_one (Fin n) ℂ) d, if_neg (by omega : 0 ≠ d), map_zero]

private lemma eq_mk_C_of_rdeg_zero {n : ℕ} {x : R n} (hx : rdeg x = 0) :
    ∃ c : ℂ, x = Ideal.Quotient.mk (IQ n) (C c) := by
  have hx0 : x = rproj n 0 x := by
    have hsum := sum_rproj x 0 (fun d hd => rproj_gt_rdeg x (by omega))
    simpa only [zero_add, Finset.sum_range_one] using hsum
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨coeff 0 p, ?_⟩
  rw [hx0, rproj_mk, homogeneousComponent_zero]

private lemma isUnit_of_rdeg_zero {n : ℕ} {x : R n} (hx : x ≠ 0) (h0 : rdeg x = 0) : IsUnit x := by
  obtain ⟨c, rfl⟩ := eq_mk_C_of_rdeg_zero h0
  have hc : c ≠ 0 := fun hc0 => hx (by rw [hc0, map_zero, map_zero])
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (IQ n) (C c⁻¹), ?_⟩
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]

private lemma mk_hom1_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous 1)
    (hp0 : p ≠ 0) : (Ideal.Quotient.mk (IQ n) p : R n) ≠ 0 := by
  intro hmk
  have hpI := Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have h1 := hI_hom1 p hpI
  rw [hhc_of_hom hp 1, if_pos rfl] at h1
  exact hp0 h1

private lemma rdeg_hom1 {n : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous 1) (hp0 : p ≠ 0) :
    rdeg (Ideal.Quotient.mk (IQ n) p : R n) = 1 := by
  have hgt : ∀ d > 1, rproj n d (Ideal.Quotient.mk (IQ n) p) = 0 := by
    intro d hd
    rw [rproj_mk, hhc_of_hom hp d, if_neg (by omega : 1 ≠ d), map_zero]
  have hne : rproj n 1 (Ideal.Quotient.mk (IQ n) p) ≠ 0 := by
    rw [rproj_mk, hhc_of_hom hp 1, if_pos rfl]
    exact mk_hom1_ne_zero hp hp0
  have hle : rdeg (Ideal.Quotient.mk (IQ n) p : R n) ≤ 1 := rdeg_le hgt
  have hge : 1 ≤ rdeg (Ideal.Quotient.mk (IQ n) p : R n) := by
    by_contra hlt
    push_neg at hlt
    exact hne (rproj_gt_rdeg _ hlt)
  omega

private lemma irred_hom1 {n : ℕ} [IsDomain (R n)] {p : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous 1) (hp0 : p ≠ 0) :
    Irreducible (Ideal.Quotient.mk (IQ n) p : R n) := by
  have hdeg1 := rdeg_hom1 hp hp0
  have hne0 := mk_hom1_ne_zero hp hp0
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy; exact zero_ne_one hy
    have hmul := rdeg_mul hne0 hy0
    rw [hy, rdeg_one, hdeg1] at hmul
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h0 => hne0 (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hne0 (by rw [hab, h0, mul_zero])
    have hmul := rdeg_mul ha0 hb0
    rw [← hab, hdeg1] at hmul
    have hcases : rdeg a = 0 ∨ rdeg b = 0 := by omega
    rcases hcases with ha | hb
    · exact Or.inl (isUnit_of_rdeg_zero ha0 ha)
    · exact Or.inr (isUnit_of_rdeg_zero hb0 hb)

private lemma dvd_hom1 {n : ℕ} [IsDomain (R n)] {p q : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous 1) (hq : q.IsHomogeneous 1) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hdvd : (Ideal.Quotient.mk (IQ n) p : R n) ∣ Ideal.Quotient.mk (IQ n) q) :
    ∃ c : ℂ, q = C c * p := by
  obtain ⟨y, hy⟩ := hdvd
  have hp_ne := mk_hom1_ne_zero hp hp0
  have hq_ne := mk_hom1_ne_zero hq hq0
  have hy0 : y ≠ 0 := fun h0 => hq_ne (by rw [hy, h0, mul_zero])
  have hmul := rdeg_mul hp_ne hy0
  rw [← hy, rdeg_hom1 hp hp0, rdeg_hom1 hq hq0] at hmul
  have hy_deg : rdeg y = 0 := by omega
  obtain ⟨c, rfl⟩ := eq_mk_C_of_rdeg_zero hy_deg
  refine ⟨c, ?_⟩
  have hmem : q - C c * p ∈ IQ n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hy, mul_comm, sub_self]
  have hhom_diff : (q - C c * p).IsHomogeneous 1 := by
    rw [sub_eq_add_neg]
    have hneg : (-(C c * p)).IsHomogeneous 1 := by
      have h1 := hp.C_mul (-c)
      rwa [map_neg, neg_mul] at h1
    exact hq.add hneg
  have h0 := hI_hom1 (q - C c * p) hmem
  rw [hhc_of_hom hhom_diff 1, if_pos rfl] at h0
  exact sub_eq_zero.mp h0

private lemma my_coeff_single_X {n : ℕ} (i j : Fin n) :
    coeff (Finsupp.single i 1) (X j : MvPolynomial (Fin n) ℂ) = if j = i then 1 else 0 := by
  rw [coeff_X']
  by_cases h : j = i
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg]
    intro heq
    have h1 := congrArg (fun f : Fin n →₀ ℕ => f j) heq
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm h)] at h1
    exact one_ne_zero h1

private lemma alg_id3 {A : Type*} [CommRing A] (x0 x1 x2 i : A) :
    x2 * x2 - (x0 + i * x1) * -(x0 - i * x1) = x0 ^ 2 - (i * i) * x1 ^ 2 + x2 ^ 2 := by ring

private lemma alg_id4 {A : Type*} [CommRing A] (x0 x1 x2 x3 i : A) :
    (x2 + i * x3) * (x2 - i * x3) - (x0 + i * x1) * -(x0 - i * x1) =
      x0 ^ 2 - (i * i) * x1 ^ 2 + x2 ^ 2 - (i * i) * x3 ^ 2 := by ring

/--
Let \( R = \mathbb{C}[x_1, \dots, x_n]/(x_1^2 + x_2^2 + \dots + x_n^2) \).
Then \( R \) is not a unique factorization domain for \( n = 3 \) or \( 4 \).-/
theorem not_UFD_of_3_or_4 (n : ℕ) (h : n = 3 ∨ n = 4) [IsDomain (R n)] :
    ¬ UniqueFactorizationMonoid (R n) := by
  intro hUFD
  rcases h with rfl | rfl
  · let mk : MvPolynomial (Fin 3) ℂ →+* R 3 := Ideal.Quotient.mk (IQ 3)
    let p : MvPolynomial (Fin 3) ℂ := X 0 + C Complex.I * X 1
    let r : MvPolynomial (Fin 3) ℂ := X 0 - C Complex.I * X 1
    let q : MvPolynomial (Fin 3) ℂ := X 2
    have hp_hom : p.IsHomogeneous 1 :=
      (isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul Complex.I)
    have hq_hom : q.IsHomogeneous 1 := isHomogeneous_X ℂ 2
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1 := congrArg (coeff (Finsupp.single (0 : Fin 3) 1)) h0
      simp only [p, coeff_add, coeff_C_mul, coeff_zero] at h1
      rw [my_coeff_single_X, my_coeff_single_X, if_pos rfl, if_neg (by decide : (1 : Fin 3) ≠ 0),
        mul_zero, add_zero] at h1
      exact one_ne_zero h1
    have hq_ne : q ≠ 0 := by
      intro h0
      have h1 := congrArg (coeff (Finsupp.single (2 : Fin 3) 1)) h0
      simp only [q, coeff_zero] at h1
      rw [my_coeff_single_X, if_pos rfl] at h1
      exact one_ne_zero h1
    have hprime : Prime (mk p) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (irred_hom1 hp_hom hp_ne)
    have hdvd_sq : mk p ∣ mk q * mk q := by
      refine ⟨mk (-r), ?_⟩
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      rw [Ideal.Quotient.eq_zero_iff_mem, IQ, Ideal.mem_span_singleton]
      refine ⟨1, ?_⟩
      simp only [Q, p, r, q, Fin.sum_univ_three, mul_one]
      have hI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      rw [alg_id3, hI2, neg_mul, one_mul, sub_neg_eq_add]
    have hdvd_q : mk p ∣ mk q := by
      rcases hprime.dvd_or_dvd hdvd_sq with h1 | h1 <;> exact h1
    obtain ⟨c, hc⟩ := dvd_hom1 hp_hom hq_hom hp_ne hq_ne hdvd_q
    have h1 := congrArg (coeff (Finsupp.single (2 : Fin 3) 1)) hc
    simp only [p, q, coeff_add, coeff_C_mul] at h1
    rw [my_coeff_single_X, my_coeff_single_X, my_coeff_single_X,
      if_pos rfl, if_neg (by decide : (0 : Fin 3) ≠ 2), if_neg (by decide : (1 : Fin 3) ≠ 2),
      mul_zero, add_zero, mul_zero] at h1
    exact one_ne_zero h1
  · let mk : MvPolynomial (Fin 4) ℂ →+* R 4 := Ideal.Quotient.mk (IQ 4)
    let p : MvPolynomial (Fin 4) ℂ := X 0 + C Complex.I * X 1
    let r : MvPolynomial (Fin 4) ℂ := X 0 - C Complex.I * X 1
    let q₁ : MvPolynomial (Fin 4) ℂ := X 2 + C Complex.I * X 3
    let q₂ : MvPolynomial (Fin 4) ℂ := X 2 - C Complex.I * X 3
    have hp_hom : p.IsHomogeneous 1 :=
      (isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul Complex.I)
    have hq₁_hom : q₁.IsHomogeneous 1 :=
      (isHomogeneous_X ℂ 2).add ((isHomogeneous_X ℂ 3).C_mul Complex.I)
    have hq₂_hom : q₂.IsHomogeneous 1 := by
      have hq2eq : q₂ = X 2 + C (-Complex.I) * X 3 := by
        simp only [q₂, map_neg, neg_mul, sub_eq_add_neg]
      rw [hq2eq]
      exact (isHomogeneous_X ℂ 2).add ((isHomogeneous_X ℂ 3).C_mul (-Complex.I))
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1 := congrArg (coeff (Finsupp.single (0 : Fin 4) 1)) h0
      simp only [p, coeff_add, coeff_C_mul, coeff_zero] at h1
      rw [my_coeff_single_X, my_coeff_single_X, if_pos rfl, if_neg (by decide : (1 : Fin 4) ≠ 0),
        mul_zero, add_zero] at h1
      exact one_ne_zero h1
    have hq₁_ne : q₁ ≠ 0 := by
      intro h0
      have h1 := congrArg (coeff (Finsupp.single (2 : Fin 4) 1)) h0
      simp only [q₁, coeff_add, coeff_C_mul, coeff_zero] at h1
      rw [my_coeff_single_X, my_coeff_single_X, if_pos rfl, if_neg (by decide : (3 : Fin 4) ≠ 2),
        mul_zero, add_zero] at h1
      exact one_ne_zero h1
    have hq₂_ne : q₂ ≠ 0 := by
      intro h0
      have h1 := congrArg (coeff (Finsupp.single (2 : Fin 4) 1)) h0
      simp only [q₂, coeff_sub, coeff_C_mul, coeff_zero] at h1
      rw [my_coeff_single_X, my_coeff_single_X, if_pos rfl, if_neg (by decide : (3 : Fin 4) ≠ 2),
        mul_zero, sub_zero] at h1
      exact one_ne_zero h1
    have hprime : Prime (mk p) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (irred_hom1 hp_hom hp_ne)
    have hdvd_prod : mk p ∣ mk q₁ * mk q₂ := by
      refine ⟨mk (-r), ?_⟩
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      rw [Ideal.Quotient.eq_zero_iff_mem, IQ, Ideal.mem_span_singleton]
      refine ⟨1, ?_⟩
      simp only [Q, p, r, q₁, q₂, Fin.sum_univ_four, mul_one]
      have hI2 : (C Complex.I : MvPolynomial (Fin 4) ℂ) * C Complex.I = -1 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      rw [alg_id4, hI2]
      simp only [neg_mul, one_mul, sub_neg_eq_add]
    rcases hprime.dvd_or_dvd hdvd_prod with h1 | h2
    · obtain ⟨c, hc⟩ := dvd_hom1 hp_hom hq₁_hom hp_ne hq₁_ne h1
      have h3 := congrArg (coeff (Finsupp.single (2 : Fin 4) 1)) hc
      simp only [p, q₁, coeff_add, coeff_C_mul] at h3
      rw [my_coeff_single_X, my_coeff_single_X, my_coeff_single_X, my_coeff_single_X,
        if_pos rfl, if_neg (by decide : (3 : Fin 4) ≠ 2),
        if_neg (by decide : (0 : Fin 4) ≠ 2), if_neg (by decide : (1 : Fin 4) ≠ 2)] at h3
      simp only [mul_zero, add_zero] at h3
      exact one_ne_zero h3
    · obtain ⟨c, hc⟩ := dvd_hom1 hp_hom hq₂_hom hp_ne hq₂_ne h2
      have h3 := congrArg (coeff (Finsupp.single (2 : Fin 4) 1)) hc
      simp only [p, q₂, coeff_add, coeff_sub, coeff_C_mul] at h3
      rw [my_coeff_single_X, my_coeff_single_X, my_coeff_single_X, my_coeff_single_X,
        if_pos rfl, if_neg (by decide : (3 : Fin 4) ≠ 2),
        if_neg (by decide : (0 : Fin 4) ≠ 2), if_neg (by decide : (1 : Fin 4) ≠ 2)] at h3
      simp only [mul_zero, sub_zero, add_zero] at h3
      exact one_ne_zero h3
