import Mathlib

open RingTheory

section
open scoped Pointwise

/-! ### Part 1: Prime avoidance (coset & one non-prime) -/

private lemma prime_avoidance_one_nonprime {R : Type*} [CommRing R]
    {I J : Ideal R} {S : Finset (Ideal R)}
    (hprime : ∀ Q ∈ S, Q.IsPrime)
    (hJ : ¬ I ≤ J) (hS : ∀ Q ∈ S, ¬ I ≤ Q) :
    ∃ x ∈ I, x ∉ J ∧ ∀ Q ∈ S, x ∉ Q := by
  classical
  by_contra h
  push_neg at h
  let T : Finset (Option (Ideal R)) := insert none (S.image some)
  let f : Option (Ideal R) → Ideal R := fun o => o.elim J id
  have hsub : (I : Set R) ⊆ ⋃ o ∈ T, (f o : Set R) := by
    intro x hx
    by_cases hxJ : x ∈ J
    · exact Set.mem_biUnion (Finset.mem_insert_self none _) hxJ
    · obtain ⟨Q, hQS, hxQ⟩ := h x hx hxJ
      exact Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hQS)) hxQ
  have hTprime : ∀ o ∈ T, o ≠ none → o ≠ none → (f o).IsPrime := by
    intro o ho hne _
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact (hne rfl).elim
    · rcases Finset.mem_image.mp ho' with ⟨Q, hQS, rfl⟩
      exact hprime Q hQS
  obtain ⟨o, hoT, hIo⟩ := (Ideal.subset_union_prime none none hTprime).mp hsub
  rcases Finset.mem_insert.mp hoT with rfl | ho'
  · exact hJ hIo
  · rcases Finset.mem_image.mp ho' with ⟨Q, hQS, rfl⟩
    exact hS Q hQS hIo

private lemma prime_avoidance_coset {R : Type*} [CommRing R]
    {I : Ideal R} {a : R} {S : Finset (Ideal R)}
    (hprime : ∀ Q ∈ S, Q.IsPrime)
    (havoid : ∀ Q ∈ S, ¬ (Ideal.span {a} ⊔ I ≤ Q)) :
    ∃ x ∈ I, ∀ Q ∈ S, a + x ∉ Q := by
  classical
  let M : Finset (Ideal R) := S.filter (fun Q => ∀ Q' ∈ S, Q ≤ Q' → Q = Q')
  have hcover : ∀ Q ∈ S, ∃ Q' ∈ M, Q ≤ Q' := by
    intro Q hQ
    let U := S.filter (fun Q' => Q ≤ Q')
    have hU : U.Nonempty := ⟨Q, Finset.mem_filter.mpr ⟨hQ, le_rfl⟩⟩
    obtain ⟨Q', hQ'U, hmax⟩ := Finset.exists_maximal U hU
    refine ⟨Q', Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hQ'U).1, ?_⟩,
      (Finset.mem_filter.mp hQ'U).2⟩
    intro Q'' hQ''S hle
    have hQ''U : Q'' ∈ U :=
      Finset.mem_filter.mpr ⟨hQ''S, le_trans (Finset.mem_filter.mp hQ'U).2 hle⟩
    by_contra hne
    exact hmax Q'' hQ''U (lt_of_le_of_ne hle hne)
  suffices hM : ∃ x ∈ I, ∀ Q ∈ M, a + x ∉ Q by
    rcases hM with ⟨x, hxI, hxM⟩
    refine ⟨x, hxI, fun Q hQS hmem => ?_⟩
    obtain ⟨Q', hQ'M, hle⟩ := hcover Q hQS
    exact hxM Q' hQ'M (hle hmem)
  let M1 : Finset (Ideal R) := M.filter (fun Q => a ∈ Q)
  let M2 : Finset (Ideal R) := M.filter (fun Q => a ∉ Q)
  by_cases hM1 : M1 = ∅
  · refine ⟨0, I.zero_mem, fun Q hQM hmem => ?_⟩
    rw [add_zero] at hmem
    have : Q ∈ M1 := Finset.mem_filter.mpr ⟨hQM, hmem⟩
    rw [hM1] at this
    exact Finset.not_mem_empty Q this
  · let J : Ideal R := I ⊓ M2.inf id
    have hJ_avoid : ∀ Q ∈ M1, ¬ J ≤ Q := by
      intro Q hQM1 hJQ
      have hQM : Q ∈ M := (Finset.mem_filter.mp hQM1).1
      have hQS : Q ∈ S := (Finset.mem_filter.mp hQM).1
      have haQ : a ∈ Q := (Finset.mem_filter.mp hQM1).2
      have hQp : Q.IsPrime := hprime Q hQS
      rcases hQp.inf_le.mp hJQ with hIQ | hM2Q
      · apply havoid Q hQS
        refine sup_le ?_ hIQ
        rw [Ideal.span_singleton_le_iff_mem]
        exact haQ
      · obtain ⟨Q', hQ'M2, hQ'Q⟩ := (hQp.inf_le' (s := M2) (f := id)).mp hM2Q
        have hQ'M : Q' ∈ M := (Finset.mem_filter.mp hQ'M2).1
        have haQ' : a ∉ Q' := (Finset.mem_filter.mp hQ'M2).2
        have hEq : Q' = Q := (Finset.mem_filter.mp hQ'M).2 Q hQS hQ'Q
        exact haQ' (hEq ▸ haQ)
    have hJ_sub : ¬ ((J : Set R) ⊆ ⋃ Q ∈ M1, (Q : Set R)) := by
      intro hsub
      obtain ⟨Q0, _⟩ := Finset.nonempty_iff_ne_empty.mpr hM1
      obtain ⟨Q, hQM1, hJQ⟩ :=
        (Ideal.subset_union_prime Q0 Q0 (fun Q hQ _ _ =>
          hprime Q (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1)).mp hsub
      exact hJ_avoid Q hQM1 hJQ
    rw [Set.not_subset] at hJ_sub
    obtain ⟨x, hxJ, hxnot⟩ := hJ_sub
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hxnot
    refine ⟨x, hxJ.1, fun Q hQM hmem => ?_⟩
    by_cases haQ : a ∈ Q
    · have hQM1 : Q ∈ M1 := Finset.mem_filter.mpr ⟨hQM, haQ⟩
      have hxQ : x ∈ Q := by
        have := Q.sub_mem hmem haQ
        simpa using this
      exact hxnot Q hQM1 hxQ
    · have hQM2 : Q ∈ M2 := Finset.mem_filter.mpr ⟨hQM, haQ⟩
      have hxQ : x ∈ Q := (Finset.inf_le (f := id) hQM2) hxJ.2
      have haQ' : a ∈ Q := by
        have := Q.sub_mem hmem hxQ
        simpa using this
      exact haQ haQ'

/-! ### Part 2: Finiteness of associatedPrimes and Krull's Intersection Theorem -/

private lemma associatedPrimes_quot_inf_primary {A : Type*} [CommRing A] [IsNoetherianRing A]
    (s : Finset (Ideal A)) (hprim : ∀ q ∈ s, q.IsPrimary)
    (P : Ideal A) (hP : IsAssociatedPrime P (A ⧸ s.inf id)) :
    ∃ q ∈ s, P = q.radical := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    simp only [Finset.inf_empty] at hP
    haveI : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact (not_isAssociatedPrime_of_subsingleton hP).elim
  | @insert q s _ ih =>
    have hq_prim : q.IsPrimary := hprim q (Finset.mem_insert_self q s)
    have hs_prim : ∀ q' ∈ s, q'.IsPrimary := fun q' hq' => hprim q' (Finset.mem_insert_of_mem hq')
    set I : Ideal A := s.inf id
    have hinf : (insert q s).inf id = q ⊓ I := Finset.inf_insert
    rw [hinf] at hP
    rcases hP with ⟨hPp, ⟨xbar, hPeq⟩⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    have hmemP : ∀ a : A, a ∈ P ↔ a * x ∈ q ⊓ I := by
      intro a
      rw [hPeq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      change Ideal.Quotient.mk (q ⊓ I) (a * x) = 0 ↔ a * x ∈ q ⊓ I
      exact Ideal.Quotient.eq_zero_iff_mem
    by_cases hex : ∃ r : A, r * x ∈ q ∧ r * x ∉ I
    · rcases hex with ⟨r, hrq, hrI⟩
      have hrP : r ∉ P := fun hr => hrI ((hmemP r).mp hr).2
      have hPI : IsAssociatedPrime P (A ⧸ I) := by
        refine ⟨hPp, ⟨Ideal.Quotient.mk I (r * x), ?_⟩⟩
        ext a
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        change a ∈ P ↔ Ideal.Quotient.mk I (a * (r * x)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        constructor
        · intro ha
          have hax : a * x ∈ q ⊓ I := (hmemP a).mp ha
          rw [mul_left_comm]
          exact I.mul_mem_left r hax.2
        · intro harx
          have h1 : (a * r) * x ∈ q ⊓ I :=
            ⟨by rw [mul_assoc]; exact q.mul_mem_left a hrq, by rwa [mul_assoc]⟩
          have harP : a * r ∈ P := (hmemP (a * r)).mpr h1
          exact (hPp.mem_or_mem harP).resolve_right hrP
      obtain ⟨q', hq's, hPq'⟩ := ih hs_prim P hPI
      exact ⟨q', Finset.mem_insert_of_mem hq's, hPq'⟩
    · push_neg at hex
      have hPq : IsAssociatedPrime P (A ⧸ q) := by
        refine ⟨hPp, ⟨Ideal.Quotient.mk q x, ?_⟩⟩
        ext a
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        change a ∈ P ↔ Ideal.Quotient.mk q (a * x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        constructor
        · intro ha; exact ((hmemP a).mp ha).1
        · intro haq; exact (hmemP a).mpr ⟨haq, hex a haq⟩
      exact ⟨q, Finset.mem_insert_self q s, IsAssociatedPrime.eq_radical hq_prim hPq⟩

private lemma associatedPrimes_finite {A : Type*} [CommRing A] [IsNoetherianRing A] :
    (associatedPrimes A A).Finite := by
  classical
  obtain ⟨s, hs_eq, hs_prim⟩ := Ideal.isLasker (R := A) (⊥ : Ideal A)
  refine (s.image Ideal.radical).finite_toSet.subset ?_
  intro P hP
  have e : A ≃ₗ[A] (A ⧸ s.inf id) := by
    rw [hs_eq]
    exact (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  have hPq : IsAssociatedPrime P (A ⧸ s.inf id) :=
    (LinearEquiv.isAssociatedPrime_iff e).mp hP
  obtain ⟨q, hqs, rfl⟩ := associatedPrimes_quot_inf_primary s hs_prim P hPq
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Ideal.radical hqs)

private lemma krull_intersection {A : Type*} [CommRing A] [IsNoetherianRing A] (P : Ideal A) :
    ∃ c ∈ P, ∀ x ∈ (⨅ n : ℕ, P ^ n : Ideal A), (1 - c) * x = 0 := by
  let J : Ideal A := ⨅ n : ℕ, P ^ n
  let F : P.Filtration A := Ideal.stableFiltration P (⊤ : Submodule A A)
  have hF : F.Stable := Ideal.stableFiltration_stable P ⊤
  have hFJ : (F ⊓ Ideal.trivialFiltration P J).Stable := hF.inter_right (Ideal.trivialFiltration P J)
  obtain ⟨n₀, hn₀⟩ := hFJ.exists_pow_smul_eq
  have hFN : ∀ k : ℕ, (F ⊓ Ideal.trivialFiltration P J).N k = J := by
    intro k
    change (P ^ k • (⊤ : Ideal A)) ⊓ J = J
    rw [smul_eq_mul, Ideal.mul_top, inf_eq_right]
    exact iInf_le (fun n : ℕ => P ^ n) k
  have hJ_le : J ≤ P • J := by
    have h1 := hn₀ 1
    rw [hFN (n₀ + 1), hFN n₀, pow_one] at h1
    exact le_of_eq h1
  have hJ_fg : J.FG := IsNoetherian.noetherian J
  obtain ⟨r, hrP, hrJ⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P J hJ_fg hJ_le
  refine ⟨1 - r, ?_, fun x hx => ?_⟩
  · have := P.neg_mem hrP
    simpa [neg_sub] using this
  · have hsub : (1 - (1 - r)) = r := by ring
    rw [hsub]
    exact hrJ x hx

/-! ### Part 3: Prime height under localization and quotient -/

private lemma height_eq_height_Iic {α : Type*} [Preorder α] (x : α) :
    Order.height x = Order.height (⟨x, le_rfl⟩ : {y : α // y ≤ x}) := by
  apply le_antisymm
  · apply Order.height_le
    intro p hp
    let q : LTSeries {y : α // y ≤ x} :=
      { length := p.length
        toFun := fun i => ⟨p i, hp ▸ p.monotone (Fin.le_last i)⟩
        step := fun i => p.step i }
    have hqlast : q.last = ⟨x, le_rfl⟩ := Subtype.ext hp
    have h1 := Order.length_le_height_last (p := q)
    rw [hqlast] at h1
    exact h1
  · apply Order.height_le
    intro q hq
    let p : LTSeries α :=
      { length := q.length
        toFun := fun i => (q i).1
        step := fun i => q.step i }
    have hplast : p.last = x := congrArg Subtype.val hq
    have h1 := Order.length_le_height_last (p := p)
    rw [hplast] at h1
    exact h1

private lemma comap_map_mk_of_le {A : Type*} [CommRing A] {I J : Ideal A} (hIJ : I ≤ J) :
    (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = J := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective] at hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact J.add_mem ha (hIJ (Ideal.Quotient.eq_zero_iff_mem.mp hb))
  · exact Ideal.le_comap_map

private lemma map_isPrime_mk {A : Type*} [CommRing A] {I P : Ideal A} [P.IsPrime] (hIP : I ≤ P) :
    (P.map (Ideal.Quotient.mk I)).IsPrime := by
  have hcm := comap_map_mk_of_le hIP
  refine ⟨?_, ?_⟩
  · intro htop
    have : P = ⊤ := by rw [← hcm, htop, Ideal.comap_top]
    exact Ideal.IsPrime.ne_top inferInstance this
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul] at hxy
    have hab : a * b ∈ P := hcm ▸ hxy
    rcases Ideal.IsPrime.mem_or_mem inferInstance hab with ha | hb
    · exact Or.inl (Ideal.mem_map_of_mem _ ha)
    · exact Or.inr (Ideal.mem_map_of_mem _ hb)

private lemma map_isMaximal_mk {A : Type*} [CommRing A] {I m : Ideal A}
    (hIm : I ≤ m) (hm : m.IsMaximal) : (m.map (Ideal.Quotient.mk I)).IsMaximal := by
  have hcm := comap_map_mk_of_le hIm
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have : (1 : A) ∈ m := by
      have h1' : Ideal.Quotient.mk I 1 ∈ m.map (Ideal.Quotient.mk I) := by simpa using h1
      exact hcm ▸ h1'
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m this isUnit_one)
  · intro J x hle hxnot hxJ
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ham : a ∉ m := fun ha => hxnot (Ideal.mem_map_of_mem _ ha)
    have hcm_le : m ≤ J.comap (Ideal.Quotient.mk I) := by
      rw [← hcm]
      exact Ideal.comap_mono hle
    have htopJ : J.comap (Ideal.Quotient.mk I) = ⊤ := by
      by_contra hne
      have hEq : m = J.comap (Ideal.Quotient.mk I) := hm.eq_of_le hne hcm_le
      exact ham (hEq ▸ hxJ)
    have h1' : (1 : A) ∈ J.comap (Ideal.Quotient.mk I) := htopJ ▸ Submodule.mem_top
    simpa using h1'

private def quotientPrimeOrderIso {A : Type*} [CommRing A] (I : Ideal A) :
    PrimeSpectrum (A ⧸ I) ≃o {p : PrimeSpectrum A // I ≤ p.asIdeal} where
  toFun q := ⟨⟨q.asIdeal.comap (Ideal.Quotient.mk I), q.isPrime.comap _⟩, by
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.asIdeal.zero_mem⟩
  invFun p := ⟨p.1.asIdeal.map (Ideal.Quotient.mk I),
    @map_isPrime_mk A _ I p.1.asIdeal p.1.isPrime p.2⟩
  left_inv q := by
    ext x
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q.asIdeal ▸ Iff.rfl
  right_inv p := by
    apply Subtype.ext
    ext x
    have := comap_map_mk_of_le p.2
    exact this ▸ Iff.rfl
  map_rel_iff' := by
    intro q1 q2
    constructor
    · intro h
      change q1.asIdeal ≤ q2.asIdeal
      rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q1.asIdeal,
          ← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q2.asIdeal]
      exact Ideal.map_mono h
    · intro h
      exact Ideal.comap_mono h

private lemma primeHeight_localization_atPrime {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)).primeHeight = P.primeHeight := by
  let e1 := IsLocalization.orderIsoOfPrime P.primeCompl (Localization.AtPrime P)
  let e : PrimeSpectrum (Localization.AtPrime P) ≃o {q : PrimeSpectrum A // q ≤ ⟨P, inferInstance⟩} :=
    { toFun := fun q =>
        ⟨⟨(e1 ⟨q.asIdeal, q.isPrime⟩).1, (e1 ⟨q.asIdeal, q.isPrime⟩).2.1⟩, by
          intro x hx
          by_contra hxP
          exact Set.disjoint_left.mp (e1 ⟨q.asIdeal, q.isPrime⟩).2.2 hxP hx⟩
      invFun := fun q =>
        ⟨(e1.symm ⟨q.1.asIdeal, q.1.isPrime, Set.disjoint_left.mpr fun x hxP hx => hxP (q.2 hx)⟩).1,
         (e1.symm ⟨q.1.asIdeal, q.1.isPrime, Set.disjoint_left.mpr fun x hxP hx => hxP (q.2 hx)⟩).2⟩
      left_inv := fun q => by
        apply PrimeSpectrum.ext
        exact congrArg Subtype.val (e1.symm_apply_apply ⟨q.asIdeal, q.isPrime⟩)
      right_inv := fun q => by
        apply Subtype.ext
        apply PrimeSpectrum.ext
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨q.1.asIdeal, q.1.isPrime,
          Set.disjoint_left.mpr fun x hxP hx => hxP (q.2 hx)⟩)
      map_rel_iff' := by
        intro q1 q2
        exact e1.map_rel_iff (a := ⟨q1.asIdeal, q1.isPrime⟩) (b := ⟨q2.asIdeal, q2.isPrime⟩) }
  have htop : e ⟨IsLocalRing.maximalIdeal (Localization.AtPrime P), inferInstance⟩ =
      ⟨⟨P, inferInstance⟩, le_rfl⟩ := by
    apply Subtype.ext
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap A (Localization.AtPrime P))
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) = P
    exact IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime P) P
  change Order.height (⟨IsLocalRing.maximalIdeal (Localization.AtPrime P), inferInstance⟩ :
      PrimeSpectrum (Localization.AtPrime P)) = Order.height (⟨P, inferInstance⟩ : PrimeSpectrum A)
  rw [← Order.height_orderIso e, htop, ← height_eq_height_Iic]

private lemma primeHeight_quotient_add_one_le {A : Type*} [CommRing A]
    (P : Ideal A) [P.IsPrime] (b : A) (hbP : b ∈ P)
    (hb_min : ∀ q ∈ minimalPrimes A, b ∉ q) :
    haveI : (P.map (Ideal.Quotient.mk (Ideal.span {b}))).IsPrime :=
      map_isPrime_mk ((Ideal.span_singleton_le_iff_mem P).mpr hbP)
    (P.map (Ideal.Quotient.mk (Ideal.span {b}))).primeHeight + 1 ≤ P.primeHeight := by
  haveI : (P.map (Ideal.Quotient.mk (Ideal.span {b}))).IsPrime :=
    map_isPrime_mk ((Ideal.span_singleton_le_iff_mem P).mpr hbP)
  set I := Ideal.span {b}
  have hIP : I ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hbP
  set P' := P.map (Ideal.Quotient.mk I)
  have hle : ∀ (s : LTSeries (PrimeSpectrum (A ⧸ I))),
      s.last = ⟨P', inferInstance⟩ → (s.length : ℕ∞) + 1 ≤ P.primeHeight := by
    intro s hs
    let e := quotientPrimeOrderIso I
    let q0 : PrimeSpectrum A := (e (s 0)).1
    have hb_q0 : b ∈ q0.asIdeal := (e (s 0)).2 (Ideal.subset_span rfl)
    have hq0_not_min : q0.asIdeal ∉ minimalPrimes A := fun hm => hb_min q0.asIdeal hm hb_q0
    obtain ⟨q_min, hq_min, hle_q0⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := q0.asIdeal) bot_le
    have hlt_q0 : q_min < q0.asIdeal := lt_of_le_of_ne hle_q0 (fun heq => hq0_not_min (heq ▸ hq_min))
    haveI : q_min.IsPrime := Ideal.minimalPrimes_isPrime hq_min
    let t : LTSeries (PrimeSpectrum A) :=
      { length := s.length + 1
        toFun := Fin.cons ⟨q_min, inferInstance⟩ (fun i => (e (s i)).1)
        step := fun i => by
          refine Fin.cases ?_ ?_ i
          · exact hlt_q0
          · intro j
            exact (e.strictMono (s.step j)) }
    have ht_last : t.last = ⟨P, inferInstance⟩ := by
      apply PrimeSpectrum.ext
      change ((e s.last).1).asIdeal = P
      rw [hs]
      exact comap_map_mk_of_le hIP
    have hlen := Order.length_le_height_last (p := t)
    rw [ht_last] at hlen
    exact_mod_cast hlen
  change P'.primeHeight + 1 ≤ P.primeHeight
  by_cases htop : P'.primeHeight = ⊤
  · have hPtop : P.primeHeight = ⊤ := by
      by_contra hne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      have hm1 : ((m + 1 : ℕ) : ℕ∞) ≤ P'.primeHeight := by rw [htop]; exact le_top
      obtain ⟨s, hslast, hslen⟩ :=
        Order.exists_series_of_le_height (⟨P', inferInstance⟩ : PrimeSpectrum (A ⧸ I)) hm1
      have h1 := hle s hslast
      rw [← hm, hslen] at h1
      have : m + 1 + 1 ≤ m := by exact_mod_cast h1
      omega
    simp [htop, hPtop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨s, hslast, hslen⟩ :=
      Order.exists_series_of_height_eq_coe (⟨P', inferInstance⟩ : PrimeSpectrum (A ⧸ I)) hn.symm
    have h1 := hle s hslast
    rw [hslen, hn] at h1
    exact h1

/-! ### Part 4: Local 0-dim Noetherian is Artinian, Krull's PIT, Krull's Height Theorem -/

private lemma isArtinian_quotient_maximal {B : Type*} [CommRing B] (m : Ideal B) [hm : m.IsMaximal] :
    IsArtinian B (B ⧸ m) := by
  have hsimple : ∀ N : Submodule B (B ⧸ m), N = ⊥ ∨ N = ⊤ := by
    intro N
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      rw [eq_top_iff]
      obtain ⟨x, hxN, hx0⟩ : ∃ x ∈ N, x ≠ 0 := by
        by_contra h; push_neg at h
        exact hN (le_antisymm (fun a ha => (Submodule.mem_bot B).mpr (h a ha)) bot_le)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := m) x
      have ham : a ∉ m := fun h => hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
      have htop : m ⊔ Ideal.span {a} = ⊤ := by
        by_contra hne
        have hEq := hm.eq_of_le hne le_sup_left
        exact ham (hEq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton a)))
      have h1 : (1 : B) ∈ m ⊔ Ideal.span {a} := htop ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp h1 with ⟨u, hu, v, hv, huv⟩
      rw [Ideal.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      intro y _
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := m) y
      have hrc : (r * c) • Ideal.Quotient.mk m a = Ideal.Quotient.mk m r := by
        change Ideal.Quotient.mk m ((r * c) * a) = Ideal.Quotient.mk m r
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        have heq : r * c * a - r = -(r * u) := by linear_combination r * huv
        rw [heq]
        exact m.neg_mem (m.mul_mem_left r hu)
      rw [← hrc]
      exact N.smul_mem (r * c) hxN
  rw [isArtinian_iff]
  refine ⟨fun N => Acc.intro N fun M hMN => ?_⟩
  rcases hsimple M with rfl | rfl
  · exact Acc.intro ⊥ fun L hL => (not_lt_bot hL).elim
  · exact (not_top_lt hMN).elim

private lemma isArtinianRing_of_local_unique_prime {B : Type*} [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] (huniq : ∀ Q : Ideal B, Q.IsPrime → Q = IsLocalRing.maximalIdeal B) :
    IsArtinianRing B := by
  classical
  let m := IsLocalRing.maximalIdeal B
  haveI : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal B
  have hmin : minimalPrimes B = {m} := by
    ext Q
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hQ; exact huniq Q (Ideal.minimalPrimes_isPrime hQ)
    · rintro rfl
      refine ⟨⟨inferInstance, bot_le⟩, fun Q' ⟨hQ'p, _⟩ _ => ?_⟩
      exact le_of_eq (huniq Q' hQ'p).symm
  have hrad : (⊥ : Ideal B).radical = m := by
    rw [← Ideal.sInf_minimalPrimes]
    change sInf (minimalPrimes B) = m
    rw [hmin, sInf_singleton]
  have hm_fg : m.FG := IsNoetherian.noetherian m
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_of_eq hrad.symm) hm_fg
  haveI : IsArtinian B (B ⧸ m) := isArtinian_quotient_maximal m
  have hpow_art : ∀ k : ℕ, IsArtinian B (B ⧸ (m ^ k)) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      haveI : Subsingleton (B ⧸ (⊤ : Ideal B)) := Ideal.Quotient.subsingleton_iff.mpr rfl
      rw [isArtinian_iff]
      exact ⟨fun N => Acc.intro N fun M hMN => (ne_of_lt hMN (Subsingleton.elim M N)).elim⟩
    | succ k ih =>
      let π : (B ⧸ (m ^ (k + 1))) →ₗ[B] (B ⧸ (m ^ k)) :=
        Submodule.mapQ (m ^ (k + 1)) (m ^ k) LinearMap.id (Ideal.pow_le_pow_right (Nat.le_succ k))
      have hπ_surj : Function.Surjective π := by
        intro y
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact ⟨Submodule.Quotient.mk a, rfl⟩
      let K := LinearMap.ker π
      have hmK : ∀ r ∈ m, ∀ x : K, r • x = 0 := by
        intro r hr ⟨xbar, hxK⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ xbar
        apply Subtype.ext
        change Submodule.Quotient.mk (r * x) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have hxmk : x ∈ m ^ k := (Submodule.Quotient.mk_eq_zero (m ^ k)).mp hxK
        rw [pow_succ']
        exact Ideal.mul_mem_mul hr hxmk
      have hK_fg : (⊤ : Submodule B K).FG := (Submodule.fg_top K).mpr (IsNoetherian.noetherian K)
      obtain ⟨G, hG⟩ := hK_fg
      -- Build surjective B-linear map Φ : (G → B ⧸ m) →ₗ[B] K
      let act : (B ⧸ m) → K → K := fun rbar x =>
        Quotient.liftOn' rbar (fun r => r • x) (fun r1 r2 h => by
          have hsub : r1 - r2 ∈ m := by
            have : Ideal.Quotient.mk m r1 = Ideal.Quotient.mk m r2 := Quotient.sound' h
            rwa [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at this
          have h0 := hmK (r1 - r2) hsub x
          rw [sub_smul, sub_eq_zero] at h0
          exact h0)
      have hact_mk : ∀ (r : B) (x : K), act (Ideal.Quotient.mk m r) x = r • x := fun _ _ => rfl
      have hact_add : ∀ (a b : B ⧸ m) (x : K), act (a + b) x = act a x + act b x := by
        intro a b x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_add, hact_mk, hact_mk, hact_mk, add_smul]
      have hact_smul : ∀ (r : B) (a : B ⧸ m) (x : K), act (r • a) x = r • act a x := by
        intro r a x
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
        change act (Ideal.Quotient.mk m (r * s)) x = r • act (Ideal.Quotient.mk m s) x
        rw [hact_mk, hact_mk, mul_smul]
      let Φ : (G → (B ⧸ m)) →ₗ[B] K :=
        { toFun := fun f => ∑ g : G, act (f g) g.1
          map_add' := fun f1 f2 => by
            simp only [Pi.add_apply, hact_add, Finset.sum_add_distrib]
          map_smul' := fun r f => by
            simp only [Pi.smul_apply, hact_smul, RingHom.id_apply, Finset.smul_sum] }
      have hΦ_surj : Function.Surjective Φ := by
        intro x
        have hx : x ∈ Submodule.span B (G : Set K) := hG ▸ Submodule.mem_top
        have hrange : (G : Set K) = Set.range (fun g : G => g.1) := by simp
        rw [hrange, mem_span_range_iff_exists_fun] at hx
        obtain ⟨c, rfl⟩ := hx
        refine ⟨fun g => Ideal.Quotient.mk m (c g), ?_⟩
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hact_mk]
      haveI : Finite G := Finset.finite_toSet G
      haveI : IsArtinian B (G → (B ⧸ m)) := isArtinian_pi (R := B) (M := fun _ : G => (B ⧸ m))
      haveI : IsArtinian B K := isArtinian_of_surjective (G → (B ⧸ m)) Φ hΦ_surj
      exact isArtinian_of_range_eq_ker K.subtype π (Submodule.range_subtype K)
  have hbot : m ^ N = ⊥ := le_bot_iff.mp hN
  have e : B ≃ₗ[B] (B ⧸ m ^ N) := by
    rw [hbot]
    exact (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  exact isArtinian_of_linearEquiv e.symm

private lemma krull_pit_domain {R' : Type} [CommRing R'] [IsNoetherianRing R']
    [IsLocalRing R'] [IsDomain R'] (x' : R') (Q' : Ideal R') [Q'.IsPrime]
    (hQ'_pos : ⊥ < Q') (hQ'_lt : Q' < IsLocalRing.maximalIdeal R')
    (hx'_m' : x' ∈ IsLocalRing.maximalIdeal R')
    (hx'_uniq : ∀ q : Ideal R', q.IsPrime → Ideal.span {x'} ≤ q → q = IsLocalRing.maximalIdeal R') :
    False := by
  let m' := IsLocalRing.maximalIdeal R'
  have hx'_not_Q' : x' ∉ Q' := fun hxQ =>
    (ne_of_lt hQ'_lt) (hx'_uniq Q' inferInstance ((Ideal.span_singleton_le_iff_mem Q').mpr hxQ))
  let B := R' ⧸ Ideal.span {x'}
  let ρ := Ideal.Quotient.mk (Ideal.span {x'})
  have hx'_ne_top : Ideal.span {x'} ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal R').ne_top
      (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem m').mpr hx'_m'))
  haveI : Nontrivial B := Ideal.Quotient.nontrivial hx'_ne_top
  haveI : IsLocalRing B := IsLocalRing.of_surjective' ρ Ideal.Quotient.mk_surjective
  have hB_uniq : ∀ q : Ideal B, q.IsPrime → q = IsLocalRing.maximalIdeal B := by
    intro q hqp
    have hle : Ideal.span {x'} ≤ q.comap ρ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      change Ideal.Quotient.mk (Ideal.span {x'}) x' ∈ q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x'))]
      exact q.zero_mem
    have hcm : q.comap ρ = m' := hx'_uniq (q.comap ρ) (hqp.comap ρ) hle
    have hq_eq : q = m'.map ρ := by
      rw [← Ideal.map_comap_of_surjective ρ Ideal.Quotient.mk_surjective q, hcm]
    have hmax : (m'.map ρ).IsMaximal :=
      map_isMaximal_mk ((Ideal.span_singleton_le_iff_mem m').mpr hx'_m')
        (IsLocalRing.maximalIdeal.isMaximal R')
    rw [hq_eq]
    exact IsLocalRing.eq_maximalIdeal hmax
  haveI hArtB : IsArtinianRing B := isArtinianRing_of_local_unique_prime hB_uniq
  let loc := algebraMap R' (Localization.AtPrime Q')
  let S : ℕ → Ideal R' := fun n => ((Q' ^ n).map loc).comap loc
  have hS_anti : Antitone S := fun i j hij =>
    Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right hij))
  let F : ℕ →o (Submodule B B)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((S n).map ρ), fun i j hij => Ideal.map_mono (hS_anti hij)⟩
  obtain ⟨n, hn⟩ := @IsArtinian.monotone_stabilizes B B _ _ _ hArtB F
  have hstab : (S n).map ρ = (S (n + 1)).map ρ :=
    congrArg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n))
  have hSn_le : S n ≤ S (n + 1) ⊔ Ideal.span {x'} • S n := by
    intro y hy
    have hy_map : ρ y ∈ (S (n + 1)).map ρ := hstab ▸ Ideal.mem_map_of_mem ρ hy
    have hcm := Ideal.comap_map_of_surjective ρ Ideal.Quotient.mk_surjective (S (n + 1))
    have hy_sup : y ∈ S (n + 1) ⊔ Ideal.span {x'} := by
      have : y ∈ ((S (n + 1)).map ρ).comap ρ := hy_map
      rw [hcm] at this
      rcases Submodule.mem_sup.mp this with ⟨z, hz, w, hw, rfl⟩
      exact Submodule.add_mem_sup hz (Ideal.Quotient.eq_zero_iff_mem.mp hw)
    rcases Submodule.mem_sup.mp hy_sup with ⟨z, hz, w, hw, rfl⟩
    rw [Ideal.mem_span_singleton] at hw
    rcases hw with ⟨r, rfl⟩
    have hrx : x' * r ∈ S n := by
      have := (S n).sub_mem hy (hS_anti (Nat.le_succ n) hz)
      simpa using this
    have hrSn : r ∈ S n := by
      have hunit : IsUnit (loc x') :=
        IsLocalization.map_units (Localization.AtPrime Q') (⟨x', hx'_not_Q'⟩ : Q'.primeCompl)
      rcases hunit with ⟨u, hu⟩
      have h1 : loc x' * loc r ∈ (Q' ^ n).map loc := by
        rw [← map_mul]; exact hrx
      have h2 : (↑u⁻¹ : Localization.AtPrime Q') * (loc x' * loc r) ∈ (Q' ^ n).map loc :=
        Ideal.mul_mem_left _ _ h1
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h2
      exact h2
    exact Submodule.add_mem_sup hz (Submodule.smul_mem_smul (Ideal.subset_span rfl) hrSn)
  have hSn_eq : S n ≤ S (n + 1) := by
    have hfg : (S n).FG := IsNoetherian.noetherian (S n)
    have hjac : Ideal.span {x'} ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]
      exact hx'_m'
    exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac hSn_le
  have hloc_le : (Q' ^ n).map loc ≤ (Q' ^ (n + 1)).map loc := by
    have h1 := Ideal.map_mono (f := loc) hSn_eq
    rwa [IsLocalization.map_comap Q'.primeCompl (Localization.AtPrime Q'),
         IsLocalization.map_comap Q'.primeCompl (Localization.AtPrime Q')] at h1
  haveI : IsNoetherianRing (Localization.AtPrime Q') :=
    IsLocalization.isNoetherianRing Q'.primeCompl (Localization.AtPrime Q') inferInstance
  have hloc_smul : (Q' ^ n).map loc ≤
      (IsLocalRing.maximalIdeal (Localization.AtPrime Q')) • ((Q' ^ n).map loc) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Q'), smul_eq_mul, ← Ideal.map_mul, ← pow_succ']
    exact hloc_le
  have hloc_bot : (Q' ^ n).map loc = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _) hloc_smul
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  have hQ'_loc_bot : Q'.map loc = ⊥ := by
    have hpow : (Q'.map loc) ^ n = ⊥ := by rwa [← Ideal.map_pow]
    rw [eq_bot_iff]
    intro z hz
    have hzpow : z ^ n = 0 := Ideal.mem_bot.mp (hpow ▸ Ideal.pow_mem_pow hz n)
    exact Ideal.mem_bot.mpr (pow_eq_zero hzpow)
  have hQ'_bot : Q' = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz0 : loc z = 0 := Ideal.mem_bot.mp (hQ'_loc_bot ▸ Ideal.mem_map_of_mem loc hz)
    have hinj : Function.Injective loc :=
      IsLocalization.injective (Localization.AtPrime Q')
        (show Q'.primeCompl ≤ nonZeroDivisors R' from
          fun a ha => mem_nonZeroDivisors_of_ne_zero (fun h0 => ha (h0 ▸ Q'.zero_mem)))
    exact Ideal.mem_bot.mpr (hinj (by rw [hz0, map_zero]))
  exact (ne_of_gt hQ'_pos) hQ'_bot

private lemma krull_pit_local {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (y : R) (huniq : ∀ Q : Ideal R, Q.IsPrime → Ideal.span {y} ≤ Q → Q = IsLocalRing.maximalIdeal R)
    (hy : y ∈ IsLocalRing.maximalIdeal R) :
    (IsLocalRing.maximalIdeal R).primeHeight ≤ 1 := by
  let m := IsLocalRing.maximalIdeal R
  by_contra hgt
  have hge2 : (2 : ℕ∞) ≤ m.primeHeight := by
    by_contra hlt
    have hlt2 : m.primeHeight < 2 := lt_of_not_ge hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt2)
    rw [← hk] at hlt2
    have hklt : k < 2 := by exact_mod_cast hlt2
    have hle1 : m.primeHeight ≤ 1 := by rw [← hk]; exact_mod_cast Nat.le_of_lt_succ hklt
    exact hgt hle1
  obtain ⟨s, hslast, hslen⟩ :=
    Order.exists_series_of_le_height (⟨m, inferInstance⟩ : PrimeSpectrum R) hge2
  let i0 : Fin (s.length + 1) := ⟨0, by rw [hslen]; decide⟩
  let i1 : Fin (s.length + 1) := ⟨1, by rw [hslen]; decide⟩
  let Q0 : Ideal R := (s i0).asIdeal
  let Q1 : Ideal R := (s i1).asIdeal
  haveI : Q0.IsPrime := (s i0).isPrime
  haveI : Q1.IsPrime := (s i1).isPrime
  have h01 : Q0 < Q1 := s.strictMono (show i0 < i1 by simp [i0, i1, Fin.lt_def])
  have h1m : Q1 < m := by
    have hlt := s.strictMono (show i1 < Fin.last s.length by simp [i1, Fin.lt_def, hslen])
    have hlast_eq : (s (Fin.last s.length)).asIdeal = m := congrArg PrimeSpectrum.asIdeal hslast
    exact lt_of_lt_of_eq hlt hlast_eq
  let R' := R ⧸ Q0
  let π := Ideal.Quotient.mk Q0
  haveI : IsDomain R' := Ideal.Quotient.isDomain Q0
  haveI : IsLocalRing R' := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  let m' : Ideal R' := m.map π
  let Q' : Ideal R' := Q1.map π
  haveI : m'.IsPrime := map_isPrime_mk (le_of_lt (lt_trans h01 h1m))
  haveI : Q'.IsPrime := map_isPrime_mk (le_of_lt h01)
  have hm'_eq : m' = IsLocalRing.maximalIdeal R' :=
    IsLocalRing.eq_maximalIdeal (map_isMaximal_mk (le_of_lt (lt_trans h01 h1m))
      (IsLocalRing.maximalIdeal.isMaximal R))
  have hQ'_pos : ⊥ < Q' := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    have hcm : Q'.comap π = Q1 := comap_map_mk_of_le (le_of_lt h01)
    rw [hbot] at hcm
    have hEq : Q1 = Q0 := by
      ext z
      rw [← hcm]
      exact Ideal.Quotient.eq_zero_iff_mem
    exact (ne_of_lt h01) hEq.symm
  have hQ'_lt : Q' < IsLocalRing.maximalIdeal R' := by
    rw [← hm'_eq]
    refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt h1m)) ?_
    intro heq
    have h1 : Q'.comap π = Q1 := comap_map_mk_of_le (le_of_lt h01)
    have h2 : m'.comap π = m := comap_map_mk_of_le (le_of_lt (lt_trans h01 h1m))
    rw [heq] at h1
    exact (ne_of_lt h1m) (h1.symm.trans h2)
  let x' : R' := π y
  have hx'_uniq : ∀ q : Ideal R', q.IsPrime → Ideal.span {x'} ≤ q → q = IsLocalRing.maximalIdeal R' := by
    intro q hqp hle
    have hq_comap : Ideal.span {y} ≤ q.comap π := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      exact hle (Ideal.subset_span rfl)
    have hcm_eq : q.comap π = m := huniq (q.comap π) (hqp.comap π) hq_comap
    rw [← hm'_eq, ← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective q, hcm_eq]
  have hx'_m' : x' ∈ IsLocalRing.maximalIdeal R' := by
    rw [← hm'_eq]
    exact Ideal.mem_map_of_mem π hy
  exact krull_pit_domain x' Q' hQ'_pos hQ'_lt hx'_m' hx'_uniq

private lemma krull_principal_ideal_theorem {A : Type} [CommRing A] [IsNoetherianRing A]
    (x : A) (P : Ideal A) [P.IsPrime] (hmin : P ∈ (Ideal.span {x}).minimalPrimes) :
    P.primeHeight ≤ 1 := by
  rw [← primeHeight_localization_atPrime P]
  haveI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  let f := algebraMap A (Localization.AtPrime P)
  have hm_map : P.map f = IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    Localization.AtPrime.map_eq_maximalIdeal (I := P)
  refine krull_pit_local (f x) (fun Q hQp hle => ?_) ?_
  · have hQ_comap : Ideal.span {x} ≤ Q.comap f := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      exact hle (Ideal.subset_span rfl)
    have hQ_le_P : Q.comap f ≤ P := by
      have h1 := IsLocalRing.le_maximalIdeal hQp.ne_top
      have h2 := Ideal.comap_mono (f := f) h1
      rwa [IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime P) P] at h2
    have hQ_eq_P : Q.comap f = P :=
      le_antisymm hQ_le_P (hmin.2 ⟨hQp.comap f, hQ_comap⟩ hQ_le_P)
    rw [← IsLocalization.map_comap P.primeCompl (Localization.AtPrime P) Q, hQ_eq_P, hm_map]
  · rw [← hm_map]
    exact Ideal.mem_map_of_mem f (hmin.1.2 (Ideal.subset_span rfl))

private lemma krull_height_theorem :
    ∀ n : ℕ, ∀ {A : Type} [CommRing A] [IsNoetherianRing A]
      (s : Finset A) (hs : s.card ≤ n) (P : Ideal A) [P.IsPrime],
      P ∈ (Ideal.span (s : Set A)).minimalPrimes → P.primeHeight ≤ n := by
  intro n
  induction n with
  | zero =>
    intro A _ _ s hs P _ hmin
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst hs0
    simp only [Finset.coe_empty, Ideal.span_empty] at hmin
    change Order.height (⟨P, inferInstance⟩ : PrimeSpectrum A) ≤ (0 : ℕ)
    apply Order.height_le
    intro p hp
    have hlen0 : p.length = 0 := by
      by_contra hne
      have hlt : (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal < P := by
        have h1 := p.strictMono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (p.length + 1)) < Fin.last p.length by
          change 0 < p.length; omega)
        have h2 : (p (Fin.last p.length)).asIdeal = P := congrArg PrimeSpectrum.asIdeal hp
        rwa [← h2]
      have hge := hmin.2 ⟨(p ⟨0, Nat.zero_lt_succ _⟩).isPrime, bot_le⟩ (le_of_lt hlt)
      exact (not_le_of_gt hlt) hge
    simp [hlen0]
  | succ n ih =>
    intro A _ _ s hs P _ hmin
    classical
    rw [← primeHeight_localization_atPrime P]
    let R := Localization.AtPrime P
    haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
    let f := algebraMap A R
    let m := IsLocalRing.maximalIdeal R
    have hm_map : P.map f = m := Localization.AtPrime.map_eq_maximalIdeal (I := P)
    have hm_min : m ∈ (Ideal.span ((s.image f : Finset R) : Set R)).minimalPrimes := by
      refine ⟨⟨inferInstance, ?_⟩, fun Q ⟨hQp, hle⟩ hQm => ?_⟩
      · rw [Ideal.span_le]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxs, rfl⟩
        rw [← hm_map]
        exact Ideal.mem_map_of_mem f (hmin.1.2 (Ideal.subset_span hxs))
      · have hQ_comap : Ideal.span (s : Set A) ≤ Q.comap f := by
          rw [Ideal.span_le]
          intro x hx
          exact hle (Ideal.subset_span (Finset.mem_image_of_mem f hx))
        have hQ_le_P : Q.comap f ≤ P := by
          have := Ideal.comap_mono (f := f) hQm
          rwa [IsLocalization.AtPrime.comap_maximalIdeal R P] at this
        have hEq : Q.comap f = P := le_antisymm hQ_le_P (hmin.2 ⟨hQp.comap f, hQ_comap⟩ hQ_le_P)
        rw [← IsLocalization.map_comap P.primeCompl R Q, hEq, hm_map]
    rw [show m.primeHeight = Order.height (⟨m, inferInstance⟩ : PrimeSpectrum R) from rfl]
    rw [Order.height_le_coe_iff]
    intro Qp hQp_lt
    let U : Set (Ideal R) := {Q : Ideal R | Q.IsPrime ∧ Qp.asIdeal ≤ Q ∧ Q < m}
    have hU : U.Nonempty := ⟨Qp.asIdeal, Qp.isPrime, le_rfl, hQp_lt⟩
    obtain ⟨Q'_sub, hQ'U, hQ'max⟩ := (IsNoetherian.wf (inferInstance : IsNoetherian R R)).has_min U hU
    let Q' : Ideal R := Q'_sub
    rcases hQ'U with ⟨hQ'p, hQ_le_Q', hQ'_lt_m⟩
    haveI : Q'.IsPrime := hQ'p
    have hno_between : ∀ Q : Ideal R, Q.IsPrime → Q' < Q → Q ≤ m → Q = m := by
      intro Q hQp hgt hle
      by_contra hne
      have hQU : Q ∈ U := ⟨hQp, le_trans hQ_le_Q' (le_of_lt hgt), lt_of_le_of_ne hle hne⟩
      exact hQ'max Q hQU hgt
    let s' := s.image f
    have hex_a : ∃ a ∈ s', a ∉ Q' := by
      by_contra hall
      push_neg at hall
      have hle : Ideal.span (s' : Set R) ≤ Q' := Ideal.span_le.mpr hall
      have hge := hm_min.2 ⟨hQ'p, hle⟩ (le_of_lt hQ'_lt_m)
      exact (not_le_of_gt hQ'_lt_m) hge
    obtain ⟨a, ha_s', ha_not_Q'⟩ := hex_a
    have hrad : (Q' ⊔ Ideal.span {a}).radical = m := by
      rw [← Ideal.sInf_minimalPrimes]
      have hmin_eq : (Q' ⊔ Ideal.span {a}).minimalPrimes = {m} := by
        ext Q
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hQ
          have hQp : Q.IsPrime := Ideal.minimalPrimes_isPrime hQ
          have hQ_gt : Q' < Q := lt_of_le_of_ne (le_trans le_sup_left hQ.1.2) (fun heq =>
            ha_not_Q' (heq ▸ le_trans le_sup_right hQ.1.2 (Ideal.subset_span rfl)))
          exact hno_between Q hQp hQ_gt (IsLocalRing.le_maximalIdeal hQp.ne_top)
        · rintro rfl
          refine ⟨⟨inferInstance, sup_le (le_of_lt hQ'_lt_m)
            ((Ideal.span_singleton_le_iff_mem m).mpr (hm_min.1.2 (Ideal.subset_span ha_s')))⟩, ?_⟩
          intro Q ⟨hQp, hle⟩ hQm
          have hQ_gt : Q' < Q := lt_of_le_of_ne (le_trans le_sup_left hle) (fun heq =>
            ha_not_Q' (heq ▸ le_trans le_sup_right hle (Ideal.subset_span rfl)))
          exact le_of_eq (hno_between Q hQp hQ_gt hQm).symm
      rw [hmin_eq, sInf_singleton]
    let t := s'.erase a
    have ht_card : t.card ≤ n := by
      have h1 : s'.card ≤ n + 1 := le_trans Finset.card_image_le hs
      have h2 : t.card + 1 = s'.card := Finset.card_erase_add_one ha_s'
      omega
    have hpow_decomp : ∀ x ∈ t, ∃ (k : ℕ) (q c : R), q ∈ Q' ∧ x ^ k = q + c * a := by
      intro x hxt
      have hxm : x ∈ m := hm_min.1.2 (Ideal.subset_span (Finset.mem_of_mem_erase hxt))
      rw [← hrad] at hxm
      rcases hxm with ⟨k, hk⟩
      rcases Submodule.mem_sup.mp hk with ⟨q, hqQ', w, hw, hsum⟩
      rw [Ideal.mem_span_singleton] at hw
      rcases hw with ⟨c, rfl⟩
      exact ⟨k, q, c, hqQ', by rw [← hsum, mul_comm]⟩
    choose k q c hqQ' hpow using fun x : t => hpow_decomp x.1 x.2
    let J_set : Finset R := t.attach.image q
    have hJ_card : J_set.card ≤ n := le_trans (Finset.card_image_le.trans (by simp)) ht_card
    let J : Ideal R := Ideal.span (J_set : Set R)
    have hJ_le_Q' : J ≤ Q' := by
      rw [Ideal.span_le]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact hqQ' x
    let B := R ⧸ J
    let π := Ideal.Quotient.mk J
    haveI : (m.map π).IsPrime := map_isPrime_mk (le_trans hJ_le_Q' (le_of_lt hQ'_lt_m))
    haveI : (Q'.map π).IsPrime := map_isPrime_mk hJ_le_Q'
    have hmB_min : m.map π ∈ (Ideal.span {π a}).minimalPrimes := by
      refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem (m.map π)).mpr
        (Ideal.mem_map_of_mem π (hm_min.1.2 (Ideal.subset_span ha_s')))⟩, ?_⟩
      intro qb ⟨hqbp, hle⟩ hqm
      have hcomap_le : Ideal.span (s' : Set R) ≤ qb.comap π := by
        rw [Ideal.span_le]
        intro x hxs'
        by_cases hxa : x = a
        · subst hxa; exact hle (Ideal.subset_span rfl)
        · have hxt : x ∈ t := Finset.mem_erase.mpr ⟨hxa, hxs'⟩
          have hxk : x ^ k ⟨x, hxt⟩ ∈ qb.comap π := by
            rw [hpow ⟨x, hxt⟩]
            refine Ideal.add_mem _ ?_ ?_
            · have hqJ : q ⟨x, hxt⟩ ∈ J :=
                Ideal.subset_span (Finset.mem_image_of_mem q (Finset.mem_attach t ⟨x, hxt⟩))
              rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hqJ]
              exact qb.zero_mem
            · exact Ideal.mul_mem_left _ _ (hle (Ideal.subset_span rfl))
          exact (hqbp.comap π).mem_of_pow_mem (k ⟨x, hxt⟩) hxk
      have hcomap_le_m : qb.comap π ≤ m := by
        have := Ideal.comap_mono (f := π) hqm
        rwa [comap_map_mk_of_le (le_trans hJ_le_Q' (le_of_lt hQ'_lt_m))] at this
      have hEq := le_antisymm hcomap_le_m (hm_min.2 ⟨hqbp.comap π, hcomap_le⟩ hcomap_le_m)
      rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective qb, hEq]
    have hmB_ht : (m.map π).primeHeight ≤ 1 := krull_principal_ideal_theorem (π a) (m.map π) hmB_min
    have hQ'B_lt : Q'.map π < m.map π := by
      refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt hQ'_lt_m)) ?_
      intro heq
      have h1 := comap_map_mk_of_le hJ_le_Q'
      have h2 := comap_map_mk_of_le (le_trans hJ_le_Q' (le_of_lt hQ'_lt_m))
      rw [heq] at h1
      exact (ne_of_lt hQ'_lt_m) (h1.symm.trans h2)
    have hQ'B_ht0 : (Q'.map π).primeHeight = 0 := by
      have hadd := Ideal.primeHeight_add_one_le_of_lt hQ'B_lt
      have hle1 := le_trans hadd hmB_ht
      by_contra hne0
      have hge1 : (1 : ℕ∞) ≤ (Q'.map π).primeHeight := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
      have hge2 : (2 : ℕ∞) ≤ (Q'.map π).primeHeight + 1 := by
        calc (2 : ℕ∞) = 1 + 1 := rfl
          _ ≤ (Q'.map π).primeHeight + 1 := add_le_add_right hge1 1
      have : (2 : ℕ∞) ≤ 1 := le_trans hge2 hle1
      norm_num at this
    have hQ'_min_J : Q' ∈ J.minimalPrimes := by
      refine ⟨⟨hQ'p, hJ_le_Q'⟩, fun Q ⟨hQp, hJQ⟩ hQQ' => ?_⟩
      by_contra hnot
      have hlt : Q < Q' := lt_of_le_of_ne hQQ' (fun heq => hnot (le_of_eq heq.symm))
      haveI : Q.IsPrime := hQp
      haveI : (Q.map π).IsPrime := map_isPrime_mk hJQ
      have hltB : Q.map π < Q'.map π := by
        refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt hlt)) ?_
        intro heq
        have h1 := comap_map_mk_of_le hJQ
        have h2 := comap_map_mk_of_le hJ_le_Q'
        rw [heq] at h1
        exact (ne_of_lt hlt) (h1.symm.trans h2)
      have hadd := Ideal.primeHeight_add_one_le_of_lt hltB
      rw [hQ'B_ht0] at hadd
      have : (1 : ℕ∞) ≤ 0 := le_trans (le_add_left le_rfl) hadd
      norm_num at this
    have hQ'_ht : Q'.primeHeight ≤ n := ih J_set hJ_card Q' hQ'_min_J
    have hQp_ht : Order.height Qp ≤ n := le_trans (Order.height_mono hQ_le_Q') hQ'_ht
    exact lt_of_le_of_lt hQp_ht (by exact_mod_cast Nat.lt_succ_self n)

private lemma primeHeight_le_quotient_add_one {A : Type} [CommRing A] [IsNoetherianRing A]
    (P : Ideal A) [P.IsPrime] (b : A) (hbP : b ∈ P) :
    haveI : (P.map (Ideal.Quotient.mk (Ideal.span {b}))).IsPrime :=
      map_isPrime_mk ((Ideal.span_singleton_le_iff_mem P).mpr hbP)
    P.primeHeight ≤ (P.map (Ideal.Quotient.mk (Ideal.span {b}))).primeHeight + 1 := by
  haveI : (P.map (Ideal.Quotient.mk (Ideal.span {b}))).IsPrime :=
    map_isPrime_mk ((Ideal.span_singleton_le_iff_mem P).mpr hbP)
  set I := Ideal.span {b}
  have hIP : I ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hbP
  set π := Ideal.Quotient.mk I
  set P' := P.map π
  change P.primeHeight ≤ P'.primeHeight + 1
  by_cases htop : P'.primeHeight = ⊤
  · rw [htop]; simp
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
  have hbuild : ∀ k : ℕ, k ≤ d → ∃ s : Finset (A ⧸ I),
      s.card ≤ k ∧ (s : Set (A ⧸ I)) ⊆ P' ∧
        ∀ (Q : Ideal (A ⧸ I)) (hQ : Q ∈ (Ideal.span (s : Set (A ⧸ I))).minimalPrimes),
          (k : ℕ∞) ≤ @Ideal.primeHeight _ _ Q (Ideal.minimalPrimes_isPrime hQ) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, by simp, by simp, fun Q _ => zero_le _⟩
    | succ k ih =>
      intro hkd
      obtain ⟨s, hscard, hsP', hs_ht⟩ := ih (Nat.le_of_succ_le hkd)
      let J := Ideal.span (s : Set (A ⧸ I))
      have hmin_fin : J.minimalPrimes.Finite := by
        let ρ := Ideal.Quotient.mk J
        have hfin : (minimalPrimes ((A ⧸ I) ⧸ J)).Finite := minimalPrimes.finite_of_isNoetherianRing _
        have hsub : J.minimalPrimes ⊆ (fun q => Ideal.comap ρ q) '' minimalPrimes ((A ⧸ I) ⧸ J) := by
          intro Q hQ
          haveI : Q.IsPrime := Ideal.minimalPrimes_isPrime hQ
          refine ⟨Q.map ρ, ?_, comap_map_mk_of_le hQ.1.2⟩
          refine ⟨⟨map_isPrime_mk hQ.1.2, bot_le⟩, fun q ⟨hqp, _⟩ hle => ?_⟩
          have hq_comap : J ≤ q.comap ρ := by
            intro x hx
            rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
            exact q.zero_mem
          have hcm_le : q.comap ρ ≤ Q := by
            have := Ideal.comap_mono (f := ρ) hle
            rwa [comap_map_mk_of_le hQ.1.2] at this
          have hEq := le_antisymm hcm_le (hQ.2 ⟨hqp.comap ρ, hq_comap⟩ hcm_le)
          rw [← Ideal.map_comap_of_surjective ρ Ideal.Quotient.mk_surjective q, hEq]
        exact (hfin.image _).subset hsub
      classical
      let S_bad : Finset (Ideal (A ⧸ I)) :=
        hmin_fin.toFinset.filter (fun Q => ¬ (P' ≤ Q))
      have hbad_prime : ∀ Q ∈ S_bad, Q.IsPrime := fun Q hQ =>
        Ideal.minimalPrimes_isPrime (hmin_fin.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)
      have hbad_avoid : ∀ Q ∈ S_bad, ¬ P' ≤ Q := fun Q hQ => (Finset.mem_filter.mp hQ).2
      have hex_c : ∃ c ∈ P', ∀ Q ∈ S_bad, c ∉ Q := by
        by_cases hS : S_bad = ∅
        · exact ⟨0, P'.zero_mem, fun Q hQ => by rw [hS] at hQ; exact (Finset.not_mem_empty Q hQ).elim⟩
        · obtain ⟨Q0, _⟩ := Finset.nonempty_iff_ne_empty.mpr hS
          by_contra hall
          push_neg at hall
          have hsub : (P' : Set (A ⧸ I)) ⊆ ⋃ Q ∈ S_bad, (Q : Set (A ⧸ I)) := by
            intro x hx; obtain ⟨Q, hQ, hxQ⟩ := hall x hx; exact Set.mem_biUnion hQ hxQ
          obtain ⟨Q, hQ, hPQ⟩ :=
            (Ideal.subset_union_prime Q0 Q0 (fun Q hQ _ _ => hbad_prime Q hQ)).mp hsub
          exact hbad_avoid Q hQ hPQ
      obtain ⟨c, hcP', hc_avoid⟩ := hex_c
      refine ⟨insert c s, le_trans (Finset.card_insert_le c s) (Nat.succ_le_succ hscard), ?_, ?_⟩
      · rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hcP', hsP'⟩
      · intro Q hQ
        haveI : Q.IsPrime := Ideal.minimalPrimes_isPrime hQ
        have hJQ : J ≤ Q := le_trans (Ideal.span_mono (by simp)) hQ.1.2
        obtain ⟨Q0, hQ0_min, hQ0_le⟩ := Ideal.exists_minimalPrimes_le hJQ
        haveI : Q0.IsPrime := Ideal.minimalPrimes_isPrime hQ0_min
        have hQ0_ht : (k : ℕ∞) ≤ Q0.primeHeight := hs_ht Q0 hQ0_min
        by_cases hP'Q0 : P' ≤ Q0
        · have hd_le : (d : ℕ∞) ≤ Q.primeHeight :=
            hd ▸ le_trans (Ideal.primeHeight_mono hP'Q0) (Ideal.primeHeight_mono hQ0_le)
          exact le_trans (by exact_mod_cast hkd) hd_le
        · have hQ0_bad : Q0 ∈ S_bad :=
            Finset.mem_filter.mpr ⟨hmin_fin.mem_toFinset.mpr hQ0_min, hP'Q0⟩
          have hc_not_Q0 : c ∉ Q0 := hc_avoid Q0 hQ0_bad
          have hc_in_Q : c ∈ Q := hQ.1.2 (Ideal.subset_span (Finset.mem_insert_self c s))
          have hQ0_lt : Q0 < Q := lt_of_le_of_ne hQ0_le (fun heq => hc_not_Q0 (heq ▸ hc_in_Q))
          have hadd := Ideal.primeHeight_add_one_le_of_lt hQ0_lt
          exact le_trans (by exact_mod_cast add_le_add_right hQ0_ht 1) hadd
  obtain ⟨s, hscard, hsP', hs_ht⟩ := hbuild d le_rfl
  have hP'_min : P' ∈ (Ideal.span (s : Set (A ⧸ I))).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr hsP'⟩, fun Q ⟨hQp, hle⟩ hQP' => ?_⟩
    obtain ⟨Q0, hQ0_min, hQ0_le⟩ := Ideal.exists_minimalPrimes_le hle
    haveI : Q0.IsPrime := Ideal.minimalPrimes_isPrime hQ0_min
    have hQ0_ht : (d : ℕ∞) ≤ Q0.primeHeight := hs_ht Q0 hQ0_min
    have hQ0_le_P' : Q0 ≤ P' := le_trans hQ0_le hQP'
    by_contra hnot
    have hQ0_lt : Q0 < P' := lt_of_le_of_ne hQ0_le_P' (fun heq => hnot (heq ▸ hQ0_le))
    have hadd := Ideal.primeHeight_add_one_le_of_lt hQ0_lt
    rw [← hd] at hadd
    have h1 : (d : ℕ∞) + 1 ≤ d := le_trans (add_le_add_right hQ0_ht 1) hadd
    have h2 : d + 1 ≤ d := by exact_mod_cast h1
    omega
  classical
  choose lift hlift using fun x : s => Ideal.Quotient.mk_surjective (I := I) x.1
  let sA : Finset A := insert b (s.attach.image lift)
  have hsA_card : sA.card ≤ d + 1 :=
    le_trans (Finset.card_insert_le b _)
      (Nat.succ_le_succ (le_trans (Finset.card_image_le.trans (by rw [Finset.card_attach])) hscard))
  have hP_min : P ∈ (Ideal.span (sA : Set A)).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, fun Q ⟨hQp, hle⟩ hQP => ?_⟩
    · rw [Ideal.span_le]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hbP
      · rcases Finset.mem_image.mp hy' with ⟨x, _, rfl⟩
        have hmem : π (lift x) ∈ P' := by rw [hlift x]; exact hsP' x.2
        exact (comap_map_mk_of_le hIP) ▸ hmem
    · have hbQ : b ∈ Q := hle (Ideal.subset_span (Finset.mem_insert_self b _))
      have hIQ : I ≤ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hbQ
      haveI : Q.IsPrime := hQp
      haveI : (Q.map π).IsPrime := map_isPrime_mk hIQ
      have hsQ : Ideal.span (s : Set (A ⧸ I)) ≤ Q.map π := by
        rw [Ideal.span_le]
        intro x hxs
        have hx_eq : π (lift ⟨x, hxs⟩) = x := hlift ⟨x, hxs⟩
        rw [← hx_eq]
        exact Ideal.mem_map_of_mem π (hle (Ideal.subset_span
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift (Finset.mem_attach s ⟨x, hxs⟩)))))
      have hge := hP'_min.2 ⟨inferInstance, hsQ⟩ (Ideal.map_mono hQP)
      have := Ideal.comap_mono (f := π) hge
      rwa [comap_map_mk_of_le hIP, comap_map_mk_of_le hIQ] at this
  have hht := krull_height_theorem (d + 1) sA hsA_card P hP_min
  rw [← hd]
  exact_mod_cast hht

/-! ### Part 5: Regular local ring is a domain & generators form a regular sequence -/

private lemma local_exchange {R : Type*} [CommRing R] [IsLocalRing R]
    {k : ℕ} (a : Fin (k + 1) → R) (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range a))
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) (hx2 : x ∉ (IsLocalRing.maximalIdeal R) ^ 2) :
    ∃ (i : Fin (k + 1)), IsLocalRing.maximalIdeal R =
      Ideal.span (insert x (Set.range (fun j : Fin k => a (i.succAbove j)))) := by
  have hx_span : x ∈ Ideal.span (Set.range a) := hm ▸ hx
  change x ∈ Submodule.span R (Set.range a) at hx_span
  rw [mem_span_range_iff_exists_fun] at hx_span
  obtain ⟨c, hc⟩ := hx_span
  have hex_i : ∃ i : Fin (k + 1), c i ∉ IsLocalRing.maximalIdeal R := by
    by_contra hall
    push_neg at hall
    apply hx2
    rw [← hc, sq]
    refine Ideal.sum_mem _ fun j _ => ?_
    exact Ideal.mul_mem_mul (hall j) (hm ▸ Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨i, hci⟩ := hex_i
  have hunit : IsUnit (c i) := IsLocalRing.not_mem_maximalIdeal.mp hci
  rcases hunit with ⟨u, hu⟩
  refine ⟨i, ?_⟩
  apply le_antisymm
  · rw [hm, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hji : j = i
    · rw [hji]
      have hsum : x = c i * a i + ∑ l : Fin k, c (i.succAbove l) * a (i.succAbove l) := by
        simpa [smul_eq_mul] using (hc.symm.trans (Fin.sum_univ_succAbove (fun j => c j * a j) i))
      have hai : a i = (↑u⁻¹ : R) * (x - ∑ l : Fin k, c (i.succAbove l) * a (i.succAbove l)) := by
        rw [hsum, add_sub_cancel_right, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hai]
      refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert x _)) ?_)
      exact Ideal.sum_mem _ fun l _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem x ⟨l, rfl⟩))
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
      exact Ideal.subset_span (Set.mem_insert_of_mem x ⟨l, rfl⟩)
  · rw [Ideal.span_le, Set.insert_subset_iff]
    refine ⟨hx, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact hm ▸ Ideal.subset_span ⟨i.succAbove l, rfl⟩

private lemma isDomain_of_bot_isPrime {R : Type*} [CommRing R] (h : (⊥ : Ideal R).IsPrime) :
    IsDomain R := by
  haveI : Nontrivial R := ⟨⟨1, 0, fun h10 =>
    h.ne_top (Ideal.eq_top_of_isUnit_mem ⊥ (by rw [h10]; exact Ideal.zero_mem ⊥) isUnit_one)⟩⟩
  haveI : NoZeroDivisors R := ⟨fun {a b} hab => by
    have hmem : a * b ∈ (⊥ : Ideal R) := Ideal.mem_bot.mpr hab
    rcases h.mem_or_mem hmem with ha | hb
    · exact Or.inl (Ideal.mem_bot.mp ha)
    · exact Or.inr (Ideal.mem_bot.mp hb)⟩
  exact NoZeroDivisors.to_isDomain R

private lemma primeHeight_congr {R : Type*} [CommRing R] {P Q : Ideal R} [P.IsPrime] [Q.IsPrime]
    (h : P = Q) : P.primeHeight = Q.primeHeight := by
  subst h; rfl

private lemma primeHeight_eq_zero_of_eq_bot {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (hbot : P = ⊥) : P.primeHeight = 0 := by
  rw [← nonpos_iff_eq_zero]
  change Order.height (⟨P, inferInstance⟩ : PrimeSpectrum R) ≤ (0 : ℕ)
  apply Order.height_le
  intro p hp
  have h0 : p.length = 0 := by
    by_contra hne
    have hlt : (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal < P := by
      have h1 := p.strictMono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (p.length + 1)) < Fin.last p.length by
        change 0 < p.length; omega)
      have h2 : (p (Fin.last p.length)).asIdeal = P := congrArg PrimeSpectrum.asIdeal hp
      rwa [← h2]
    rw [hbot] at hlt
    exact not_lt_bot hlt
  simp [h0]

private lemma primeHeight_eq_zero_of_mem_minimalPrimes {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] (hmin : P ∈ minimalPrimes R) : P.primeHeight = 0 := by
  rw [← nonpos_iff_eq_zero]
  change Order.height (⟨P, inferInstance⟩ : PrimeSpectrum R) ≤ (0 : ℕ)
  apply Order.height_le
  intro p hp
  have h0 : p.length = 0 := by
    by_contra hne
    have hlt : (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal < P := by
      have h1 := p.strictMono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (p.length + 1)) < Fin.last p.length by
        change 0 < p.length; omega)
      have h2 : (p (Fin.last p.length)).asIdeal = P := congrArg PrimeSpectrum.asIdeal hp
      rwa [← h2]
    have hge := hmin.2 ⟨(p ⟨0, Nat.zero_lt_succ _⟩).isPrime, bot_le⟩ (le_of_lt hlt)
    exact (not_le_of_gt hlt) hge
  simp [h0]

private lemma regular_local_ring_isDomain :
    ∀ r : ℕ, ∀ {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (a : Fin r → R),
      (IsLocalRing.maximalIdeal R).primeHeight = r →
      IsLocalRing.maximalIdeal R = Ideal.span (Set.range a) →
      IsDomain R := by
  intro r
  induction r with
  | zero =>
    intro R _ _ _ a _ hm
    have hm_bot : IsLocalRing.maximalIdeal R = ⊥ := by
      rw [hm, Set.range_eq_empty a, Ideal.span_empty]
    have hbot_prime : (⊥ : Ideal R).IsPrime := hm_bot ▸ inferInstance
    exact isDomain_of_bot_isPrime hbot_prime
  | succ k ih =>
    intro R _ _ _ a hht hm
    let m := IsLocalRing.maximalIdeal R
    have hm_not_sq : ¬ m ≤ m ^ 2 := by
      intro hle
      rw [sq, ← smul_eq_mul] at hle
      have hbot : m = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m (IsNoetherian.noetherian m)
          hle (IsLocalRing.maximalIdeal_le_jacobson ⊥)
      have hht0 : m.primeHeight = 0 := primeHeight_eq_zero_of_eq_bot m hbot
      rw [hht0] at hht
      exact Nat.succ_ne_zero k (by exact_mod_cast hht.symm)
    have hmin_fin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hm_not_min : ∀ q ∈ hmin_fin.toFinset, ¬ m ≤ q := by
      intro q hq hmq
      have hqm : q ∈ minimalPrimes R := hmin_fin.mem_toFinset.mp hq
      have hqp : q.IsPrime := Ideal.minimalPrimes_isPrime hqm
      have hEq : m = q := le_antisymm hmq (IsLocalRing.le_maximalIdeal hqp.ne_top)
      have hht0 : m.primeHeight = 0 := primeHeight_eq_zero_of_mem_minimalPrimes m (hEq ▸ hqm)
      rw [hht0] at hht
      exact Nat.succ_ne_zero k (by exact_mod_cast hht.symm)
    obtain ⟨x, hxm, hxm2, hx_not_min⟩ :=
      prime_avoidance_one_nonprime (I := m) (J := m ^ 2) (S := hmin_fin.toFinset)
        (fun q hq => Ideal.minimalPrimes_isPrime (hmin_fin.mem_toFinset.mp hq)) hm_not_sq hm_not_min
    obtain ⟨i, hmi⟩ := local_exchange a hm hxm hxm2
    let R' := R ⧸ Ideal.span {x}
    let π := Ideal.Quotient.mk (Ideal.span {x})
    have hx_ne_top : Ideal.span {x} ≠ ⊤ := fun h =>
      (Ideal.IsPrime.ne_top inferInstance)
        (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem m).mpr hxm))
    haveI : Nontrivial R' := Ideal.Quotient.nontrivial hx_ne_top
    haveI : IsLocalRing R' := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
    let m' := m.map π
    haveI : m'.IsPrime := map_isPrime_mk ((Ideal.span_singleton_le_iff_mem m).mpr hxm)
    have hm'_eq : m' = IsLocalRing.maximalIdeal R' :=
      IsLocalRing.eq_maximalIdeal (map_isMaximal_mk
        ((Ideal.span_singleton_le_iff_mem m).mpr hxm) (IsLocalRing.maximalIdeal.isMaximal R))
    have hm'_span : IsLocalRing.maximalIdeal R' =
        Ideal.span (Set.range (fun j : Fin k => π (a (i.succAbove j)))) := by
      have hmi' : m = Ideal.span (insert x (Set.range (fun j : Fin k => a (i.succAbove j)))) := hmi
      rw [← hm'_eq]
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap, hmi', Ideal.span_le, Set.insert_subset_iff]
        refine ⟨?_, ?_⟩
        · rw [SetLike.mem_coe, Ideal.mem_comap]
          change Ideal.Quotient.mk (Ideal.span {x}) x ∈ Ideal.span (Set.range (fun j : Fin k => π (a (i.succAbove j))))
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))]
          exact Ideal.zero_mem _
        · rintro _ ⟨j, rfl⟩
          exact Ideal.subset_span ⟨j, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.mem_map_of_mem π (hmi' ▸ Ideal.subset_span (Set.mem_insert_of_mem x ⟨j, rfl⟩))
    have hm'_ht : (IsLocalRing.maximalIdeal R').primeHeight = k := by
      rw [← primeHeight_congr hm'_eq]
      have hle : m'.primeHeight + 1 ≤ ((k + 1 : ℕ) : ℕ∞) := by
        rw [← hht]
        exact primeHeight_quotient_add_one_le m x hxm
          (fun q hq => hx_not_min q (hmin_fin.mem_toFinset.mpr hq))
      have hge : ((k + 1 : ℕ) : ℕ∞) ≤ m'.primeHeight + 1 := by
        rw [← hht]
        exact primeHeight_le_quotient_add_one m x hxm
      have hEq := le_antisymm hle hge
      rcases ENat.ne_top_iff_exists.mp
        (fun (htop : m'.primeHeight = ⊤) => by
          rw [htop, top_add, top_le_iff] at hle
          exact ENat.coe_ne_top (k + 1) hle) with ⟨d, hd⟩
      rw [← hd] at hEq ⊢
      have : d + 1 = k + 1 := by exact_mod_cast hEq
      exact_mod_cast Nat.succ.inj this
    haveI : IsDomain R' := ih (fun j : Fin k => π (a (i.succAbove j))) hm'_ht hm'_span
    have hx_prime : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
    obtain ⟨Q0, hQ0_min, hQ0_le⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := Ideal.span {x}) bot_le
    have hx_not_Q0 : x ∉ Q0 := hx_not_min Q0 (hmin_fin.mem_toFinset.mpr hQ0_min)
    have hQ0_prime : Q0.IsPrime := Ideal.minimalPrimes_isPrime hQ0_min
    have hQ0_le_mul : Q0 ≤ m • Q0 := by
      intro z hz
      have hzx : z ∈ Ideal.span {x} := hQ0_le hz
      rw [Ideal.mem_span_singleton] at hzx
      rcases hzx with ⟨u, rfl⟩
      have huQ0 : u ∈ Q0 := (hQ0_prime.mem_or_mem hz).resolve_left hx_not_Q0
      exact Submodule.smul_mem_smul hxm huQ0
    have hQ0_bot : Q0 = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m Q0 (IsNoetherian.noetherian Q0) hQ0_le_mul
        (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    exact isDomain_of_bot_isPrime (hQ0_bot ▸ hQ0_prime)

/-! ### Part 6: Regular sequence lifting & local regularity -/

private lemma isRegular_cons_of_quot {A : Type*} [CommRing A] {b : A} (hb : IsSMulRegular A b)
    {bs : List A}
    (hbs : Sequence.IsRegular (A ⧸ Ideal.span {b}) (bs.map (Ideal.Quotient.mk (Ideal.span {b})))) :
    Sequence.IsRegular A (b :: bs) := by
  rw [RingTheory.Sequence.isRegular_cons_iff']
  refine ⟨hb, ?_⟩
  have hspan_eq : (b • (⊤ : Submodule A A)) = Ideal.span {b} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  let eA : QuotSMulTop b A ≃ₗ[A] (A ⧸ Ideal.span {b}) := Submodule.quotEquivOfEq _ _ hspan_eq
  let eQ : QuotSMulTop b A ≃ₗ[A ⧸ Ideal.span {b}] (A ⧸ Ideal.span {b}) :=
    { toFun := eA
      invFun := eA.symm
      left_inv := eA.left_inv
      right_inv := eA.right_inv
      map_add' := eA.map_add'
      map_smul' := fun rbar y => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
        exact eA.map_smul r y }
  exact (LinearEquiv.isRegular_congr eQ _).mpr hbs

private lemma regular_local_ring_isRegular_seq :
    ∀ r : ℕ, ∀ {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (a : Fin r → R),
      (IsLocalRing.maximalIdeal R).primeHeight = r →
      IsLocalRing.maximalIdeal R = Ideal.span (Set.range a) →
      Sequence.IsRegular R (List.ofFn a) := by
  intro r
  induction r with
  | zero =>
    intro R _ _ _ a _ _
    simp only [List.ofFn_zero]
    exact Sequence.IsRegular.nil R R
  | succ k ih =>
    intro R _ _ _ a hht hm
    haveI : IsDomain R := regular_local_ring_isDomain (k + 1) a hht hm
    have ha0_ne0 : a 0 ≠ 0 := by
      intro h0
      classical
      let s : Finset R := Finset.univ.image (fun j : Fin k => a j.succ)
      have hm_s : IsLocalRing.maximalIdeal R = Ideal.span (s : Set R) := by
        rw [hm]
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          refine Fin.cases ?_ ?_ i
          · rw [h0]; exact Ideal.zero_mem _
          · intro j; exact Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        · rw [Ideal.span_le]
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          exact Ideal.subset_span ⟨j.succ, rfl⟩
      have hmin : IsLocalRing.maximalIdeal R ∈ (Ideal.span (s : Set R)).minimalPrimes := by
        rw [← hm_s]
        exact (Ideal.minimalPrimes_eq_subsingleton_self (I := IsLocalRing.maximalIdeal R)).symm ▸
          Set.mem_singleton _
      have hle := krull_height_theorem k s (le_trans Finset.card_image_le (by simp)) _ hmin
      rw [hht] at hle
      have : k + 1 ≤ k := by exact_mod_cast hle
      omega
    have ha0_reg : IsSMulRegular R (a 0) :=
      isSMulRegular_of_smul_eq_zero_imp_eq_zero (fun x hx => (mul_eq_zero.mp hx).resolve_left ha0_ne0)
    have ha0_m : a 0 ∈ IsLocalRing.maximalIdeal R := hm ▸ Ideal.subset_span ⟨0, rfl⟩
    let R' := R ⧸ Ideal.span {a 0}
    let π := Ideal.Quotient.mk (Ideal.span {a 0})
    have ha0_ne_top : Ideal.span {a 0} ≠ ⊤ := fun h =>
      (Ideal.IsPrime.ne_top inferInstance)
        (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal R)).mpr ha0_m))
    haveI : Nontrivial R' := Ideal.Quotient.nontrivial ha0_ne_top
    haveI : IsLocalRing R' := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
    let m' := (IsLocalRing.maximalIdeal R).map π
    haveI : m'.IsPrime := map_isPrime_mk ((Ideal.span_singleton_le_iff_mem _).mpr ha0_m)
    have hm'_eq : m' = IsLocalRing.maximalIdeal R' :=
      IsLocalRing.eq_maximalIdeal (map_isMaximal_mk
        ((Ideal.span_singleton_le_iff_mem _).mpr ha0_m) (IsLocalRing.maximalIdeal.isMaximal R))
    have hm'_span : IsLocalRing.maximalIdeal R' =
        Ideal.span (Set.range (fun j : Fin k => π (a j.succ))) := by
      rw [← hm'_eq]
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap, hm, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.cases ?_ ?_ i
        · rw [SetLike.mem_coe, Ideal.mem_comap]
          change Ideal.Quotient.mk (Ideal.span {a 0}) (a 0) ∈
            Ideal.span (Set.range (fun j : Fin k => π (a j.succ)))
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (a 0)))]
          exact Ideal.zero_mem _
        · intro j; exact Ideal.subset_span ⟨j, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.mem_map_of_mem π (hm ▸ Ideal.subset_span ⟨j.succ, rfl⟩)
    have hm'_ht : (IsLocalRing.maximalIdeal R').primeHeight = k := by
      rw [← primeHeight_congr hm'_eq]
      have hle : m'.primeHeight + 1 ≤ ((k + 1 : ℕ) : ℕ∞) := by
        rw [← hht]
        refine primeHeight_quotient_add_one_le _ (a 0) ha0_m fun q hq ha0q => ?_
        have hbot : q = ⊥ := le_antisymm (hq.2 ⟨Ideal.bot_prime, bot_le⟩ bot_le) bot_le
        exact ha0_ne0 (Ideal.mem_bot.mp (hbot ▸ ha0q))
      have hge : ((k + 1 : ℕ) : ℕ∞) ≤ m'.primeHeight + 1 := by
        rw [← hht]
        exact primeHeight_le_quotient_add_one _ (a 0) ha0_m
      have hEq := le_antisymm hle hge
      rcases ENat.ne_top_iff_exists.mp
        (fun (htop : m'.primeHeight = ⊤) => by
          rw [htop, top_add, top_le_iff] at hle
          exact ENat.coe_ne_top (k + 1) hle) with ⟨d, hd⟩
      rw [← hd] at hEq ⊢
      have : d + 1 = k + 1 := by exact_mod_cast hEq
      exact_mod_cast Nat.succ.inj this
    have hreg' : Sequence.IsRegular R' (List.ofFn (fun j : Fin k => π (a j.succ))) :=
      ih (fun j : Fin k => π (a j.succ)) hm'_ht hm'_span
    rw [List.ofFn_succ]
    refine isRegular_cons_of_quot ha0_reg ?_
    rwa [List.map_ofFn]

/-! ### Part 7: Homogeneous graded independence of a regular sequence -/

private lemma weight_one_eq_degree {r : ℕ} (d : Fin r →₀ ℕ) :
    Finsupp.weight (1 : Fin r → ℕ) d = d.degree :=
  (congrFun (Finsupp.degree_eq_weight_one (σ := Fin r) (R := ℕ)) d).symm

private lemma finsupp_degree_eq_sum {r : ℕ} (d : Fin r →₀ ℕ) :
    d.degree = ∑ i : Fin r, d i := by
  change (d.sum fun _ n => n) = ∑ i : Fin r, d i
  exact Finsupp.sum_fintype d _ (fun _ => rfl)

private lemma eval_homogeneous_mem_pow {R : Type*} [CommRing R] {r n : ℕ}
    (a : Fin r → R) {F : MvPolynomial (Fin r) R} (hF : F.IsHomogeneous n) :
    MvPolynomial.eval a F ∈ (Ideal.span (Set.range a)) ^ n := by
  rw [F.as_sum, map_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [MvPolynomial.eval_monomial]
  have hdeg : d.degree = n := by
    rw [← weight_one_eq_degree]; exact hF (MvPolynomial.mem_support_iff.mp hd)
  refine Ideal.mul_mem_left _ _ ?_
  rw [← hdeg, Finsupp.prod]
  change (∏ x ∈ d.support, a x ^ d x) ∈ (Ideal.span (Set.range a)) ^ (d.sum fun _ e => e)
  rw [Finsupp.sum]
  clear hd hdeg hF F
  induction d.support using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (d i)) ih

private lemma exists_homogeneous_of_mem_pow {R : Type*} [CommRing R] {r : ℕ}
    (a : Fin r → R) : ∀ n : ℕ, ∀ y ∈ (Ideal.span (Set.range a)) ^ n,
    ∃ F : MvPolynomial (Fin r) R, F.IsHomogeneous n ∧ MvPolynomial.eval a F = y := by
  intro n
  induction n with
  | zero =>
    intro y _
    exact ⟨MvPolynomial.C y, MvPolynomial.isHomogeneous_C (Fin r) y, MvPolynomial.eval_C y⟩
  | succ n ih =>
    intro y hy
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro u hu v hv
      have hu' : u ∈ Submodule.span R (Set.range a) := hu
      rw [mem_span_range_iff_exists_fun] at hu'
      obtain ⟨c, rfl⟩ := hu'
      obtain ⟨V, hVhom, hVeval⟩ := ih v hv
      let U : MvPolynomial (Fin r) R := ∑ i : Fin r, MvPolynomial.C (c i) * MvPolynomial.X i
      have hUhom : U.IsHomogeneous 1 :=
        MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_C_mul_X (c i) i)
      have hUeval : MvPolynomial.eval a U = ∑ i : Fin r, c i • a i := by
        simp [U, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_mul]
      refine ⟨U * V, ?_, ?_⟩
      · simpa [add_comm] using hUhom.mul hVhom
      · rw [map_mul, hUeval, hVeval]
    · rintro x1 x2 ⟨F1, h1, rfl⟩ ⟨F2, h2, rfl⟩
      exact ⟨F1 + F2, h1.add h2, map_add _ _ _⟩

private lemma sup_span_pow_le {R : Type*} [CommRing R] (J : Ideal R) (x : R) :
    ∀ n : ℕ, (J ⊔ Ideal.span {x}) ^ (n + 1) ≤
      J ^ (n + 1) ⊔ Ideal.span {x} * (J ⊔ Ideal.span {x}) ^ n := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    set I := J ⊔ Ideal.span {x}
    rw [pow_succ' I (n + 1), Ideal.mul_le]
    intro a ha b hb
    rcases Submodule.mem_sup.mp ha with ⟨j, hj, w, hw, rfl⟩
    rw [add_mul]
    refine Ideal.add_mem _ ?_ (Ideal.mem_sup_right (Ideal.mul_mem_mul hw hb))
    rcases Submodule.mem_sup.mp (ih hb) with ⟨u, hu, v, hv, rfl⟩
    rw [mul_add]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (by rw [pow_succ']; exact Ideal.mul_mem_mul hj hu)) ?_
    refine Ideal.mem_sup_right ?_
    have h1 : j * v ∈ J * (Ideal.span {x} * I ^ n) := Ideal.mul_mem_mul hj hv
    have h2 : J * (Ideal.span {x} * I ^ n) ≤ Ideal.span {x} * I ^ (n + 1) := by
      rw [mul_left_comm, pow_succ' I n]
      exact Ideal.mul_mono_right (Ideal.mul_mono_left le_sup_left)
    exact h2 h1

private lemma regular_seq_homogeneous_coeff_mem :
    ∀ r : ℕ, ∀ {R : Type*} [CommRing R] (a : Fin r → R),
      Sequence.IsWeaklyRegular R (List.ofFn a) →
      ∀ n : ℕ, ∀ F : MvPolynomial (Fin r) R, F.IsHomogeneous n →
        MvPolynomial.eval a F ∈ (Ideal.span (Set.range a)) ^ (n + 1) →
        ∀ d, F.coeff d ∈ Ideal.span (Set.range a) := by
  intro r
  induction r with
  | zero =>
    intro R _ a _ n F hF heval d
    have hI : Ideal.span (Set.range a) = ⊥ := by
      rw [Set.range_eq_empty a, Ideal.span_empty]
    rw [hI] at heval ⊢
    have hpow : (⊥ : Ideal R) ^ (n + 1) = ⊥ := zero_pow (Nat.succ_ne_zero n)
    rw [hpow, Ideal.mem_bot] at heval
    by_cases h0 : F.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    · have hdeg : d.degree = n := by rw [← weight_one_eq_degree]; exact hF h0
      have hd0 : d = 0 := Subsingleton.elim d 0
      subst hd0
      have hn0 : n = 0 := by simpa [finsupp_degree_eq_sum] using hdeg.symm
      subst hn0
      have hFeq : F = MvPolynomial.C (F.coeff 0) := by
        ext e
        rw [Subsingleton.elim e 0, MvPolynomial.coeff_C, if_pos rfl]
      rw [hFeq, MvPolynomial.eval_C] at heval
      rw [heval]; exact Ideal.zero_mem _
  | succ k ih =>
    intro R _ a hreg
    let a' : Fin k → R := fun i => a i.castSucc
    let x : R := a (Fin.last k)
    let J : Ideal R := Ideal.span (Set.range a')
    let I : Ideal R := Ideal.span (Set.range a)
    have hI_eq : I = J ⊔ Ideal.span {x} := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ ?_ i
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        · intro j; exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
      · refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem I).mpr (Ideal.subset_span ⟨Fin.last k, rfl⟩))
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.subset_span ⟨j.castSucc, rfl⟩
    have hofFn : List.ofFn a = List.ofFn a' ++ [x] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [hofFn, RingTheory.Sequence.isWeaklyRegular_append_iff] at hreg
    rcases hreg with ⟨hreg', hregx⟩
    have hJ_ofList : Ideal.ofList (List.ofFn a') • (⊤ : Submodule R R) = J := by
      change Ideal.ofList (List.ofFn a') • (⊤ : Ideal R) = J
      rw [smul_eq_mul, Ideal.mul_top]
      simp only [Ideal.ofList, J]
      congr 1
      ext y
      simp [List.mem_ofFn]
    have hx_reg : IsSMulRegular (R ⧸ J) x := by
      rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hregx
      let e := Submodule.quotEquivOfEq _ _ hJ_ofList
      exact (LinearEquiv.isSMulRegular_congr e x).mp hregx
    have hx_pow : ∀ m : ℕ, ∀ y : R, x * y ∈ J ^ m → y ∈ J ^ m := by
      intro m
      induction m with
      | zero => intro y _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ m ihm =>
        intro y hxy
        have hym : y ∈ J ^ m := ihm y (Ideal.pow_le_pow_right (Nat.le_succ m) hxy)
        obtain ⟨G, hGhom, hGeval⟩ := exists_homogeneous_of_mem_pow a' m y hym
        have hxG_hom : (MvPolynomial.C x * G).IsHomogeneous m := by
          simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin k) x).mul hGhom
        have hxG_eval : MvPolynomial.eval a' (MvPolynomial.C x * G) ∈ J ^ (m + 1) := by
          rwa [map_mul, MvPolynomial.eval_C, hGeval]
        have hxG_coeff := ih a' hreg' m (MvPolynomial.C x * G) hxG_hom hxG_eval
        rw [← hGeval, G.as_sum, map_sum]
        refine Ideal.sum_mem _ fun d hd => ?_
        have hxd : x * G.coeff d ∈ J := by
          simpa [MvPolynomial.coeff_C_mul] using hxG_coeff d
        have hdJ : G.coeff d ∈ J := mem_of_isSMulRegular_on_quot_of_smul_mem hx_reg hxd
        rw [MvPolynomial.eval_monomial, pow_succ']
        have hmon : (MvPolynomial.monomial d (1 : R)).IsHomogeneous m :=
          MvPolynomial.isHomogeneous_monomial 1
            (by rw [← weight_one_eq_degree]; exact hGhom (MvPolynomial.mem_support_iff.mp hd))
        have hmon_mem : (d.prod fun i e => a' i ^ e) ∈ J ^ m := by
          simpa [MvPolynomial.eval_monomial] using eval_homogeneous_mem_pow a' hmon
        exact Ideal.mul_mem_mul hdJ hmon_mem
    intro n
    induction n with
    | zero =>
      intro F hF heval d
      by_cases h0 : F.coeff d = 0
      · rw [h0]; exact Ideal.zero_mem _
      · have hd0 : d = 0 := by
          have hdeg : ∑ i : Fin (k + 1), d i = 0 := by
            rw [← finsupp_degree_eq_sum, ← weight_one_eq_degree]; exact hF h0
          ext i
          exact Finset.sum_eq_zero_iff.mp hdeg i (Finset.mem_univ i)
        subst hd0
        have hFeq : F = MvPolynomial.C (F.coeff 0) := by
          ext e
          by_cases he : e = 0
          · subst he; simp [MvPolynomial.coeff_C]
          · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
            by_contra hne
            have hdeg : ∑ i : Fin (k + 1), e i = 0 := by
              rw [← finsupp_degree_eq_sum, ← weight_one_eq_degree]; exact hF hne
            exact he (Finsupp.ext fun i => Finset.sum_eq_zero_iff.mp hdeg i (Finset.mem_univ i))
        rw [hFeq, MvPolynomial.eval_C, pow_one] at heval
        exact heval
    | succ m ihn =>
      intro F hF heval
      classical
      let s0 := F.support.filter (fun d => d (Fin.last k) = 0)
      let s1 := F.support.filter (fun d => d (Fin.last k) ≠ 0)
      let proj : (Fin (k + 1) →₀ ℕ) → (Fin k →₀ ℕ) :=
        fun d => d.comapDomain Fin.castSucc (Fin.castSucc_injective k).injOn
      let G : MvPolynomial (Fin k) R := ∑ d ∈ s0, MvPolynomial.monomial (proj d) (F.coeff d)
      let H : MvPolynomial (Fin (k + 1)) R :=
        ∑ d ∈ s1, MvPolynomial.monomial (d - Finsupp.single (Fin.last k) 1) (F.coeff d)
      have hproj_map : ∀ d : Fin (k + 1) →₀ ℕ, d (Fin.last k) = 0 →
          (proj d).mapDomain Fin.castSucc = d := by
        intro d hlast
        ext i
        refine Fin.lastCases ?_ ?_ i
        · rw [hlast, Finsupp.mapDomain_notin_range]
          rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj
        · intro j
          rw [Finsupp.mapDomain_apply (Fin.castSucc_injective k), Finsupp.comapDomain_apply]
      have hGhom : G.IsHomogeneous (m + 1) := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
        apply MvPolynomial.isHomogeneous_monomial
        have hdeg : d.degree = m + 1 := by
          rw [← weight_one_eq_degree]
          exact hF (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hd).1)
        have hlast : d (Fin.last k) = 0 := (Finset.mem_filter.mp hd).2
        rw [finsupp_degree_eq_sum, ← hdeg, finsupp_degree_eq_sum, Fin.sum_univ_castSucc, hlast, add_zero]
        rfl
      have hHhom : H.IsHomogeneous m := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
        apply MvPolynomial.isHomogeneous_monomial
        have hdeg : d.degree = m + 1 := by
          rw [← weight_one_eq_degree]
          exact hF (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hd).1)
        have hpos : 1 ≤ d (Fin.last k) := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hd).2
        let d' : Fin (k + 1) →₀ ℕ := d - Finsupp.single (Fin.last k) 1
        change d'.degree = m
        rw [finsupp_degree_eq_sum, Fin.sum_univ_castSucc]
        rw [finsupp_degree_eq_sum, Fin.sum_univ_castSucc] at hdeg
        have hcast : ∀ j : Fin k, d' j.castSucc = d j.castSucc := by
          intro j
          simp [d', Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne.symm]
        have hlast : d' (Fin.last k) = d (Fin.last k) - 1 := by
          simp [d', Finsupp.tsub_apply]
        simp only [hcast, hlast]
        omega
      have hF_split : F = MvPolynomial.rename Fin.castSucc G + MvPolynomial.X (Fin.last k) * H := by
        rw [F.as_sum, ← Finset.sum_filter_add_sum_filter_not F.support (fun d => d (Fin.last k) = 0)]
        congr 1
        · rw [map_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [MvPolynomial.rename_monomial, hproj_map d (Finset.mem_filter.mp hd).2]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hpos : 1 ≤ d (Fin.last k) := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hd).2
          have hadd : Finsupp.single (Fin.last k) 1 + (d - Finsupp.single (Fin.last k) 1) = d := by
            ext i
            by_cases hi : i = Fin.last k
            · subst hi; simp [Finsupp.tsub_apply, Nat.add_sub_cancel' hpos]
            · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hi)]
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hadd]
      have heval_split : MvPolynomial.eval a F = MvPolynomial.eval a' G + x * MvPolynomial.eval a H := by
        rw [hF_split, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename]
        rfl
      have hIpow : I ^ (m + 2) ≤ J ^ (m + 2) ⊔ Ideal.span {x} * I ^ (m + 1) := by
        rw [hI_eq]; exact sup_span_pow_le J x (m + 1)
      rcases Submodule.mem_sup.mp (hIpow heval) with ⟨u, hu, w, hw, hsum⟩
      have hw_ex : ∃ v ∈ I ^ (m + 1), w = x * v := by
        refine Submodule.mul_induction_on hw ?_ ?_
        · intro r hr v hv
          rw [Ideal.mem_span_singleton] at hr
          rcases hr with ⟨t, rfl⟩
          exact ⟨t * v, Ideal.mul_mem_left _ t hv, by ring⟩
        · rintro _ _ ⟨v1, hv1, rfl⟩ ⟨v2, hv2, rfl⟩
          exact ⟨v1 + v2, Ideal.add_mem _ hv1 hv2, by rw [mul_add]⟩
      rcases hw_ex with ⟨v, hv, rfl⟩
      have hdiff_eq : x * (MvPolynomial.eval a H - v) = u - MvPolynomial.eval a' G := by
        rw [heval_split] at hsum
        linear_combination -hsum
      have hdiff_mem : x * (MvPolynomial.eval a H - v) ∈ J ^ (m + 1) := by
        rw [hdiff_eq]
        exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) hu)
          (eval_homogeneous_mem_pow a' hGhom)
      have hHv_J : MvPolynomial.eval a H - v ∈ J ^ (m + 1) := hx_pow (m + 1) _ hdiff_mem
      have hH_mem : MvPolynomial.eval a H ∈ I ^ (m + 1) := by
        have hJleI : J ^ (m + 1) ≤ I ^ (m + 1) := Ideal.pow_right_mono (hI_eq ▸ le_sup_left) _
        have := Ideal.add_mem _ (hJleI hHv_J) hv
        simpa using this
      have hH_coeff : ∀ d, H.coeff d ∈ I := ihn H hHhom hH_mem
      obtain ⟨W, hWhom, hWeval⟩ := exists_homogeneous_of_mem_pow a' (m + 1) _ hHv_J
      have hGW_hom : (G + MvPolynomial.C x * W).IsHomogeneous (m + 1) :=
        hGhom.add (by simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin k) x).mul hWhom)
      have hGW_eval : MvPolynomial.eval a' (G + MvPolynomial.C x * W) ∈ J ^ (m + 2) := by
        rw [map_add, map_mul, MvPolynomial.eval_C, hWeval, hdiff_eq, add_sub_cancel]
        exact hu
      have hGW_coeff := ih a' hreg' (m + 1) (G + MvPolynomial.C x * W) hGW_hom hGW_eval
      have hG_coeff : ∀ d, G.coeff d ∈ I := by
        intro d
        have h1 : G.coeff d + x * W.coeff d ∈ J := by
          simpa [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul] using hGW_coeff d
        have h1I : G.coeff d + x * W.coeff d ∈ I := (hI_eq ▸ le_sup_left) h1
        have hxW : x * W.coeff d ∈ I :=
          Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Fin.last k, rfl⟩)
        have := I.sub_mem h1I hxW
        simpa using this
      intro d
      rw [hF_split, MvPolynomial.coeff_add]
      refine Ideal.add_mem _ ?_ ?_
      · rw [G.as_sum, map_sum, MvPolynomial.coeff_sum]
        refine Ideal.sum_mem _ fun e _ => ?_
        rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
        split_ifs
        · exact hG_coeff e
        · exact Ideal.zero_mem _
      · rw [H.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
        refine Ideal.sum_mem _ fun e _ => ?_
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
        split_ifs
        · exact hH_coeff e
        · exact Ideal.zero_mem _

/-! ### Part 8: No associated prime contains P, and inductive construction -/

private lemma ker_loc_le_pow {A : Type} [CommRing A] [IsNoetherianRing A]
    (P : Ideal A) [P.IsPrime] (r : ℕ) (h : r = P.primeHeight)
    (a : Fin r → A) (hP : P = Ideal.span (Set.range a)) :
    ∀ n : ℕ, RingHom.ker (algebraMap A (Localization.AtPrime P)) ≤ P ^ n := by
  let R := Localization.AtPrime P
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  let f := algebraMap A R
  have hm_map : P.map f = IsLocalRing.maximalIdeal R :=
    Localization.AtPrime.map_eq_maximalIdeal (I := P)
  have hm_ht : (IsLocalRing.maximalIdeal R).primeHeight = r := by
    rw [primeHeight_localization_atPrime P, ← h]
  have hm_span : IsLocalRing.maximalIdeal R = Ideal.span (Set.range (f ∘ a)) := by
    have h1 : P.map f = (Ideal.span (Set.range a)).map f := congrArg (Ideal.map f) hP
    rw [← hm_map, h1, Ideal.map_span, Set.range_comp]
  have hreg : Sequence.IsRegular R (List.ofFn (f ∘ a)) :=
    regular_local_ring_isRegular_seq r (f ∘ a) hm_ht hm_span
  intro n
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact le_top
  | succ n ih =>
    intro x hx
    have hxn : x ∈ P ^ n := ih hx
    rw [hP] at hxn ⊢
    obtain ⟨F, hFhom, hFeval⟩ := exists_homogeneous_of_mem_pow a n x hxn
    let F' : MvPolynomial (Fin r) R := MvPolynomial.map f F
    have hF'hom : F'.IsHomogeneous n := by
      intro d hd
      rw [MvPolynomial.coeff_map] at hd
      exact hFhom (fun h0 => hd (by rw [h0, map_zero]))
    have hF'eval : MvPolynomial.eval (f ∘ a) F' = 0 := by
      have h1 : MvPolynomial.eval (f ∘ a) (MvPolynomial.map f F) = f (MvPolynomial.eval a F) := by
        rw [MvPolynomial.eval_map]
        exact (MvPolynomial.map_eval₂Hom (RingHom.id A) a f F).symm
      rw [h1, hFeval]
      exact hx
    have hF'mem : MvPolynomial.eval (f ∘ a) F' ∈ (Ideal.span (Set.range (f ∘ a))) ^ (n + 1) := by
      rw [hF'eval]; exact Ideal.zero_mem _
    have hcoeff :=
      regular_seq_homogeneous_coeff_mem r (f ∘ a) hreg.toIsWeaklyRegular n F' hF'hom hF'mem
    rw [← hFeval, F.as_sum, map_sum]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hfd : f (F.coeff d) ∈ IsLocalRing.maximalIdeal R := by
      rw [hm_span, ← MvPolynomial.coeff_map (f := f)]
      exact hcoeff d
    have hdP : F.coeff d ∈ Ideal.span (Set.range a) := by
      rw [← hP, ← IsLocalization.AtPrime.comap_maximalIdeal R P]
      exact hfd
    rw [MvPolynomial.eval_monomial, pow_succ']
    have hmon : (MvPolynomial.monomial d (1 : A)).IsHomogeneous n :=
      MvPolynomial.isHomogeneous_monomial 1
        (by rw [← weight_one_eq_degree]; exact hFhom (MvPolynomial.mem_support_iff.mp hd))
    have hmon_mem : (d.prod fun i e => a i ^ e) ∈ (Ideal.span (Set.range a)) ^ n := by
      simpa [MvPolynomial.eval_monomial] using eval_homogeneous_mem_pow a hmon
    exact Ideal.mul_mem_mul hdP hmon_mem

private lemma not_le_associatedPrime {A : Type} [CommRing A] [IsNoetherianRing A]
    (P : Ideal A) [P.IsPrime] (r : ℕ) (hr : 0 < r) (h : r = P.primeHeight)
    (a : Fin r → A) (hP : P = Ideal.span (Set.range a)) :
    ∀ Q ∈ associatedPrimes A A, ¬ P ≤ Q := by
  intro Q hQ hPQ
  rcases hQ with ⟨hQp, ⟨z, hQeq⟩⟩
  have hz_ne0 : z ≠ 0 := by
    rintro rfl
    have htop : Q = ⊤ := by
      rw [hQeq, eq_top_iff]
      intro y _
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      simp
    exact hQp.ne_top htop
  have hPz : ∀ p ∈ P, p * z = 0 := by
    intro p hp
    have hpQ : p ∈ Q := hPQ hp
    rw [hQeq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hpQ
    simpa [smul_eq_mul] using hpQ
  let R := Localization.AtPrime P
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  let f := algebraMap A R
  have hm_map : P.map f = IsLocalRing.maximalIdeal R :=
    Localization.AtPrime.map_eq_maximalIdeal (I := P)
  have hm_ht : (IsLocalRing.maximalIdeal R).primeHeight = r := by
    rw [primeHeight_localization_atPrime P, ← h]
  have hm_span : IsLocalRing.maximalIdeal R = Ideal.span (Set.range (f ∘ a)) := by
    have h1 : P.map f = (Ideal.span (Set.range a)).map f := congrArg (Ideal.map f) hP
    rw [← hm_map, h1, Ideal.map_span, Set.range_comp]
  haveI : IsDomain R := regular_local_ring_isDomain r (f ∘ a) hm_ht hm_span
  have hex_y : ∃ y ∈ P, f y ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hm_bot : IsLocalRing.maximalIdeal R = ⊥ := by
      rw [← hm_map, eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap, Ideal.mem_bot]
      exact hall y hy
    have hht0 : (IsLocalRing.maximalIdeal R).primeHeight = 0 :=
      primeHeight_eq_zero_of_eq_bot _ hm_bot
    rw [hht0] at hm_ht
    have : r = 0 := by exact_mod_cast hm_ht.symm
    omega
  obtain ⟨y, hyP, hfy0⟩ := hex_y
  have hfz0 : f z = 0 := by
    have hmul : f y * f z = 0 := by rw [← map_mul, hPz y hyP, map_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hfy0
  have hz_inf : z ∈ (⨅ n : ℕ, P ^ n : Ideal A) := by
    rw [Ideal.mem_iInf]
    intro n
    exact ker_loc_le_pow P r h a hP n hfz0
  obtain ⟨c, hcP, hc_ann⟩ := krull_intersection P
  have h1 : (1 - c) * z = 0 := hc_ann z hz_inf
  have h2 : c * z = 0 := hPz c hcP
  have hz0 : z = 0 := by linear_combination h1 + h2
  exact hz_ne0 hz0

private lemma isSMulRegular_of_not_mem_associatedPrimes {A : Type*} [CommRing A] [IsNoetherianRing A]
    {b : A} (hb : ∀ Q ∈ associatedPrimes A A, b ∉ Q) : IsSMulRegular A b := by
  have hbi : ⋃ Q ∈ associatedPrimes A A, (Q : Set A) = {x : A | ¬ IsSMulRegular A x} :=
    biUnion_associatedPrimes_eq_compl_regular A A
  by_contra hnot
  have hmem : b ∈ ⋃ Q ∈ associatedPrimes A A, (Q : Set A) := hbi.symm ▸ hnot
  rw [Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨Q, hQ, hbQ⟩
  exact hb Q hQ hbQ

private lemma exists_isRegular_and_eq_ofList_aux :
    ∀ k : ℕ, ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (P : Ideal A) [P.IsPrime],
      (k + 1 : ℕ) = P.primeHeight →
      ∀ (a : Fin (k + 1) → A), P = Ideal.span (Set.range a) →
      ∃ b : List A, Sequence.IsRegular A b ∧ P = Ideal.ofList b := by
  intro k
  induction k with
  | zero =>
    intro A _ _ P _ hht a hP
    have hnot_le := not_le_associatedPrime P 1 Nat.zero_lt_one hht a hP
    have hrange : Set.range a = {a 0} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ => by rw [← hi, Fin.eq_zero i], fun h => ⟨0, h.symm⟩⟩
    have ha0_reg : IsSMulRegular A (a 0) := by
      refine isSMulRegular_of_not_mem_associatedPrimes fun Q hQ ha0Q => hnot_le Q hQ ?_
      rw [hP, hrange, Ideal.span_singleton_le_iff_mem]
      exact ha0Q
    refine ⟨[a 0], ?_, ?_⟩
    · rw [RingTheory.Sequence.isRegular_cons_iff]
      refine ⟨ha0_reg, ?_⟩
      have hspan_eq : (a 0 • (⊤ : Submodule A A)) = P := by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top, hP, hrange]
      let e : QuotSMulTop (a 0) A ≃ₗ[A] (A ⧸ P) := Submodule.quotEquivOfEq _ _ hspan_eq
      rw [LinearEquiv.isRegular_congr e []]
      haveI : Nontrivial (A ⧸ P) := Ideal.Quotient.nontrivial (Ideal.IsPrime.ne_top inferInstance)
      exact Sequence.IsRegular.nil A (A ⧸ P)
    · rw [Ideal.ofList_singleton, hP, hrange]
  | succ k ih =>
    intro A _ _ P _ hht a hP
    classical
    have hnot_le := not_le_associatedPrime P (k + 2) (Nat.succ_pos _) hht a hP
    let a' : Fin (k + 1) → A := fun j => a j.succ
    let I : Ideal A := Ideal.span (Set.range a')
    have hP_sup : P = Ideal.span {a 0} ⊔ I := by
      rw [hP]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.cases ?_ ?_ i
        · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
        · intro j; exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
      · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨0, rfl⟩)) ?_
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.subset_span ⟨j.succ, rfl⟩
    have hass_fin : (associatedPrimes A A).Finite := associatedPrimes_finite
    obtain ⟨x, hxI, hb0_avoid⟩ :=
      prime_avoidance_coset (I := I) (a := a 0) (S := hass_fin.toFinset)
        (fun Q hQ => (hass_fin.mem_toFinset.mp hQ).1)
        (fun Q hQ hle => hnot_le Q (hass_fin.mem_toFinset.mp hQ) (hP_sup ▸ hle))
    set b0 : A := a 0 + x
    have hb0_reg : IsSMulRegular A b0 :=
      isSMulRegular_of_not_mem_associatedPrimes fun Q hQ =>
        hb0_avoid Q (hass_fin.mem_toFinset.mpr hQ)
    have hb0_P : b0 ∈ P := hP_sup ▸ Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
      (Ideal.mem_sup_right hxI)
    have hP_sup' : P = Ideal.span {b0} ⊔ I := by
      rw [hP_sup]
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        rw [Ideal.span_singleton_le_iff_mem]
        have : a 0 = b0 - x := by simp [b0]
        rw [this]
        exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl)) (Ideal.mem_sup_right hxI)
      · refine sup_le ?_ le_sup_right
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl)) (Ideal.mem_sup_right hxI)
    have hb0_not_min : ∀ q ∈ minimalPrimes A, b0 ∉ q := by
      intro q hq hb0q
      have hdisj := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hq
      have hnzd : b0 ∈ nonZeroDivisors A := by
        rw [mem_nonZeroDivisors_iff]
        intro y hy
        exact hb0_reg (by simpa [smul_eq_mul, mul_comm] using hy)
      exact Set.disjoint_left.mp hdisj hb0q hnzd
    let B := A ⧸ Ideal.span {b0}
    let π := Ideal.Quotient.mk (Ideal.span {b0})
    let P' := P.map π
    haveI : P'.IsPrime := map_isPrime_mk ((Ideal.span_singleton_le_iff_mem P).mpr hb0_P)
    have hP'_span : P' = Ideal.span (Set.range (π ∘ a')) := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap, hP_sup']
        refine sup_le ?_ ?_
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
          change Ideal.Quotient.mk (Ideal.span {b0}) b0 ∈ Ideal.span (Set.range (π ∘ a'))
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton b0))]
          exact Ideal.zero_mem _
        · rw [Ideal.span_le]
          rintro _ ⟨j, rfl⟩
          exact Ideal.subset_span ⟨j, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.mem_map_of_mem π (hP_sup' ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    have hP'_ht : ((k + 1 : ℕ) : ℕ∞) = P'.primeHeight := by
      have hle : P'.primeHeight + 1 ≤ ((k + 2 : ℕ) : ℕ∞) := by
        rw [hht]
        exact primeHeight_quotient_add_one_le P b0 hb0_P hb0_not_min
      have hge : ((k + 2 : ℕ) : ℕ∞) ≤ P'.primeHeight + 1 := by
        rw [hht]
        exact primeHeight_le_quotient_add_one P b0 hb0_P
      have hEq := le_antisymm hle hge
      rcases ENat.ne_top_iff_exists.mp
        (fun (htop : P'.primeHeight = ⊤) => by
          rw [htop, top_add, top_le_iff] at hle
          exact ENat.coe_ne_top (k + 2) hle) with ⟨d, hd⟩
      rw [← hd] at hEq ⊢
      have : d + 1 = k + 2 := by exact_mod_cast hEq
      have : d = k + 1 := by omega
      exact_mod_cast this.symm
    obtain ⟨bs', hbs'_reg, hP'_list⟩ := ih P' hP'_ht (π ∘ a') hP'_span
    choose lift hlift using fun y : B => Ideal.Quotient.mk_surjective (I := Ideal.span {b0}) y
    let bs : List A := bs'.map lift
    have hbs_map : bs.map π = bs' := by
      change (bs'.map lift).map (Ideal.Quotient.mk (Ideal.span {b0})) = bs'
      rw [List.map_map]
      simp [Function.comp_def, hlift]
    refine ⟨b0 :: bs, isRegular_cons_of_quot hb0_reg (hbs_map.symm ▸ hbs'_reg), ?_⟩
    have hofList_cons : Ideal.ofList (b0 :: bs) = Ideal.span {b0} ⊔ Ideal.ofList bs := by
      simp only [Ideal.ofList, List.mem_cons]
      rw [← Ideal.span_union, Set.singleton_union]
      rfl
    rw [hofList_cons]
    have hP'_map : (Ideal.ofList bs).map π = P' := by
      rw [hP'_list, ← hbs_map]
      simp [Ideal.ofList, Ideal.map_span, Set.image]
    have hcm := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective (Ideal.ofList bs)
    have hcmP := comap_map_mk_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hb0_P)
    have hker : Ideal.comap π ⊥ = Ideal.span {b0} := by
      ext y; exact Ideal.Quotient.eq_zero_iff_mem
    rw [hP'_map] at hcm
    rw [← hcmP, hcm, hker, sup_comm]

end

/--Let \( A \) be a Noetherian ring, and suppose that \( P \) is a height \( r > 0 \) prime ideal
generated by \( r \) elements, which may **not** be a regular sequence. Show that \( P \) can be
generated by an \( A \)-sequence.-/
theorem exists_isRegular_and_eq_ofList {A : Type} [CommRing A] [IsNoetherianRing A] (P : Ideal A) [P.IsPrime] (r : ℕ)
    (hr : 0 < r) (h : r = P.primeHeight) (a : Fin r → A) (hP : P = Ideal.span (Set.range a)) :
    ∃ b : List A, Sequence.IsRegular A b ∧ P = Ideal.ofList b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact exists_isRegular_and_eq_ofList_aux k P h a hP
