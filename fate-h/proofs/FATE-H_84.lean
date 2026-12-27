import Mathlib

private lemma isPrincipalIdealRing_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, IsPrincipalIdealRing (R i)] :
    IsPrincipalIdealRing (∀ i, R i) := by
  constructor
  intro I
  let J : ∀ i, Ideal (R i) := fun i => Ideal.map (Pi.evalRingHom R i) I
  let g : ∀ i, R i := fun i => Submodule.IsPrincipal.generator (J i)
  have hgen : ∀ i, ∃ x ∈ I, x i = g i := by
    intro i
    have hgi : g i ∈ J i := Submodule.IsPrincipal.generator_mem (J i)
    have hsurj : Function.Surjective (Pi.evalRingHom R i) := Function.surjective_eval i
    obtain ⟨x, hxI, hxi⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hgi
    exact ⟨x, hxI, hxi⟩
  choose x hxI hxi using hgen
  have hgI : g ∈ I := by
    have hsum : ∑ i : ι, Pi.single i (1 : R i) * x i = g := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Pi.single_eq_same, hxi]
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    rw [← hsum]
    exact I.sum_mem fun i _ => I.mul_mem_left _ (hxI i)
  refine ⟨⟨g, ?_⟩⟩
  apply le_antisymm
  · intro y hy
    have hdvd : ∀ i, ∃ c : R i, y i = c * g i := by
      intro i
      have hyi : y i ∈ J i := Ideal.mem_map_of_mem (Pi.evalRingHom R i) hy
      rw [← Submodule.IsPrincipal.span_singleton_generator (J i)] at hyi
      rw [Submodule.mem_span_singleton] at hyi
      obtain ⟨c, hc⟩ := hyi
      exact ⟨c, hc.symm⟩
    choose c hc using hdvd
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    ext i
    exact (hc i).symm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hgI

private lemma isPrincipalIdealRing_quot_prime_pow {A : Type} [CommRing A]
    [IsDedekindDomain A] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) (n : ℕ) :
    IsPrincipalIdealRing (A ⧸ P ^ n) := by
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  haveI : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  haveI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP (Localization.AtPrime P)
  let f : A →+* A ⧸ P ^ n := Ideal.Quotient.mk (P ^ n)
  have hunit : ∀ y : P.primeCompl, IsUnit (f y) := by
    intro ⟨y, hy⟩
    have hcop1 : IsCoprime (Ideal.span {y}) P := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have hpeq : P = Ideal.span {y} ⊔ P := hPmax.eq_of_le hne le_sup_right
      have hyP : y ∈ P := by
        rw [hpeq]
        exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton y))
      exact hy hyP
    have hcopn : Ideal.span {y} ⊔ P ^ n = ⊤ :=
      (Ideal.isCoprime_iff_sup_eq).mp (hcop1.pow_right (n := n))
    have h1 : (1 : A) ∈ Ideal.span {y} ⊔ P ^ n := by
      rw [hcopn]
      trivial
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨u, hu, v, hv, huv⟩
    rw [Ideal.mem_span_singleton] at hu
    rcases hu with ⟨r, rfl⟩
    have hfv : f v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
    have hmul : f y * f r = 1 := by
      have h1' := congrArg f huv
      rw [map_add, map_mul, map_one, hfv, add_zero] at h1'
      exact h1'
    exact isUnit_of_mul_eq_one (f y) (f r) hmul
  let g : Localization.AtPrime P →+* A ⧸ P ^ n := IsLocalization.lift hunit
  have hgsurj : Function.Surjective g := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨algebraMap A (Localization.AtPrime P) x, IsLocalization.lift_eq hunit x⟩
  exact IsPrincipalIdealRing.of_surjective g hgsurj

private lemma ideal_mul_eq_inf_of_isCoprime {A : Type*} [CommRing A] {I J : Ideal A}
    (h : IsCoprime I J) : I * J = I ⊓ J := by
  apply le_antisymm Ideal.mul_le_inf
  intro x ⟨hxI, hxJ⟩
  have h1 : (1 : A) ∈ I ⊔ J := by
    rw [Ideal.isCoprime_iff_sup_eq.mp h]
    trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨u, hu, v, hv, huv⟩
  have hx : x = u * x + x * v := by
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * (u + v) := by rw [huv]
      _ = u * x + x * v := by ring
  rw [hx]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul hu hxJ) (Ideal.mul_mem_mul hxI hv)

private lemma ideal_finset_prod_eq_iInf {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Ideal A) (h : Set.Pairwise (s : Set ι) fun i j => IsCoprime (f i) (f j)) :
    ∏ i ∈ s, f i = ⨅ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert a s ha ih =>
    have hs : Set.Pairwise (s : Set ι) fun i j => IsCoprime (f i) (f j) :=
      h.mono (by simp)
    rw [Finset.prod_insert ha]
    have hinf : (⨅ i ∈ insert a s, f i) = f a ⊓ ⨅ i ∈ s, f i := by
      simp [iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
    rw [hinf, ← ih hs]
    apply ideal_mul_eq_inf_of_isCoprime
    apply IsCoprime.prod_right
    intro i hi
    exact h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (by rintro rfl; exact ha hi)

/-- Let $A$ be a Dedekind domain and $\mathfrak{a} \neq 0$ an ideal in $A$. Show that every ideal in
 $A/\mathfrak{a}$ is principal. -/
theorem isPrincipalIdealRing_quot_of_isDedekind {A : Type} [CommRing A]
    [IsDedekindDomain A] (a : Ideal A) (ha : a ≠ ⊥) :
    IsPrincipalIdealRing (A ⧸ a) := by
  classical
  let M : Multiset (Ideal A) := UniqueFactorizationMonoid.normalizedFactors a
  have hprod : M.prod = a := prod_normalizedFactors_eq_self ha
  let s : Finset (Ideal A) := M.toFinset
  have hMprod : M.prod = ∏ P ∈ s, P ^ M.count P := Finset.prod_multiset_count M
  have hPprime : ∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥ := by
    intro P hP
    have hPM : P ∈ M := Multiset.mem_toFinset.mp hP
    have hp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPM
    exact ⟨Ideal.isPrime_of_prime hp, hp.ne_zero⟩
  have hpair : Set.Pairwise (s : Set (Ideal A)) fun P Q =>
      IsCoprime (P ^ M.count P) (Q ^ M.count Q) := by
    intro P hP Q hQ hne
    have hP' := hPprime P hP
    have hQ' := hPprime Q hQ
    have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal hP'.1 hP'.2
    have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ'.1 hQ'.2
    have hcop : IsCoprime P Q :=
      Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne hPmax hQmax hne)
    exact hcop.pow
  have ha_eq : a = ⨅ P : s, P.1 ^ M.count P.1 := by
    rw [← hprod, hMprod, ideal_finset_prod_eq_iInf s (fun P => P ^ M.count P) hpair]
    rw [iInf_subtype']
  let f : s → Ideal A := fun P => P.1 ^ M.count P.1
  have hf_pair : Pairwise fun i j : s => IsCoprime (f i) (f j) := by
    intro i j hij
    exact hpair i.2 j.2 (fun h => hij (Subtype.ext h))
  haveI : ∀ i : s, IsPrincipalIdealRing (A ⧸ f i) := by
    intro i
    have hi := hPprime i.1 i.2
    haveI : i.1.IsPrime := hi.1
    exact isPrincipalIdealRing_quot_prime_pow i.1 hi.2 (M.count i.1)
  haveI : IsPrincipalIdealRing (∀ i : s, A ⧸ f i) := isPrincipalIdealRing_pi
  let e := Ideal.quotientInfRingEquivPiQuotient f hf_pair
  rw [ha_eq]
  exact IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
