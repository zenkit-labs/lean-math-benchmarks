import Mathlib

open RingTheory

namespace FateX66

open scoped Pointwise List

private lemma mem_smul_top_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (x : M) : x ∈ (a • (⊤ : Submodule R M)) ↔ ∃ y : M, a • y = x := by
  change x ∈ Submodule.map (DistribMulAction.toLinearMap R M a) ⊤ ↔ _
  simp

private lemma list_take_succ_eq {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi]
  rfl

-- 1. Linear equivalence between QuotSMulTop a (QuotSMulTop b M) and QuotSMulTop b (QuotSMulTop a M)
private def quotSMulTop_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b : R) : QuotSMulTop a (QuotSMulTop b M) ≃ₗ[R] QuotSMulTop b (QuotSMulTop a M) :=
  Submodule.quotEquivOfEq (a • (⊤ : Submodule R (QuotSMulTop b M)))
    (Ideal.ofList [a] • (⊤ : Submodule R (QuotSMulTop b M)))
    (by rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]) ≪≫ₗ
  (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M b [a]).symm ≪≫ₗ
  Submodule.quotEquivOfEq (Ideal.ofList [b, a] • (⊤ : Submodule R M))
    (Ideal.ofList [a, b] • (⊤ : Submodule R M))
    (by rw [Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq,
            Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, sup_comm]) ≪≫ₗ
  Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M a [b] ≪≫ₗ
  Submodule.quotEquivOfEq (Ideal.ofList [b] • (⊤ : Submodule R (QuotSMulTop a M)))
    (b • (⊤ : Submodule R (QuotSMulTop a M)))
    (by rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul])

-- 2. Finiteness of associatedPrimes for a Noetherian module over a Noetherian ring
private lemma associatedPrimes_quot_prime {R : Type*} [CommRing R] (P : Ideal R) [hP : P.IsPrime] :
    associatedPrimes R (R ⧸ P) ⊆ {P} := by
  intro Q hQ
  rw [Set.mem_singleton_iff]
  rcases hQ with ⟨hQprime, x, hx⟩
  have hx0 : x ≠ 0 := by
    intro h0
    apply hQprime.ne_top
    rw [hx, h0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hrP : r ∉ P := by
    intro hr
    exact hx0 ((Ideal.Quotient.eq_zero_iff_mem).mpr hr)
  ext a
  rw [hx, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  change a • Ideal.Quotient.mk P r = 0 ↔ a ∈ P
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun har => (hP.mem_or_mem har).resolve_right hrP, fun ha => P.mul_mem_right r ha⟩

private lemma associatedPrimes_short_exact {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    associatedPrimes R M ⊆ associatedPrimes R N ∪ associatedPrimes R (M ⧸ N) := by
  intro Q hQ
  rcases hQ with ⟨hQprime, y, hy⟩
  have hy0 : y ≠ 0 := by
    intro h0
    apply hQprime.ne_top
    rw [hy, h0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
  by_cases h_inter : ∃ r : R, r • y ∈ N ∧ r • y ≠ 0
  · left
    obtain ⟨r, hryN, hry0⟩ := h_inter
    have hrQ : r ∉ Q := by
      rw [hy, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hry0
    refine ⟨hQprime, ⟨r • y, hryN⟩, ?_⟩
    ext a
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    have hiff : a • (⟨r • y, hryN⟩ : N) = 0 ↔ (a * r) • y = 0 := by
      rw [Subtype.ext_iff]
      simp [mul_smul]
    rw [hiff]
    have hmem : (a * r) • y = 0 ↔ a * r ∈ Q := by
      rw [hy, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    rw [hmem]
    exact ⟨fun ha => Q.mul_mem_right r ha, fun har => (hQprime.mem_or_mem har).resolve_right hrQ⟩
  · right
    push_neg at h_inter
    refine ⟨hQprime, N.mkQ y, ?_⟩
    ext a
    rw [hy, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      LinearMap.toSpanSingleton_apply, ← map_smul, N.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h0 => h0 ▸ N.zero_mem, fun hN => h_inter a hN⟩

private lemma associatedPrimes_finite {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [hM : IsNoetherian R M] :
    (associatedPrimes R M).Finite := by
  let S : Set (Submodule R M) := { N | (associatedPrimes R N).Finite }
  have hbot : (⊥ : Submodule R M) ∈ S := by
    change (associatedPrimes R (⊥ : Submodule R M)).Finite
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.finite_empty
  obtain ⟨N, hNS, hNmax⟩ := set_has_maximal_iff_noetherian.mpr hM S ⟨⊥, hbot⟩
  have hNtop : N = ⊤ := by
    by_contra hne
    haveI : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_of_lt_top N (lt_top_iff_ne_top.mpr hne)
    obtain ⟨P, hP⟩ := associatedPrimes.nonempty R (M ⧸ N)
    haveI hPprime : P.IsPrime := hP.1
    obtain ⟨xbar, hxbar⟩ := hP.2
    obtain ⟨x, rfl⟩ := N.mkQ_surjective xbar
    have hxN : x ∉ N := by
      intro hx
      apply hPprime.ne_top
      have h0 : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hx
      rw [hxbar, h0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
    let N' : Submodule R M := N ⊔ Submodule.span R {x}
    have hle : N ≤ N' := le_sup_left
    have hlt : N < N' := lt_of_le_of_ne hle (fun heq => hxN (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))))
    let Nsub : Submodule R N' := N.comap N'.subtype
    have hN_equiv : Nsub ≃ₗ[R] N :=
      { toFun := fun a => ⟨a.1.1, a.2⟩
        invFun := fun a => ⟨⟨a.1, hle a.2⟩, a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let φ : R →ₗ[R] (N' ⧸ Nsub) :=
      Nsub.mkQ.comp (LinearMap.toSpanSingleton R N' ⟨x, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))⟩)
    have hker : LinearMap.ker φ = P := by
      ext r
      rw [LinearMap.mem_ker, hxbar, LinearMap.mem_ker]
      simp only [φ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      rfl
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨y, hy⟩, rfl⟩ := Nsub.mkQ_surjective q
      rcases Submodule.mem_sup.mp hy with ⟨n, hn, z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      simp only [φ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      change r • x - (n + r • x) ∈ N
      simpa using N.neg_mem hn
    let eQuot : (R ⧸ P) ≃ₗ[R] (N' ⧸ Nsub) :=
      (Submodule.quotEquivOfEq P (LinearMap.ker φ) hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)
    have hN'_fin : (associatedPrimes R N').Finite := by
      have hsub := associatedPrimes_short_exact Nsub
      refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsub
      · rw [LinearEquiv.AssociatedPrimes.eq hN_equiv]
        exact hNS
      · rw [← LinearEquiv.AssociatedPrimes.eq eQuot]
        exact Set.Finite.subset (Set.finite_singleton P) (associatedPrimes_quot_prime P)
    exact hNmax N' hN'_fin hlt
  have eTop : (⊤ : Submodule R M) ≃ₗ[R] M := Submodule.topEquiv
  rw [← LinearEquiv.AssociatedPrimes.eq eTop, ← hNtop]
  exact hNS

-- 3. Prime avoidance helpers
private lemma prime_avoidance_ideal {R : Type*} [CommRing R]
    (s : Finset (Ideal R)) (hs : ∀ P ∈ s, P.IsPrime) (I : Ideal R) (hI : ∀ P ∈ s, ¬ I ≤ P) :
    ∃ x ∈ I, ∀ P ∈ s, x ∉ P := by
  by_contra h
  push_neg at h
  have hsub : (I : Set R) ⊆ ⋃ P ∈ (s : Set (Ideal R)), (P : Set R) := by
    intro x hx
    obtain ⟨P, hPs, hxP⟩ := h x hx
    exact Set.mem_biUnion hPs hxP
  obtain ⟨P, hPs, hIP⟩ := (Ideal.subset_union_prime (⊥ : Ideal R) (⊥ : Ideal R)
    (fun P hP _ _ => hs P hP)).mp hsub
  exact hI P hPs hIP

private lemma davis_prime_avoidance {R : Type*} [CommRing R]
    (s : Finset (Ideal R)) (hs : ∀ P ∈ s, P.IsPrime) (x : R) (J : Ideal R)
    (hI : ∀ P ∈ s, ¬ (Ideal.span {x} ⊔ J ≤ P)) :
    ∃ a ∈ J, ∀ P ∈ s, x + a ∉ P := by
  classical
  let M : Finset (Ideal R) := s.filter (fun P => ∀ Q ∈ s, P ≤ Q → P = Q)
  have hcover : ∀ P ∈ s, ∃ Q ∈ M, P ≤ Q := by
    intro P hPs
    let above := s.filter (fun Q => P ≤ Q)
    have hne : above.Nonempty := ⟨P, Finset.mem_filter.mpr ⟨hPs, le_rfl⟩⟩
    obtain ⟨Q, hQabove, hQmax⟩ := above.exists_maximal hne
    have hQs : Q ∈ s := (Finset.mem_filter.mp hQabove).1
    have hPQ : P ≤ Q := (Finset.mem_filter.mp hQabove).2
    refine ⟨Q, Finset.mem_filter.mpr ⟨hQs, fun Q' hQ's hQQ' => ?_⟩, hPQ⟩
    have hQ'above : Q' ∈ above := Finset.mem_filter.mpr ⟨hQ's, le_trans hPQ hQQ'⟩
    by_contra hne'
    exact hQmax Q' hQ'above (lt_of_le_of_ne hQQ' hne')
  let A : Finset (Ideal R) := M.filter (fun P => x ∈ P)
  let B : Finset (Ideal R) := M.filter (fun P => x ∉ P)
  let K : Ideal R := J ⊓ B.inf id
  have hK : ∀ P ∈ A, ¬ K ≤ P := by
    intro P hPA hKP
    have hPM : P ∈ M := (Finset.mem_filter.mp hPA).1
    have hPs : P ∈ s := (Finset.mem_filter.mp hPM).1
    have hxP : x ∈ P := (Finset.mem_filter.mp hPA).2
    have hPprime : P.IsPrime := hs P hPs
    rcases hPprime.inf_le.mp hKP with hJP | hBP
    · exact hI P hPs (sup_le ((Ideal.span_singleton_le_iff_mem P).mpr hxP) hJP)
    · obtain ⟨Q, hQB, hQP⟩ := (Ideal.IsPrime.inf_le' hPprime).mp hBP
      have hQM : Q ∈ M := (Finset.mem_filter.mp hQB).1
      have hxQ : x ∉ Q := (Finset.mem_filter.mp hQB).2
      have hQP_eq : Q = P := (Finset.mem_filter.mp hQM).2 P hPs hQP
      exact hxQ (hQP_eq ▸ hxP)
  obtain ⟨a, haK, haA⟩ := prime_avoidance_ideal A
    (fun P hPA => hs P (Finset.mem_filter.mp (Finset.mem_filter.mp hPA).1).1) K hK
  refine ⟨a, haK.1, fun P hPs hxaP => ?_⟩
  obtain ⟨Q, hQM, hPQ⟩ := hcover P hPs
  have hxaQ : x + a ∈ Q := hPQ hxaP
  by_cases hxQ : x ∈ Q
  · have hQA : Q ∈ A := Finset.mem_filter.mpr ⟨hQM, hxQ⟩
    have haQ : a ∈ Q := by simpa using Q.sub_mem hxaQ hxQ
    exact haA Q hQA haQ
  · have hQB : Q ∈ B := Finset.mem_filter.mpr ⟨hQM, hxQ⟩
    have haQ : a ∈ Q := (Finset.inf_le (f := id) hQB) haK.2
    have hxQ' : x ∈ Q := by simpa using Q.sub_mem hxaQ haQ
    exact hxQ hxQ'

-- 4. 3-line swap lemma for SMul-regular elements
private lemma isSMulRegular_swap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : R} (ha : IsSMulRegular M a) (hb : IsSMulRegular (QuotSMulTop a M) b) :
    IsSMulRegular (QuotSMulTop b M) a := by
  rw [isSMulRegular_on_quot_iff_smul_mem_implies_mem]
  intro x hx
  rcases (mem_smul_top_iff b (a • x)).mp hx with ⟨y, hy⟩
  have hby : b • y ∈ (a • (⊤ : Submodule R M)) := (mem_smul_top_iff a (b • y)).mpr ⟨x, hy.symm⟩
  have hy_mem : y ∈ (a • (⊤ : Submodule R M)) :=
    mem_of_isSMulRegular_on_quot_of_smul_mem hb hby
  rcases (mem_smul_top_iff a y).mp hy_mem with ⟨z, rfl⟩
  have hzero : a • (x - b • z) = 0 := by
    rw [smul_sub, ← hy, smul_comm, sub_self]
  have hxz : x = b • z := sub_eq_zero.mp (ha.eq_zero_of_smul_eq_zero hzero)
  exact (mem_smul_top_iff b x).mpr ⟨z, hxz.symm⟩

-- 5. Step A (6-line s = 1 lemma)
private lemma not_le_associatedPrime_of_regular_two {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} {x₁ x₂ y : R} (hx₁I : x₁ ∈ I) (hx₂I : x₂ ∈ I)
    (hx₁ : IsSMulRegular M x₁) (hx₂ : IsSMulRegular (QuotSMulTop x₁ M) x₂) (hy : IsSMulRegular M y)
    {P : Ideal R} (hP : P ∈ associatedPrimes R (QuotSMulTop y M)) : ¬ I ≤ P := by
  intro hIP
  rcases hP with ⟨hPprime, mbar, hmbar⟩
  obtain ⟨m, rfl⟩ := (y • (⊤ : Submodule R M)).mkQ_surjective mbar
  have hm_not : m ∉ (y • (⊤ : Submodule R M)) := by
    intro hm
    apply hPprime.ne_top
    have h0 : (y • (⊤ : Submodule R M)).mkQ m = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
    rw [hmbar, h0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
  have hx₁m : x₁ • m ∈ (y • (⊤ : Submodule R M)) := by
    have h1 : x₁ ∈ LinearMap.ker (LinearMap.toSpanSingleton R (QuotSMulTop y M) ((y • (⊤ : Submodule R M)).mkQ m)) :=
      hmbar ▸ hIP hx₁I
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  have hx₂m : x₂ • m ∈ (y • (⊤ : Submodule R M)) := by
    have h2 : x₂ ∈ LinearMap.ker (LinearMap.toSpanSingleton R (QuotSMulTop y M) ((y • (⊤ : Submodule R M)).mkQ m)) :=
      hmbar ▸ hIP hx₂I
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h2
    exact h2
  rcases (mem_smul_top_iff y (x₁ • m)).mp hx₁m with ⟨m₁, hm₁⟩
  rcases (mem_smul_top_iff y (x₂ • m)).mp hx₂m with ⟨m₂, hm₂⟩
  have hzero1 : y • (x₁ • m₂ - x₂ • m₁) = 0 := by
    rw [smul_sub, smul_comm y x₁ m₂, smul_comm y x₂ m₁, hm₂, hm₁, smul_comm x₁ x₂ m, sub_self]
  have heq1 : x₁ • m₂ = x₂ • m₁ := sub_eq_zero.mp (hy.eq_zero_of_smul_eq_zero hzero1)
  have hx₂m₁ : x₂ • m₁ ∈ (x₁ • (⊤ : Submodule R M)) := (mem_smul_top_iff x₁ (x₂ • m₁)).mpr ⟨m₂, heq1⟩
  have hm₁_mem : m₁ ∈ (x₁ • (⊤ : Submodule R M)) :=
    mem_of_isSMulRegular_on_quot_of_smul_mem hx₂ hx₂m₁
  rcases (mem_smul_top_iff x₁ m₁).mp hm₁_mem with ⟨m', rfl⟩
  have hzero2 : x₁ • (m - y • m') = 0 := by
    rw [smul_sub, ← hm₁, smul_comm, sub_self]
  have hm_eq : m = y • m' := sub_eq_zero.mp (hx₁.eq_zero_of_smul_eq_zero hzero2)
  exact hm_not ((mem_smul_top_iff y m).mpr ⟨m', hm_eq.symm⟩)

private def quotOfListAppendSingletonEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (rs : List R) (r : R) :
    (M ⧸ (Ideal.ofList (rs ++ [r]) • ⊤ : Submodule R M)) ≃ₗ[R]
      QuotSMulTop r (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) :=
  Submodule.quotEquivOfEq _ _ (by
    congr 1
    rw [Ideal.ofList_append, Ideal.ofList_singleton, sup_comm, ← Ideal.ofList_cons]) ≪≫ₗ
    Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter M r rs

private lemma isSMulRegular_of_not_mem_associatedPrimes {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] {r : R} (hr : ∀ P ∈ associatedPrimes R M, r ∉ P) :
    IsSMulRegular M r := by
  by_contra hnot
  have hmem : r ∈ ({ x : R | IsSMulRegular M x }ᶜ : Set R) := hnot
  rw [← biUnion_associatedPrimes_eq_compl_regular R M, Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨P, hP, hrP⟩
  exact hr P hP hrP

private lemma not_le_associatedPrime_of_isSMulRegular {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] {I : Ideal R} {r : R} (hrI : r ∈ I) (hr : IsSMulRegular M r)
    {P : Ideal R} (hP : P ∈ associatedPrimes R M) : ¬ I ≤ P := by
  intro hIP
  have hmem : r ∈ ⋃ Q ∈ associatedPrimes R M, (Q : Set R) := Set.mem_biUnion hP (hIP hrI)
  rw [biUnion_associatedPrimes_eq_compl_regular R M] at hmem
  exact hmem hr

-- 6. Elementary Rees step (NO Ext!) by induction on n
private lemma elementary_rees_step {R : Type} [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module R M] [IsNoetherian R M] (I : Ideal R)
      (xs : List R), xs.length = n + 1 → (∀ x ∈ xs, x ∈ I) → Sequence.IsWeaklyRegular M xs →
      ∀ y ∈ I, IsSMulRegular M y →
      ∃ zs : List R, zs.length = n ∧ (∀ z ∈ zs, z ∈ I) ∧ Sequence.IsWeaklyRegular (QuotSMulTop y M) zs := by
  induction n with
  | zero =>
    intro M _ _ _ I xs _ _ _ y _ _
    exact ⟨[], rfl, fun _ h => absurd h (List.not_mem_nil _), Sequence.IsWeaklyRegular.nil R _⟩
  | succ n ih =>
    classical
    intro M _ _ _ I xs hlen hxsI hxs_reg y hyI hy_reg
    rcases xs with _ | ⟨x₁, xs₁⟩
    · simp at hlen
    rcases xs₁ with _ | ⟨x₂, xs₂⟩
    · simp at hlen
    let xsFull := x₁ :: x₂ :: xs₂
    have hlenFull : xsFull.length = n + 2 := hlen
    have hxs_reg' : Sequence.IsWeaklyRegular M xsFull := hxs_reg
    have hx₁_reg : IsSMulRegular M x₁ := (Sequence.isWeaklyRegular_cons_iff M x₁ (x₂ :: xs₂)).mp hxs_reg' |>.1
    have hx₂_reg : IsSMulRegular (QuotSMulTop x₁ M) x₂ :=
      (Sequence.isWeaklyRegular_cons_iff (QuotSMulTop x₁ M) x₂ xs₂).mp
        ((Sequence.isWeaklyRegular_cons_iff M x₁ (x₂ :: xs₂)).mp hxs_reg').2 |>.1
    let S_y : Finset (Ideal R) := (associatedPrimes_finite (R := R) (M := QuotSMulTop y M)).toFinset
    let S_i : Fin (n + 2) → Finset (Ideal R) := fun i =>
      (associatedPrimes_finite (R := R) (M := M ⧸ (Ideal.ofList (xsFull.take i) • ⊤ : Submodule R M))).toFinset
    let S : Finset (Ideal R) := S_y ∪ Finset.univ.biUnion S_i
    have hS_prime : ∀ P ∈ S, P.IsPrime := by
      intro P hP
      rcases Finset.mem_union.mp hP with h1 | h2
      · exact ((Set.Finite.mem_toFinset _).mp h1).1
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩
        exact ((Set.Finite.mem_toFinset _).mp hi).1
    have hS_not_le : ∀ P ∈ S, ¬ I ≤ P := by
      intro P hP
      rcases Finset.mem_union.mp hP with h1 | h2
      · exact not_le_associatedPrime_of_regular_two
          (hxsI x₁ (by simp)) (hxsI x₂ (by simp)) hx₁_reg hx₂_reg hy_reg
          ((Set.Finite.mem_toFinset _).mp h1)
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩
        have hi_lt : i.1 < xsFull.length := by have := i.2; omega
        have hreg_i : IsSMulRegular (M ⧸ (Ideal.ofList (xsFull.take i.1) • ⊤ : Submodule R M)) xsFull[i.1] :=
          hxs_reg'.regular_mod_prev i.1 hi_lt
        have hmem_I : xsFull[i.1] ∈ I := hxsI _ (List.getElem_mem hi_lt)
        exact not_le_associatedPrime_of_isSMulRegular hmem_I hreg_i
          ((Set.Finite.mem_toFinset _).mp hi)
    obtain ⟨w, hwI, hw_avoid⟩ := prime_avoidance_ideal S hS_prime I hS_not_le
    have hw_y : IsSMulRegular (QuotSMulTop y M) w := by
      apply isSMulRegular_of_not_mem_associatedPrimes
      intro P hP
      exact hw_avoid P (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hP))
    have hw_i : ∀ i : Fin (n + 2),
        IsSMulRegular (M ⧸ (Ideal.ofList (xsFull.take i.1) • ⊤ : Submodule R M)) w := by
      intro i
      apply isSMulRegular_of_not_mem_associatedPrimes
      intro P hP
      exact hw_avoid P (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        (Set.Finite.mem_toFinset _).mpr hP⟩))
    have hy_w : IsSMulRegular (QuotSMulTop w M) y := isSMulRegular_swap hy_reg hw_y
    let xs' : List R := xsFull.take (n + 1)
    have hxs'_len : xs'.length = n + 1 := by simp [xs', hlenFull]
    have hxs'_I : ∀ x ∈ xs', x ∈ I := fun x hx => hxsI x (List.mem_of_mem_take hx)
    have hxs'_reg : Sequence.IsWeaklyRegular (QuotSMulTop w M) xs' := by
      rw [Sequence.isWeaklyRegular_iff]
      intro i hi
      have hi' : i < n + 1 := by omega
      have htake_eq : xs'.take i = xsFull.take i := by
        simp [xs', List.take_take, Nat.min_eq_left (le_of_lt hi')]
      have hget_eq : xs'[i] = xsFull[i]'(by omega) := by
        simp [xs']
      rw [htake_eq, hget_eq]
      let N_i := M ⧸ (Ideal.ofList (xsFull.take i) • ⊤ : Submodule R M)
      have hreg_a : IsSMulRegular N_i (xsFull[i]'(by omega)) :=
        hxs_reg'.regular_mod_prev i (by omega)
      have htake_succ : xsFull.take (i + 1) = xsFull.take i ++ [xsFull[i]'(by omega)] :=
        list_take_succ_eq xsFull i (by omega)
      have hreg_b : IsSMulRegular (QuotSMulTop (xsFull[i]'(by omega)) N_i) w := by
        have hw_next := hw_i ⟨i + 1, by omega⟩
        let e1 : (M ⧸ (Ideal.ofList (xsFull.take (i + 1)) • ⊤ : Submodule R M)) ≃ₗ[R]
            QuotSMulTop (xsFull[i]'(by omega)) N_i :=
          Submodule.quotEquivOfEq _ _ (by rw [htake_succ]) ≪≫ₗ
            quotOfListAppendSingletonEquiv (xsFull.take i) (xsFull[i]'(by omega))
        exact (e1.isSMulRegular_congr w).mp hw_next
      have hswap : IsSMulRegular (QuotSMulTop w N_i) (xsFull[i]'(by omega)) :=
        isSMulRegular_swap hreg_a hreg_b
      let e2 : QuotSMulTop w N_i ≃ₗ[R]
          (QuotSMulTop w M ⧸ (Ideal.ofList (xsFull.take i) • ⊤ : Submodule R (QuotSMulTop w M))) :=
        (Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter M w (xsFull.take i)).symm ≪≫ₗ
          Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M w (xsFull.take i)
      exact (e2.isSMulRegular_congr _).mp hswap
    obtain ⟨zs, hzs_len, hzsI, hzs_reg⟩ := ih (QuotSMulTop w M) I xs' hxs'_len hxs'_I hxs'_reg y hyI hy_w
    have hzs_reg' : Sequence.IsWeaklyRegular (QuotSMulTop w (QuotSMulTop y M)) zs :=
      ((quotSMulTop_comm y w).isWeaklyRegular_congr zs).mp hzs_reg
    refine ⟨w :: zs, by simp [hzs_len], ?_, Sequence.IsWeaklyRegular.cons hw_y hzs_reg'⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hwI
    · exact hzsI z hz'

-- 7. Corollary: for any weakly regular sequence ys in I with ys.length < xs.length, I ⊈ any P ∈ Ass(M / ysM)
private lemma not_le_associatedPrime_after_weaklyRegular {R : Type} [CommRing R] [IsNoetherianRing R]
    (ys : List R) :
    ∀ (M : Type) [AddCommGroup M] [Module R M] [IsNoetherian R M] (I : Ideal R)
      (xs : List R), ys.length < xs.length → (∀ x ∈ xs, x ∈ I) → Sequence.IsWeaklyRegular M xs →
      (∀ y ∈ ys, y ∈ I) → Sequence.IsWeaklyRegular M ys →
      ∀ P ∈ associatedPrimes R (M ⧸ (Ideal.ofList ys • ⊤ : Submodule R M)), ¬ I ≤ P := by
  induction ys with
  | nil =>
    intro M _ _ _ I xs hlt hxsI hxs_reg _ _ P hP
    rcases xs with _ | ⟨x, xs'⟩
    · simp at hlt
    have hx_reg : IsSMulRegular M x := (Sequence.isWeaklyRegular_cons_iff M x xs').mp hxs_reg |>.1
    let e : (M ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R M)) ≃ₗ[R] M :=
      Submodule.quotEquivOfEqBot _ (by simp)
    have hP' : P ∈ associatedPrimes R M := by
      rwa [← LinearEquiv.AssociatedPrimes.eq e]
    exact not_le_associatedPrime_of_isSMulRegular (hxsI x (by simp)) hx_reg hP'
  | cons y ys ih =>
    intro M _ _ _ I xs hlt hxsI hxs_reg hysI hys_reg P hP
    have hxs_len : xs.length = (xs.length - 1) + 1 := by simp at hlt; omega
    have hy_reg : IsSMulRegular M y := (Sequence.isWeaklyRegular_cons_iff M y ys).mp hys_reg |>.1
    have hys'_reg : Sequence.IsWeaklyRegular (QuotSMulTop y M) ys :=
      (Sequence.isWeaklyRegular_cons_iff M y ys).mp hys_reg |>.2
    obtain ⟨zs, hzs_len, hzsI, hzs_reg⟩ :=
      elementary_rees_step (xs.length - 1) M I xs hxs_len hxsI hxs_reg y (hysI y (by simp)) hy_reg
    let e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M y ys
    have hP' : P ∈ associatedPrimes R (QuotSMulTop y M ⧸ (Ideal.ofList ys • ⊤ : Submodule R (QuotSMulTop y M))) := by
      rwa [← LinearEquiv.AssociatedPrimes.eq e]
    exact ih (QuotSMulTop y M) I zs (by simp at hlt; omega) hzsI hzs_reg
      (fun z hz => hysI z (List.mem_cons_of_mem y hz)) hys'_reg P hP'

-- 8. Permuting a list whose every sublist is weakly regular preserves the property
private lemma isWeaklyRegular_sublist_of_perm {R : Type} [CommRing R]
    {l₁ l₂ : List R} (hperm : l₁.Perm l₂) :
    ∀ (M : Type) [AddCommGroup M] [Module R M],
      (∀ sub, sub.Sublist l₁ → Sequence.IsWeaklyRegular M sub) →
      ∀ sub, sub.Sublist l₂ → Sequence.IsWeaklyRegular M sub := by
  induction hperm with
  | nil => intro M _ _ h sub hsub; exact h sub hsub
  | @cons x l₁ l₂ hperm ih =>
    intro M _ _ h sub hsub
    cases hsub with
    | cons _ hsub' =>
      exact ih M (fun s hs => h s (List.Sublist.cons x hs)) sub hsub'
    | cons₂ _ hsub' =>
      have hx_reg : IsSMulRegular M x := by
        have h1 := h [x] (List.Sublist.cons₂ x (List.nil_sublist l₁))
        exact (Sequence.isWeaklyRegular_singleton_iff M x).mp h1
      have hquot : ∀ s, s.Sublist l₁ → Sequence.IsWeaklyRegular (QuotSMulTop x M) s := by
        intro s hs
        exact ((Sequence.isWeaklyRegular_cons_iff M x s).mp (h (x :: s) (List.Sublist.cons₂ x hs))).2
      exact Sequence.IsWeaklyRegular.cons hx_reg (ih (QuotSMulTop x M) hquot _ hsub')
  | @swap x y l =>
    intro M _ _ h sub hsub
    cases hsub with
    | cons _ hsub1 =>
      cases hsub1 with
      | cons _ hsub2 =>
        exact h _ (List.Sublist.cons y (List.Sublist.cons x hsub2))
      | cons₂ _ hsub2 =>
        exact h _ (List.Sublist.cons₂ y (List.Sublist.cons x hsub2))
    | cons₂ _ hsub1 =>
      cases hsub1 with
      | cons _ hsub2 =>
        exact h _ (List.Sublist.cons y (List.Sublist.cons₂ x hsub2))
      | @cons₂ s _ _ hsub2 =>
        have hx_reg : IsSMulRegular M x :=
          (Sequence.isWeaklyRegular_singleton_iff M x).mp
            (h [x] (List.Sublist.cons y (List.Sublist.cons₂ x (List.nil_sublist l))))
        have hyx_reg : Sequence.IsWeaklyRegular M [y, x] :=
          h [y, x] (List.Sublist.cons₂ y (List.Sublist.cons₂ x (List.nil_sublist l)))
        have hy_reg : IsSMulRegular M y :=
          (Sequence.isWeaklyRegular_cons_iff M y [x]).mp hyx_reg |>.1
        have hx_mod_y : IsSMulRegular (QuotSMulTop y M) x :=
          (Sequence.isWeaklyRegular_singleton_iff (QuotSMulTop y M) x).mp
            ((Sequence.isWeaklyRegular_cons_iff M y [x]).mp hyx_reg).2
        have hy_mod_x : IsSMulRegular (QuotSMulTop x M) y :=
          isSMulRegular_swap hy_reg hx_mod_y
        have hyxs_reg : Sequence.IsWeaklyRegular M (y :: x :: s) :=
          h (y :: x :: s) (List.Sublist.cons₂ y (List.Sublist.cons₂ x hsub2))
        have hs_reg_xy : Sequence.IsWeaklyRegular (QuotSMulTop x (QuotSMulTop y M)) s :=
          ((Sequence.isWeaklyRegular_cons_iff (QuotSMulTop y M) x s).mp
            ((Sequence.isWeaklyRegular_cons_iff M y (x :: s)).mp hyxs_reg).2).2
        have hs_reg_yx : Sequence.IsWeaklyRegular (QuotSMulTop y (QuotSMulTop x M)) s :=
          ((quotSMulTop_comm x y).isWeaklyRegular_congr s).mp hs_reg_xy
        exact Sequence.IsWeaklyRegular.cons hx_reg (Sequence.IsWeaklyRegular.cons hy_mod_x hs_reg_yx)
  | trans _ _ ih₁ ih₂ =>
    intro M _ _ h sub hsub
    exact ih₂ M (ih₁ M h) sub hsub

private lemma main_proof {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (rs : List R)
    (gen : I = Ideal.ofList rs) (h₂ : Sequence.IsRegular R rs) : ∃ rs' : List R,
    I = Ideal.ofList rs' ∧ (∀ l : List R, (l.Perm rs') → Sequence.IsRegular R l) := by
  classical
  have hrsI : ∀ x ∈ rs, x ∈ I := fun x hx => gen ▸ Ideal.subset_span hx
  have hbuild : ∀ k ≤ rs.length, ∃ ys : List R, ys.length = k ∧
      Ideal.ofList (ys ++ rs.drop k) = I ∧
      (∀ sub, sub.Sublist ys → Sequence.IsWeaklyRegular R sub) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], rfl, by simpa using gen.symm, fun sub hsub => ?_⟩
      cases hsub
      exact Sequence.IsWeaklyRegular.nil R R
    | succ k ih =>
      intro hk
      obtain ⟨ys, hys_len, hys_gen, hys_sub⟩ := ih (Nat.le_of_succ_le hk)
      have hdrop : rs.drop k = rs[k]'(by omega) :: rs.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      let x := rs[k]'(by omega)
      let J : Ideal R := Ideal.ofList (ys ++ rs.drop (k + 1))
      have hIJ : Ideal.span {x} ⊔ J = I := by
        rw [← hys_gen, hdrop]
        simp only [J, Ideal.ofList_append, Ideal.ofList_cons]
        ac_rfl
      have hysI : ∀ y ∈ ys, y ∈ I := by
        intro y hy
        rw [← hys_gen]
        exact Ideal.subset_span (List.mem_append_left _ hy)
      let subFin : Finset (List R) := ys.sublists.toFinset
      let S_sub : List R → Finset (Ideal R) := fun sub =>
        (associatedPrimes_finite (R := R) (M := R ⧸ (Ideal.ofList sub • ⊤ : Submodule R R))).toFinset
      let S : Finset (Ideal R) := subFin.biUnion S_sub
      have hS_prime : ∀ P ∈ S, P.IsPrime := by
        intro P hP
        rcases Finset.mem_biUnion.mp hP with ⟨sub, _, hPsub⟩
        exact ((Set.Finite.mem_toFinset _).mp hPsub).1
      have hS_not_le : ∀ P ∈ S, ¬ (Ideal.span {x} ⊔ J ≤ P) := by
        intro P hP
        rw [hIJ]
        rcases Finset.mem_biUnion.mp hP with ⟨sub, hsub_mem, hPsub⟩
        have hsub_lt : sub.Sublist ys := List.mem_sublists.mp (List.mem_toFinset.mp hsub_mem)
        have hsub_len : sub.length < rs.length := lt_of_le_of_lt hsub_lt.length_le (by omega)
        have hsubI : ∀ y ∈ sub, y ∈ I := fun y hy => hysI y (hsub_lt.subset hy)
        exact not_le_associatedPrime_after_weaklyRegular sub R I rs hsub_len hrsI
          h₂.toIsWeaklyRegular hsubI (hys_sub sub hsub_lt) P ((Set.Finite.mem_toFinset _).mp hPsub)
      obtain ⟨a, haJ, ha_avoid⟩ := davis_prime_avoidance S hS_prime x J hS_not_le
      let y_new := x + a
      refine ⟨ys ++ [y_new], by simp [hys_len], ?_, ?_⟩
      · have hgen' : Ideal.ofList ((ys ++ [y_new]) ++ rs.drop (k + 1)) = Ideal.span {y_new} ⊔ J := by
          simp only [J, List.append_assoc, Ideal.ofList_append, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          ac_rfl
        rw [hgen', ← hIJ]
        apply le_antisymm
        · refine sup_le ?_ le_sup_right
          rw [Ideal.span_singleton_le_iff_mem]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton x))) (Submodule.mem_sup_right haJ)
        · refine sup_le ?_ le_sup_right
          rw [Ideal.span_singleton_le_iff_mem]
          have hx_eq : x = y_new - a := by simp [y_new]
          rw [hx_eq]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton y_new))) (Submodule.mem_sup_right haJ)
      · intro sub' hsub'
        have hcases : sub'.Sublist ys ∨ ∃ sub, sub.Sublist ys ∧ sub' = sub ++ [y_new] := by
          rcases List.sublist_append_iff.mp hsub' with ⟨s₁, s₂, rfl, hs₁, hs₂⟩
          cases hs₂ with
          | cons _ hnil =>
            cases hnil
            left; simpa using hs₁
          | cons₂ _ hnil =>
            cases hnil
            right; exact ⟨s₁, hs₁, rfl⟩
        rcases hcases with h1 | ⟨sub, hsub, rfl⟩
        · exact hys_sub sub' h1
        · rw [Sequence.isWeaklyRegular_append_iff, Sequence.isWeaklyRegular_singleton_iff]
          refine ⟨hys_sub sub hsub, ?_⟩
          apply isSMulRegular_of_not_mem_associatedPrimes
          intro P hP
          have hP_in_S : P ∈ S := Finset.mem_biUnion.mpr
            ⟨sub, List.mem_toFinset.mpr (List.mem_sublists.mpr hsub), (Set.Finite.mem_toFinset _).mpr hP⟩
          exact ha_avoid P hP_in_S
  obtain ⟨rs', _, hrs'_gen, hrs'_sub⟩ := hbuild rs.length le_rfl
  rw [List.drop_length, List.append_nil] at hrs'_gen
  refine ⟨rs', hrs'_gen.symm, fun l hl => ?_⟩
  have hofList_eq : Ideal.ofList l = Ideal.ofList rs := by
    have h1 : Ideal.ofList l = Ideal.ofList rs' := by
      simp only [Ideal.ofList]
      congr 1
      ext r
      exact hl.mem_iff
    rw [h1, hrs'_gen, gen]
  refine ⟨?_, ?_⟩
  · exact isWeaklyRegular_sublist_of_perm hl.symm R hrs'_sub l (List.Sublist.refl l)
  · rw [hofList_eq]
    exact h₂.top_ne_smul

end FateX66

/-- Show that if an ideal $I$ in a Noetherian ring $R$ can be generated by a regular sequence,
then it can be generated by a set of elements that is a regular sequence in any order. -/
theorem exists_eq_ofList_and_isRegular_of_perm {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (rs : List R)
    (gen : I = Ideal.ofList rs) (h₂ : Sequence.IsRegular R rs) : ∃ rs' : List R,
    I = Ideal.ofList rs' ∧ (∀ l : List R, (l.Perm rs') → Sequence.IsRegular R l) :=
  FateX66.main_proof I rs gen h₂
