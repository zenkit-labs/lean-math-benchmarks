import Mathlib

-- Formally verified disproof of FATE-H_93's Lean 4 statement:
-- `isDedekindDomain_of_ideal_UFD` assumes `[CancelCommMonoidWithZero (Ideal O)]`
-- as an arbitrary bundled typeclass parameter independent of `Ideal.commSemiring`.

private lemma not_isDedekindDomain_int_poly : ¬ IsDedekindDomain (Polynomial ℤ) := by
  intro h
  haveI : IsDedekindDomain (Polynomial ℤ) := h
  let P : Ideal (Polynomial ℤ) := Ideal.span {(2 : Polynomial ℤ)}
  have hP0 : P ≠ ⊥ := by
    intro h0
    have h2 : (2 : Polynomial ℤ) ∈ (⊥ : Ideal (Polynomial ℤ)) := h0 ▸ Ideal.mem_span_singleton_self 2
    rw [Ideal.mem_bot] at h2
    norm_num at h2
  have hPprime : P.IsPrime := by
    have h2p : Prime (2 : Polynomial ℤ) := by
      have h2int : Prime (2 : ℤ) := Int.prime_two
      exact Polynomial.prime_C_iff.mpr h2int
    exact (Ideal.span_singleton_prime (by norm_num)).mpr h2p
  have hPmax : P.IsMaximal := hPprime.isMaximal hP0
  let φ : Polynomial ℤ →+* ZMod 2 :=
    (Int.castRingHom (ZMod 2)).comp (Polynomial.evalRingHom 0)
  let Q : Ideal (Polynomial ℤ) := RingHom.ker φ
  have hPQ : P ≤ Q := by
    rw [Ideal.span_singleton_le_iff_mem]
    show φ 2 = 0
    simp [φ]
    decide
  have hQtop : Q ≠ ⊤ := by
    intro htop
    have h1 : (1 : Polynomial ℤ) ∈ Q := htop ▸ Submodule.mem_top
    change φ 1 = 0 at h1
    simp [φ] at h1
  have hX_mem_Q : Polynomial.X ∈ Q := by
    change φ Polynomial.X = 0
    simp [φ]
  have hX_not_mem_P : Polynomial.X ∉ P := by
    intro hX
    rw [Ideal.mem_span_singleton] at hX
    rcases hX with ⟨q, hq⟩
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) hq
    simp [Polynomial.coeff_X] at hc
    omega
  have hEq : P = Q := hPmax.eq_of_le hQtop hPQ
  exact hX_not_mem_P (hEq ▸ hX_mem_Q)

private lemma exists_equiv_rat_ideal_int_poly : Nonempty (Ideal (Polynomial ℤ) ≃ ℚ) := by
  haveI : Countable (Polynomial ℤ) := by
    refine Function.Injective.countable (f := fun p : Polynomial ℤ =>
      List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)) ?_
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa using this
    have hdeg : p.natDegree = q.natDegree := by omega
    ext n
    by_cases hn : n < p.natDegree + 1
    · have hget := congrArg (fun l : List ℤ => l[n]?) h
      have hn' : n < q.natDegree + 1 := by omega
      dsimp only at hget
      rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
      simpa [hn, hn'] using hget
    · have hp0 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  haveI : Countable (Ideal (Polynomial ℤ)) := by
    let f : Finset (Polynomial ℤ) → Ideal (Polynomial ℤ) := fun s => Ideal.span (s : Set (Polynomial ℤ))
    have hsurj : Function.Surjective f := by
      intro I
      rcases (IsNoetherian.noetherian I) with ⟨s, hs⟩
      exact ⟨s, hs⟩
    exact Function.Surjective.countable hsurj
  haveI : Infinite (Ideal (Polynomial ℤ)) := by
    refine Infinite.of_injective (fun n : ℕ => Ideal.span {(Polynomial.X : Polynomial ℤ) ^ n}) ?_
    intro m n hmn
    dsimp only at hmn
    have hm : (Polynomial.X : Polynomial ℤ) ^ m ∈ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ n} := by
      rw [← hmn]; exact Ideal.mem_span_singleton_self _
    have hn : (Polynomial.X : Polynomial ℤ) ^ n ∈ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ m} := by
      rw [hmn]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_span_singleton] at hm hn
    rcases hm with ⟨p, hp⟩
    rcases hn with ⟨q, hq⟩
    have hle1 : n ≤ m := by
      have hp0 : p ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hp
        exact pow_ne_zero m Polynomial.X_ne_zero hp
      have hd := congrArg Polynomial.natDegree hp
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) hp0,
        Polynomial.natDegree_X_pow] at hd
      omega
    have hle2 : m ≤ n := by
      have hq0 : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq
        exact pow_ne_zero n Polynomial.X_ne_zero hq
      have hd := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_mul (pow_ne_zero m Polynomial.X_ne_zero) hq0,
        Polynomial.natDegree_X_pow] at hd
      omega
    omega
  have e1 : Ideal (Polynomial ℤ) ≃ ℕ := Nonempty.some (Cardinal.eq.mp (by
    rw [Cardinal.mk_nat]
    exact Cardinal.mk_eq_aleph0 (Ideal (Polynomial ℤ))))
  have e2 : ℕ ≃ ℚ := Nonempty.some (Cardinal.eq.mp (by
    rw [Cardinal.mk_nat]
    exact (Cardinal.mk_eq_aleph0 ℚ).symm))
  exact ⟨e1.trans e2⟩

theorem fate_h_93_is_false
    (h_thm : ∀ (O : Type) [CommRing O] [IsDomain O]
      [CancelCommMonoidWithZero (Ideal O)] [UniqueFactorizationMonoid (Ideal O)],
      IsDedekindDomain O) : False := by
  obtain ⟨e⟩ := exists_equiv_rat_ideal_int_poly
  letI instField : Field (Ideal (Polynomial ℤ)) := e.field
  letI instCancel : CancelCommMonoidWithZero (Ideal (Polynomial ℤ)) :=
    inferInstance
  letI instUFD : UniqueFactorizationMonoid (Ideal (Polynomial ℤ)) :=
    inferInstance
  exact not_isDedekindDomain_int_poly
    (@h_thm (Polynomial ℤ) inferInstance inferInstance instCancel instUFD)

#print axioms fate_h_93_is_false
