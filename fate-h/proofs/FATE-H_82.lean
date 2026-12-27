import Mathlib

/--
Let \( D \) be a unique factorization domain.
Prove that if every nonzero prime ideal of \( D \) is maximal, then \( D \) is a principal ideal domain.
-/
theorem isPrincipalIdealRing_of_isPrime_ne_bot_isMaximal {D : Type} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] (h : ∀ P : Ideal D, [P.IsPrime] → P ≠ ⊥ → P.IsMaximal) : IsPrincipalIdealRing D := by
  classical
  letI : GCDMonoid D := UniqueFactorizationMonoid.toGCDMonoid D
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · refine ⟨0, ?_⟩
    ext x
    simp [hI, Ideal.mem_span_singleton]
  · have hex : ∃ n : ℕ, ∃ a ∈ I, a ≠ 0 ∧ (UniqueFactorizationMonoid.factors a).card = n := by
      obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
      exact ⟨_, x, hxI, hx0, rfl⟩
    obtain ⟨a, haI, ha0, hcard⟩ := Nat.find_spec hex
    refine ⟨a, ?_⟩
    apply le_antisymm
    · intro b hbI
      rw [Submodule.mem_span_singleton]
      by_contra hab
      have hndvd : ¬ a ∣ b := by
        intro hdvd
        rcases hdvd with ⟨c, rfl⟩
        exact hab ⟨c, mul_comm c a⟩
      let d := gcd a b
      obtain ⟨a', ha'⟩ : d ∣ a := gcd_dvd_left a b
      obtain ⟨b', hb'⟩ : d ∣ b := gcd_dvd_right a b
      have hd0 : d ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at ha'
        exact ha0 ha'
      have ha'0 : a' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at ha'
        exact ha0 ha'
      have ha'_not_unit : ¬ IsUnit a' := by
        rintro ⟨u, rfl⟩
        apply hndvd
        refine ⟨(u⁻¹ : Dˣ) * b', ?_⟩
        rw [ha', hb']
        calc
          d * b' = d * ((u : D) * (u⁻¹ : Dˣ) * b') := by simp
          _ = d * (u : D) * ((u⁻¹ : Dˣ) * b') := by ring
      have hspan : Ideal.span ({a', b'} : Set D) = ⊤ := by
        by_contra hnt
        obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal _ hnt
        have hM_prime : M.IsPrime := hM_max.isPrime
        have ha'M : a' ∈ M := hle (Ideal.subset_span (by simp))
        have hb'M : b' ∈ M := hle (Ideal.subset_span (by simp))
        let fs := UniqueFactorizationMonoid.factors a'
        have hassoc : Associated fs.prod a' := UniqueFactorizationMonoid.factors_prod ha'0
        obtain ⟨u, hu⟩ := hassoc
        have hprodM : fs.prod ∈ M := by
          have hEq : fs.prod = a' * (u⁻¹ : Dˣ) := by
            rw [← hu]
            simp
          rw [hEq]
          exact M.mul_mem_right _ ha'M
        obtain ⟨p, hp_mem, hpM⟩ := (hM_prime.multiset_prod_mem_iff_exists_mem fs).mp hprodM
        have hp_irr : Irreducible p :=
          UniqueFactorizationMonoid.irreducible_of_factor p hp_mem
        have hp_dvd_a' : p ∣ a' :=
          dvd_trans (Multiset.dvd_prod hp_mem) ⟨(u : D), hu.symm⟩
        have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
        let P : Ideal D := Ideal.span {p}
        haveI hP_prime : P.IsPrime :=
          (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
        have hP_ne_bot : P ≠ ⊥ := by
          intro hbot
          have hp_bot : p ∈ (⊥ : Ideal D) := hbot ▸ Ideal.subset_span (Set.mem_singleton p)
          exact hp_prime.ne_zero (Ideal.mem_bot.mp hp_bot)
        have hP_max : P.IsMaximal := h P hP_ne_bot
        have hPM : P ≤ M := (Ideal.span_singleton_le_iff_mem M).mpr hpM
        have hPM_eq : P = M := hP_max.eq_of_le hM_max.ne_top hPM
        have hb'P : b' ∈ P := hPM_eq ▸ hb'M
        have hp_dvd_b' : p ∣ b' := Ideal.mem_span_singleton.mp hb'P
        have hdp_dvd_a : d * p ∣ a := by
          rw [ha']
          exact mul_dvd_mul_left d hp_dvd_a'
        have hdp_dvd_b : d * p ∣ b := by
          rw [hb']
          exact mul_dvd_mul_left d hp_dvd_b'
        have hdp_dvd_d : d * p ∣ d := dvd_gcd hdp_dvd_a hdp_dvd_b
        have hp_dvd_one : p ∣ 1 := by
          rcases hdp_dvd_d with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          apply mul_left_cancel₀ hd0
          calc
            d * 1 = d := mul_one d
            _ = d * p * c := hc
            _ = d * (p * c) := mul_assoc d p c
        exact hp_irr.not_unit (isUnit_of_dvd_one hp_dvd_one)
      have h1_mem : (1 : D) ∈ Ideal.span ({a', b'} : Set D) := by
        rw [hspan]
        trivial
      obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp h1_mem
      have hdI : d ∈ I := by
        have hd_eq : d = r * a + s * b := by
          rw [ha', hb']
          calc
            d = d * 1 := (mul_one d).symm
            _ = d * (r * a' + s * b') := by rw [hrs]
            _ = r * (d * a') + s * (d * b') := by ring
        rw [hd_eq]
        exact I.add_mem (I.mul_mem_left r haI) (I.mul_mem_left s hbI)
      have hlt : (UniqueFactorizationMonoid.factors d).card < Nat.find hex := by
        rw [← hcard, ha']
        have hrel := UniqueFactorizationMonoid.factors_mul hd0 ha'0
        have hcard_rel : ∀ {s t : Multiset D}, Multiset.Rel Associated s t → s.card = t.card := by
          intro s t hr
          induction hr with
          | zero => rfl
          | cons _ _ ih => simp [ih]
        have hcard_mul :
            (UniqueFactorizationMonoid.factors (d * a')).card =
            (UniqueFactorizationMonoid.factors d).card + (UniqueFactorizationMonoid.factors a').card := by
          simpa [Multiset.card_add] using hcard_rel hrel
        rw [hcard_mul]
        have hpos : 0 < (UniqueFactorizationMonoid.factors a').card := by
          rw [Multiset.card_pos]
          intro hzero
          have hassoc1 : Associated (1 : D) a' := by
            have := UniqueFactorizationMonoid.factors_prod ha'0
            rw [hzero, Multiset.prod_zero] at this
            exact this
          exact ha'_not_unit (associated_one_iff_isUnit.mp hassoc1.symm)
        omega
      exact Nat.find_min hex hlt ⟨d, hdI, hd0, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact haI
