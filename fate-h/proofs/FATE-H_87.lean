import Mathlib

/-- If $R$ is a valuation ring of Krull dimension 1 and $K$ its field of fractions, then there do
not exist any rings intermediate between $R$ and $K$. -/
theorem eq_bot_or_eq_top_of_ringKrullDim_eq_one {R K : Type} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [ValuationRing R] (hD : ringKrullDim R = 1)
    (S : Subalgebra R K) : S = ⊥ ∨ S = ⊤ := by
  classical
  have hprime_eq : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → P = IsLocalRing.maximalIdeal R := by
    intro P hP hPne
    have hle1 : Order.krullDim (PrimeSpectrum R) ≤ 1 := by
      simpa [ringKrullDim] using hD.le
    have hmin_or_max := Order.krullDim_le_one_iff.mp hle1 ⟨P, hP⟩
    have hnot_min : ¬ IsMin (⟨P, hP⟩ : PrimeSpectrum R) := by
      intro hmin
      have hbot_le : (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum R) ≤ ⟨P, hP⟩ := bot_le
      have hle_bot : (⟨P, hP⟩ : PrimeSpectrum R) ≤ ⟨⊥, Ideal.bot_prime⟩ := hmin hbot_le
      exact hPne (le_antisymm hle_bot bot_le)
    have hmax : IsMax (⟨P, hP⟩ : PrimeSpectrum R) := hmin_or_max.resolve_left hnot_min
    let m : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
    have hPm : (⟨P, hP⟩ : PrimeSpectrum R) ≤ m := IsLocalRing.le_maximalIdeal hP.ne_top
    have hmP : m ≤ ⟨P, hP⟩ := hmax hPm
    exact le_antisymm hPm hmP
  by_cases hSbot : S = ⊥
  · exact Or.inl hSbot
  · right
    have hex : ∃ x ∈ S, x ∉ (⊥ : Subalgebra R K) := by
      by_contra h
      push_neg at h
      apply hSbot
      exact le_antisymm (fun x hx => h x hx) bot_le
    rcases hex with ⟨x, hxS, hxbot⟩
    rcases IsFractionRing.div_surjective (A := R) x with ⟨b, c, hc_mem, rfl⟩
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
    have hcb : ¬ (c ∣ b) := by
      rintro ⟨r, rfl⟩
      apply hxbot
      have hc0' : algebraMap R K c ≠ 0 := by
        intro h0
        exact hc0 (IsFractionRing.injective R K (by simpa using h0))
      rw [Algebra.mem_bot]
      refine ⟨r, ?_⟩
      rw [map_mul, mul_div_cancel_left₀ _ hc0']
    have hbc : b ∣ c := (ValuationRing.dvd_total c b).resolve_left hcb
    rcases hbc with ⟨a, hac⟩
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, zero_mul] at hac
      exact hc0 hac
    have ha0 : a ≠ 0 := by
      intro ha
      rw [ha, mul_zero] at hac
      exact hc0 hac
    have hb0' : algebraMap R K b ≠ 0 := by
      intro h0
      exact hb0 (IsFractionRing.injective R K (by simpa using h0))
    have hc0' : algebraMap R K c ≠ 0 := by
      intro h0
      exact hc0 (IsFractionRing.injective R K (by simpa using h0))
    have hinv : (algebraMap R K b / algebraMap R K c)⁻¹ = algebraMap R K a := by
      rw [inv_div, hac, map_mul, mul_div_cancel_left₀ _ hb0']
    have ha_nu : ¬ IsUnit a := by
      rintro ⟨u, rfl⟩
      apply hxbot
      rw [Algebra.mem_bot]
      refine ⟨(u⁻¹ : Rˣ), ?_⟩
      rw [hac, map_mul, eq_div_iff (by rw [← map_mul, ← hac]; exact hc0')]
      have hu : algebraMap R K (u⁻¹ : Rˣ) * algebraMap R K (u : Rˣ) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      calc
        algebraMap R K (u⁻¹ : Rˣ) * (algebraMap R K b * algebraMap R K (u : Rˣ))
            = (algebraMap R K (u⁻¹ : Rˣ) * algebraMap R K (u : Rˣ)) * algebraMap R K b := by ring
        _ = algebraMap R K b := by rw [hu, one_mul]
    have ha_mem : a ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr ha_nu
    rw [eq_top_iff]
    intro y _
    rcases IsFractionRing.div_surjective (A := R) y with ⟨p, q, hq_mem, rfl⟩
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq_mem
    rw [div_eq_mul_inv]
    refine S.mul_mem (S.algebraMap_mem p) ?_
    by_cases hqu : IsUnit q
    · rcases hqu with ⟨u, rfl⟩
      have hqinv : (algebraMap R K (u : Rˣ))⁻¹ = algebraMap R K (u⁻¹ : Rˣ) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hqinv]
      exact S.algebraMap_mem _
    · have ha_rad : a ∈ Ideal.radical (Ideal.span {q}) := by
        rw [Ideal.radical_eq_sInf]
        refine Ideal.mem_sInf.mpr ?_
        rintro P ⟨hqP, hPprime⟩
        have hPne : P ≠ ⊥ := by
          intro hPbot
          have hqmem : q ∈ P := hqP (Ideal.subset_span (Set.mem_singleton q))
          rw [hPbot, Ideal.mem_bot] at hqmem
          exact hq0 hqmem
        rw [hprime_eq P hPprime hPne]
        exact ha_mem
      rcases ha_rad with ⟨n, hn⟩
      rw [Ideal.mem_span_singleton] at hn
      rcases hn with ⟨r, hr⟩
      have hq0' : algebraMap R K q ≠ 0 := by
        intro h0
        exact hq0 (IsFractionRing.injective R K (by simpa using h0))
      have hx0 : algebraMap R K b / algebraMap R K c ≠ 0 := div_ne_zero hb0' hc0'
      have hqinv : (algebraMap R K q)⁻¹ =
          algebraMap R K r * (algebraMap R K b / algebraMap R K c) ^ n := by
        have hpow : algebraMap R K q * algebraMap R K r =
            ((algebraMap R K b / algebraMap R K c)⁻¹) ^ n := by
          rw [← map_mul, ← hr, map_pow, hinv]
        apply inv_eq_of_mul_eq_one_right
        calc
          algebraMap R K q * (algebraMap R K r * (algebraMap R K b / algebraMap R K c) ^ n)
              = (algebraMap R K q * algebraMap R K r) * (algebraMap R K b / algebraMap R K c) ^ n := by ring
          _ = ((algebraMap R K b / algebraMap R K c)⁻¹) ^ n * (algebraMap R K b / algebraMap R K c) ^ n := by
              rw [hpow]
          _ = ((algebraMap R K b / algebraMap R K c)⁻¹ * (algebraMap R K b / algebraMap R K c)) ^ n := by
              rw [← mul_pow]
          _ = 1 := by rw [inv_mul_cancel₀ hx0, one_pow]
      rw [hqinv]
      exact S.mul_mem (S.algebraMap_mem r) (S.pow_mem hxS n)
