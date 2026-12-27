import Mathlib

open PowerSeries

private lemma valuationRing_exists_infinitesimal_dvd (R : Type) [CommRing R]
    [IsDomain R] [ValuationRing R] (two_lt : 2 ≤ ringKrullDim R) :
    ∃ a b : R, a ≠ 0 ∧ ¬ IsUnit a ∧ b ≠ 0 ∧ ∀ n : ℕ, a ^ n ∣ b := by
  have h2 : ((2 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R) := by
    simpa [ringKrullDim] using two_lt
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp h2
  let i0 : Fin (l.length + 1) := ⟨0, by omega⟩
  let i1 : Fin (l.length + 1) := ⟨1, by omega⟩
  let i2 : Fin (l.length + 1) := ⟨2, by omega⟩
  have h01 : l i0 < l i1 := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : l i1 < l i2 := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h01' : (l i0).asIdeal < (l i1).asIdeal := h01
  have h12' : (l i1).asIdeal < (l i2).asIdeal := h12
  obtain ⟨b, hb1, hb0⟩ : ∃ b, b ∈ (l i1).asIdeal ∧ b ∉ (l i0).asIdeal :=
    SetLike.exists_of_lt h01'
  obtain ⟨a, ha2, ha1⟩ : ∃ a, a ∈ (l i2).asIdeal ∧ a ∉ (l i1).asIdeal :=
    SetLike.exists_of_lt h12'
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · intro ha0; rw [ha0] at ha1; exact ha1 (l i1).asIdeal.zero_mem
  · intro hua
    exact (l i2).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha2 hua)
  · intro hb_zero; rw [hb_zero] at hb0; exact hb0 (l i0).asIdeal.zero_mem
  · intro n
    rcases ValuationRing.dvd_total (a ^ n) b with h | h
    · exact h
    · exfalso
      rcases h with ⟨c, hc⟩
      have han : a ^ n ∈ (l i1).asIdeal := by
        rw [hc]
        exact (l i1).asIdeal.mul_mem_right c hb1
      exact ha1 ((l i1).isPrime.mem_of_pow_mem n han)

private lemma catalan_sum_antidiagonal (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal m, catalan p.1 * catalan p.2 = catalan (m + 1) := by
  rw [catalan_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m - i)) (m + 1)]

/--
If \( R \) is a valuation ring of Krull dimension \( \geq 2 \),
then the formal power series ring \( R[[X]] \) is not integrally closed.-/
theorem powerSeries_not_integrallyClosed_of_two_lt_ringKrullDim (R : Type) [CommRing R]
    [IsDomain R] [ValuationRing R] (two_lt : 2 ≤ ringKrullDim R) :
    ¬ (IsIntegrallyClosed R⟦X⟧) := by
  intro hIC
  obtain ⟨a, b, ha0, ha_nu, hb0, hdvd⟩ := valuationRing_exists_infinitesimal_dvd R two_lt
  let d : ℕ → R := fun n => Classical.choose (hdvd (2 * n + 1))
  have hd : ∀ n : ℕ, a ^ (2 * n + 1) * d n = b := fun n =>
    (Classical.choose_spec (hdvd (2 * n + 1))).symm
  have hd_mul : ∀ i j : ℕ, d i * d j = a * b * d (i + j + 1) := by
    intro i j
    apply mul_left_cancel₀ (pow_ne_zero (2 * i + 2 * j + 2) ha0)
    have hL : a ^ (2 * i + 2 * j + 2) * (d i * d j) = b * b := by
      calc a ^ (2 * i + 2 * j + 2) * (d i * d j)
          = (a ^ (2 * i + 1) * d i) * (a ^ (2 * j + 1) * d j) := by
              rw [show 2 * i + 2 * j + 2 = (2 * i + 1) + (2 * j + 1) by omega, pow_add]
              ring
        _ = b * b := by rw [hd i, hd j]
    have hR : a ^ (2 * i + 2 * j + 2) * (a * b * d (i + j + 1)) = b * b := by
      calc a ^ (2 * i + 2 * j + 2) * (a * b * d (i + j + 1))
          = b * (a ^ (2 * (i + j + 1) + 1) * d (i + j + 1)) := by
              rw [show 2 * (i + j + 1) + 1 = (2 * i + 2 * j + 2) + 1 by omega, pow_succ]
              ring
        _ = b * b := by rw [hd (i + j + 1)]
    rw [hL, hR]
  let g : R⟦X⟧ := PowerSeries.mk (fun k =>
    match k with
    | 0 => 0
    | n + 1 => (catalan n : R) * d n)
  have hg0 : PowerSeries.coeff R 0 g = 0 := by simp [g]
  have hg_succ : ∀ n : ℕ, PowerSeries.coeff R (n + 1) g = (catalan n : R) * d n := by
    intro n; simp [g]
  have hrel : g ^ 2 - C R (a * b) * g + C R (b ^ 2) * X = 0 := by
    ext k
    simp only [map_add, map_sub, map_zero, sq, PowerSeries.coeff_C_mul]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_mul, Finset.antidiagonal_zero, Finset.sum_singleton, hg0,
        PowerSeries.coeff_zero_X]
      ring
    | succ k =>
      cases k with
      | zero =>
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.antidiagonal_zero,
          Finset.sum_singleton, hg0, hg_succ 0, catalan_zero, Nat.cast_one, one_mul,
          PowerSeries.coeff_one_X]
        have hd0 : a * d 0 = b := by simpa using hd 0
        calc 0 * d 0 + d 0 * 0 - a * b * d 0 + b * b * 1
            = -(b * (a * d 0)) + b * b := by ring
          _ = -(b * b) + b * b := by rw [hd0]
          _ = 0 := by ring
      | succ m =>
        rw [PowerSeries.coeff_X, if_neg (by omega), mul_zero, add_zero]
        rw [hg_succ (m + 1)]
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
        simp only [hg0, zero_mul, mul_zero, zero_add, add_zero]
        have hsum :
            ∑ p ∈ Finset.antidiagonal m,
              PowerSeries.coeff R (p.1 + 1) g * PowerSeries.coeff R (p.2 + 1) g =
            a * b * ((catalan (m + 1) : R) * d (m + 1)) := by
          have hterm : ∀ p ∈ Finset.antidiagonal m,
              PowerSeries.coeff R (p.1 + 1) g * PowerSeries.coeff R (p.2 + 1) g =
              ((catalan p.1 * catalan p.2 : ℕ) : R) * (a * b * d (m + 1)) := by
            intro p hp
            rw [Finset.mem_antidiagonal] at hp
            rw [hg_succ p.1, hg_succ p.2, Nat.cast_mul]
            calc (catalan p.1 : R) * d p.1 * ((catalan p.2 : R) * d p.2)
                = (catalan p.1 : R) * (catalan p.2 : R) * (d p.1 * d p.2) := by ring
              _ = (catalan p.1 : R) * (catalan p.2 : R) * (a * b * d (p.1 + p.2 + 1)) := by
                  rw [hd_mul]
              _ = (catalan p.1 : R) * (catalan p.2 : R) * (a * b * d (m + 1)) := by rw [hp]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, catalan_sum_antidiagonal]
          ring
        rw [hsum, sub_self]
  -- Now exhibit an integral element in FractionRing R⟦X⟧ not in R⟦X⟧
  let K := FractionRing R⟦X⟧
  let ι : R⟦X⟧ →+* K := algebraMap R⟦X⟧ K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R⟦X⟧ K
  have hCb_ne : C R b ≠ 0 := by
    intro h
    exact hb0 (by simpa using congrArg (PowerSeries.coeff R 0) h)
  have hιCb_ne : ι (C R b) ≠ 0 := fun h => hCb_ne (hι_inj (by simpa using h))
  let α : K := ι g / ι (C R b)
  have hα_int : IsIntegral R⟦X⟧ α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (C R a) * Polynomial.X + Polynomial.C X, ?_, ?_⟩
    · have hdeg1 : (Polynomial.C (C R a) * Polynomial.X : Polynomial R⟦X⟧).degree <
          (Polynomial.X ^ 2 : Polynomial R⟦X⟧).degree := by
        refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (C R a)) ?_
        simp [Polynomial.degree_X_pow]
      have hdeg2 : (Polynomial.C (X : R⟦X⟧) : Polynomial R⟦X⟧).degree <
          (Polynomial.X ^ 2 - Polynomial.C (C R a) * Polynomial.X : Polynomial R⟦X⟧).degree := by
        have hsub : (Polynomial.X ^ 2 - Polynomial.C (C R a) * Polynomial.X : Polynomial R⟦X⟧).degree =
            (Polynomial.X ^ 2 : Polynomial R⟦X⟧).degree :=
          Polynomial.degree_sub_eq_left_of_degree_lt hdeg1
        rw [hsub]
        refine lt_of_le_of_lt Polynomial.degree_C_le ?_
        simp [Polynomial.degree_X_pow]
      exact ((Polynomial.monic_X_pow 2).sub_of_left hdeg1).add_of_left hdeg2
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
      change α ^ 2 - ι (C R a) * α + ι X = 0
      dsimp only [α]
      field_simp [hιCb_ne]
      have hrel' := congrArg ι hrel
      simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hrel'
      linear_combination ι (C R b) * hrel'
  obtain ⟨h, hh⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hα_int
  have hgh : C R b * h = g := by
    apply hι_inj
    rw [map_mul]
    change ι (C R b) * algebraMap R⟦X⟧ K h = ι g
    rw [hh]
    exact mul_div_cancel₀ (ι g) hιCb_ne
  have hc1 := congrArg (PowerSeries.coeff R 1) hgh
  rw [PowerSeries.coeff_C_mul, hg_succ 0, catalan_zero, Nat.cast_one, one_mul] at hc1
  have hd0 : a * d 0 = b := by simpa using hd 0
  have hunit_eq : b * (a * PowerSeries.coeff R 1 h) = b * 1 := by
    calc b * (a * PowerSeries.coeff R 1 h) = a * (b * PowerSeries.coeff R 1 h) := by ring
      _ = a * d 0 := by rw [hc1]
      _ = b := hd0
      _ = b * 1 := (mul_one b).symm
  have ha1 : a * PowerSeries.coeff R 1 h = 1 := mul_left_cancel₀ hb0 hunit_eq
  exact ha_nu (isUnit_of_mul_eq_one a _ ha1)
