import Mathlib

/--
All rings considered are noetherian.
Show that if \( R \) is an integral domain contained in the local ring \( (S, Q) \),
then there is a minimal prime of \( S \) contracting to \( 0 \) in \( R \).
-/
theorem exists_minimalPrime_map_zero (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra R S] [NoZeroSMulDivisors R S] :
    ∃ (p : minimalPrimes S), Ideal.comap (algebraMap R S) p.1 = ⊥ := by
  let M : Submonoid S := (nonZeroDivisors R).map (algebraMap R S)
  have hdisj : Disjoint ((⊥ : Ideal S) : Set S) (M : Set S) := by
    rw [Set.disjoint_left]
    rintro s hs ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_bot] at hs
    have hsmul : r • (1 : S) = 0 := by
      rw [Algebra.smul_def, mul_one, hs]
    rcases NoZeroSMulDivisors.eq_zero_or_eq_zero_of_smul_eq_zero hsmul with rfl | h1
    · exact one_ne_zero (hr 1 (mul_zero 1))
    · exact one_ne_zero h1
  obtain ⟨q, hq_prime, -, hq_disj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal S) M hdisj
  haveI : q.IsPrime := hq_prime
  obtain ⟨p, hp_min, hpq⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal S)) (J := q) bot_le
  refine ⟨⟨p, hp_min⟩, ?_⟩
  rw [eq_bot_iff]
  intro r hr
  rw [Ideal.mem_bot]
  by_contra hr0
  have hrM : algebraMap R S r ∈ (M : Set S) := ⟨r, mem_nonZeroDivisors_of_ne_zero hr0, rfl⟩
  exact Set.disjoint_left.mp hq_disj (hpq hr) hrM
