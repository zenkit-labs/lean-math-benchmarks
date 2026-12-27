import Mathlib

open Polynomial

/--
Let \( R \subset R' \) be an extension of integral domains, and let \( \overline{R} \) be the integral closure of \( R \) in \( R' \).
Show that for any two monic polynomials \( f, g \in R'[t] \) with \( f \cdot g \in R[t] \),
we have \( f, g \in \overline{R}[t] \).-/
theorem mem_polynomial_integral_closure_of_prod_mem_polynomial (R S : Type) [CommRing R]
    [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [NoZeroSMulDivisors R S] (f g : S[X])
    (mem : f * g ∈ lifts (algebraMap R S)) (hf : f.Monic) (hg : g.Monic) :
    f ∈ lifts (integralClosure R S).subtype ∧ g ∈ lifts (integralClosure R S).subtype := by
  have key : ∀ (a b : S[X]), a * b ∈ lifts (algebraMap R S) → a.Monic → b.Monic →
      a ∈ lifts (integralClosure R S).subtype := by
    intro a b hab ha hb
    rcases (mem_lifts (a * b)).mp hab with ⟨p, hp⟩
    have hinjRS : Function.Injective (algebraMap R S) := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      have hsmul : r • (1 : S) = 0 := by simpa [Algebra.smul_def] using hr
      exact (smul_eq_zero.mp hsmul).resolve_right one_ne_zero
    have hp_monic : p.Monic := by
      have h1 : (p.map (algebraMap R S)).Monic := by
        rw [hp]
        exact ha.mul hb
      exact Polynomial.monic_of_injective hinjRS h1
    let K := FractionRing S
    have hd : a.map (algebraMap S K) ∣ p.map (algebraMap R K) := by
      refine ⟨b.map (algebraMap S K), ?_⟩
      rw [IsScalarTower.algebraMap_eq R S K, ← Polynomial.map_map, hp, Polynomial.map_mul]
    have hliftK : a.map (algebraMap S K) ∈ lifts (algebraMap (integralClosure R K) K) :=
      integralClosure.mem_lifts_of_monic_of_dvd_map K hp_monic (ha.map _) hd
    rw [lifts_iff_coeff_lifts] at hliftK ⊢
    intro n
    rcases hliftK n with ⟨c, hc⟩
    have hc_int : IsIntegral R (algebraMap S K (a.coeff n)) := by
      rw [← coeff_map, ← hc]
      exact c.2
    have ha_int : IsIntegral R (a.coeff n) :=
      (isIntegral_algebraMap_iff (IsFractionRing.injective S K)).mp hc_int
    exact ⟨⟨a.coeff n, ha_int⟩, rfl⟩
  exact ⟨key f g mem hf hg, key g f (by rwa [mul_comm]) hg hf⟩
