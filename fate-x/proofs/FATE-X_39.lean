import Mathlib

/--
Let \( R \) be a normal Noetherian domain, \( K \) its fraction field, \( L/K \) a finite field extension,
and \( \overline{R} \) the integral closure of \( R \) in \( L \).
Prove that only finitely many primes \( \mathfrak{P} \) of \( \overline{R} \) lie over a given prime \( \mathfrak{p} \) of \( R \).-/
theorem finite_primes_lies_over_of_finite_extension (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (L : Type) [Field L] [Algebra R L]
    [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L] (p : Ideal R) [p.IsPrime] :
    (p.primesOver (integralClosure R L)).Finite := by
  let K := FractionRing R
  let Ls : IntermediateField K L := separableClosure K L
  letI : Algebra R Ls := ((algebraMap K Ls).comp (algebraMap R K)).toAlgebra
  haveI : IsScalarTower R R Ls := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R K Ls := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower R Ls L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R L r = algebraMap K L (algebraMap R K r)
    exact IsScalarTower.algebraMap_apply R K L r
  haveI : Algebra.IsSeparable K Ls := inferInstance
  haveI : FiniteDimensional Ls L := FiniteDimensional.right K Ls L
  haveI : Algebra.IsAlgebraic Ls L := Algebra.IsAlgebraic.of_finite Ls L
  haveI : IsPurelyInseparable Ls L := by
    rw [← separableClosure.eq_bot_iff]
    exact separableClosure.separableClosure_eq_bot K L
  haveI : FiniteDimensional K Ls := FiniteDimensional.of_injective Ls.val.toLinearMap Ls.val.injective
  let Ss := integralClosure R Ls
  let S := integralClosure R L
  haveI : IsNoetherianRing Ss := IsIntegralClosure.isNoetherianRing R K Ls Ss
  -- Step 1: Every prime of Ss lying over p is a minimal prime of p.map (algebraMap R Ss).
  have hSs_fin : (p.primesOver Ss).Finite := by
    refine (Ideal.finite_minimalPrimes_of_isNoetherianRing Ss (p.map (algebraMap R Ss))).subset ?_
    intro q hq
    rcases hq with ⟨hq_prime, hq_over⟩
    have hq_comap : q.comap (algebraMap R Ss) = p := hq_over.over.symm
    refine ⟨⟨hq_prime, Ideal.map_le_iff_le_comap.mpr hq_comap.ge⟩, ?_⟩
    intro q' ⟨hq'_prime, hmap_le⟩ hq'_le
    have hq'_comap : q'.comap (algebraMap R Ss) = p := by
      refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hmap_le)
      rw [← hq_comap]
      exact Ideal.comap_mono hq'_le
    by_contra hnot
    have hnot' : ¬ q ≤ q' := hnot
    have hlt : q' < q := lt_of_le_not_le hq'_le hnot'
    have hlt_comap : q'.comap (algebraMap R Ss) < q.comap (algebraMap R Ss) :=
      Ideal.IsIntegralClosure.comap_lt_comap Ls hlt
    rw [hq'_comap, hq_comap] at hlt_comap
    exact lt_irrefl _ hlt_comap
  -- Step 2: Map Ss →+* S and show comap is injective on p.primesOver S.
  let ι : Ls →ₐ[R] L :=
    { toRingHom := algebraMap Ls L
      commutes' := fun r => (IsScalarTower.algebraMap_apply R Ls L r).symm }
  let φ : Ss →+* S :=
    { toFun := fun x => ⟨algebraMap Ls L x.1, x.2.map ι⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hφ_alg : φ.comp (algebraMap R Ss) = algebraMap R S := by
    ext r
    change algebraMap Ls L (algebraMap R Ls r) = algebraMap R L r
    exact (IsScalarTower.algebraMap_apply R Ls L r).symm
  refine Set.Finite.of_finite_image (f := Ideal.comap φ) ?_ ?_
  · refine hSs_fin.subset ?_
    rintro _ ⟨Q, ⟨hQ_prime, hQ_over⟩, rfl⟩
    refine ⟨hQ_prime.comap φ, ⟨?_⟩⟩
    change p = (Q.comap φ).comap (algebraMap R Ss)
    rw [Ideal.comap_comap, hφ_alg]
    exact hQ_over.over
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    rcases hQ₁ with ⟨hQ₁_prime, _⟩
    rcases hQ₂ with ⟨hQ₂_prime, _⟩
    obtain ⟨q, hq⟩ := ExpChar.exists Ls
    have hq_pos : 0 < q := by
      cases hq with
      | zero => exact Nat.one_pos
      | prime hp => exact hp.pos
    ext x
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem Ls q (x.1 : L)
    have hy_int : IsIntegral R y := by
      have hx_pow : IsIntegral R ((x.1 : L) ^ q ^ n) := x.2.pow (q ^ n)
      rw [← hy] at hx_pow
      exact (isIntegral_algHom_iff ι (algebraMap Ls L).injective).mp hx_pow
    let y' : Ss := ⟨y, hy_int⟩
    have hφy : φ y' = x ^ q ^ n := by
      ext
      exact hy
    have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
    have h1 : x ∈ Q₁ ↔ x ^ q ^ n ∈ Q₁ := (hQ₁_prime.pow_mem_iff_mem (q ^ n) hqn_pos).symm
    have h2 : x ∈ Q₂ ↔ x ^ q ^ n ∈ Q₂ := (hQ₂_prime.pow_mem_iff_mem (q ^ n) hqn_pos).symm
    rw [h1, h2, ← hφy]
    change y' ∈ Q₁.comap φ ↔ y' ∈ Q₂.comap φ
    rw [heq]
