import Mathlib

open IntermediateField Polynomial

section

private noncomputable def polySwapHom (F : Type) [Field F] : F[X][X] →+* F[X][X] :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

private lemma polySwapHom_C (F : Type) [Field F] (p : F[X]) :
    polySwapHom F (Polynomial.C p) = p.map Polynomial.C := by
  simp [polySwapHom]

private lemma polySwapHom_X (F : Type) [Field F] :
    polySwapHom F Polynomial.X = Polynomial.C Polynomial.X := by
  simp [polySwapHom]

private lemma polySwapHom_map_C (F : Type) [Field F] (p : F[X]) :
    polySwapHom F (p.map Polynomial.C) = Polynomial.C p := by
  induction p using Polynomial.induction_on' with
  | h_add p q hp hq =>
    rw [Polynomial.map_add, map_add, hp, hq, ← map_add]
  | h_monomial n a =>
    simp only [polySwapHom, Polynomial.map_monomial, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_monomial]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C, ← map_pow, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial]

private lemma polySwapHom_comp_self (F : Type) [Field F] :
    (polySwapHom F).comp (polySwapHom F) = RingHom.id F[X][X] := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro c
      simp [polySwapHom_C, polySwapHom_map_C]
    · simp [polySwapHom_C, polySwapHom_X]
  · simp [polySwapHom_X, polySwapHom_C]

private noncomputable def polySwapEquiv (F : Type) [Field F] : F[X][X] ≃+* F[X][X] :=
  RingEquiv.ofHomInv (polySwapHom F) (polySwapHom F)
    (polySwapHom_comp_self F) (polySwapHom_comp_self F)

private noncomputable def polyMapRingEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    R[X] ≃+* S[X] :=
  RingEquiv.ofHomInv (Polynomial.mapRingHom e.toRingHom) (Polynomial.mapRingHom e.symm.toRingHom)
    (by
      apply Polynomial.ringHom_ext'
      · ext r; simp
      · simp)
    (by
      apply Polynomial.ringHom_ext'
      · ext s; simp
      · simp)

private lemma ratFunc_aeval_X {F : Type} [Field F] (p : F[X]) :
    Polynomial.aeval (RatFunc.X : RatFunc F) p = algebraMap F[X] (RatFunc F) p := by
  induction p using Polynomial.induction_on' with
  | h_add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | h_monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      RatFunc.algebraMap_eq_C]

private lemma irreducible_C_sub_X_mul_C {R : Type*} [CommRing R] [IsDomain R]
    {f g : R[X]} (hg : g ≠ 0) (hcop : IsCoprime f g) :
    Irreducible (Polynomial.C f - Polynomial.X * Polynomial.C g : R[X][X]) := by
  set L : R[X][X] := Polynomial.C f - Polynomial.X * Polynomial.C g
  have hL_eq : L = Polynomial.C (-g) * Polynomial.X + Polynomial.C f := by
    simp only [L, map_neg]
    ring
  have hL_deg : L.natDegree = 1 := by
    rw [hL_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr hg), Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (neg_ne_zero.mpr hg),
        Polynomial.natDegree_X]
      exact zero_lt_one
  have hL_ne0 : L ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hL_deg
    exact Nat.zero_ne_one hL_deg
  have hL_nu : ¬ IsUnit L := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hL_nu, ?_⟩
  intro u v huv
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv; exact hL_ne0 huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv; exact hL_ne0 huv
  have hsum : u.natDegree + v.natDegree = 1 := by
    rw [← hL_deg, huv, Polynomial.natDegree_mul hu0 hv0]
  have hcase : ∀ a b : R[X][X], L = a * b → a.natDegree = 0 → IsUnit a := by
    intro a b hab ha0
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at hab ⊢
    set r := a.coeff 0
    have hc0 : f = r * b.coeff 0 := by
      have h := congrArg (fun p : R[X][X] => p.coeff 0) hab
      simpa [L, Polynomial.coeff_C_mul] using h
    have hc1 : -g = r * b.coeff 1 := by
      have h := congrArg (fun p : R[X][X] => p.coeff 1) hab
      simpa [hL_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X] using h
    have hrf : r ∣ f := ⟨b.coeff 0, hc0⟩
    have hrg : r ∣ g := ⟨-b.coeff 1, by rw [mul_neg, ← hc1, neg_neg]⟩
    have hr1 : r ∣ 1 := by
      rcases hcop with ⟨s, t, hst⟩
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hrf s) (dvd_mul_of_dvd_right hrg t)
    exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_one hr1)
  have hdeg_cases : u.natDegree = 0 ∨ v.natDegree = 0 := by omega
  rcases hdeg_cases with hu_deg | hv_deg
  · exact Or.inl (hcase u v huv hu_deg)
  · exact Or.inr (hcase v u (by rw [huv, mul_comm]) hv_deg)

private lemma ratFunc_div_not_mem_C (F : Type) [Field F] (f g : F[X]) (hf : f ≠ 0)
    (hg : g ≠ 0) (hcoprime : IsCoprime f g) (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0))
    (c : F) : (f : RatFunc F) / g ≠ algebraMap F (RatFunc F) c := by
  intro hc
  have hg_rf : (g : RatFunc F) ≠ 0 := by
    intro h0
    exact hg (IsFractionRing.injective F[X] (RatFunc F) (by rw [map_zero]; exact h0))
  have hfg_rf : (f : RatFunc F) = algebraMap F[X] (RatFunc F) (C c * g) := by
    rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← hc]
    change (f : RatFunc F) = (f : RatFunc F) / (g : RatFunc F) * (g : RatFunc F)
    exact (div_mul_cancel₀ _ hg_rf).symm
  have hfg_poly : f = C c * g := IsFractionRing.injective F[X] (RatFunc F) hfg_rf
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hfg_poly
    exact hf hfg_poly
  have hg_unit : IsUnit g := by
    rcases hcoprime with ⟨a, b, hab⟩
    rw [hfg_poly] at hab
    refine isUnit_of_dvd_one ⟨a * C c + b, ?_⟩
    linear_combination -hab
  have hg_deg0 : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hg_unit
  have hf_deg0 : f.natDegree = 0 := by
    rw [hfg_poly, natDegree_C_mul hc0, hg_deg0]
  exact hfg ⟨hf_deg0, hg_deg0⟩

private lemma adjoin_X_eq_top (F : Type) [Field F] (K : IntermediateField F (RatFunc F)) :
    IntermediateField.adjoin K ({(RatFunc.X : RatFunc F)} : Set (RatFunc F)) = ⊤ := by
  have hpoly : ∀ p : F[X], algebraMap F[X] (RatFunc F) p ∈
      IntermediateField.adjoin K ({(RatFunc.X : RatFunc F)} : Set (RatFunc F)) := by
    intro p
    rw [← ratFunc_aeval_X]
    induction p using Polynomial.induction_on' with
    | h_add a b ha hb => rw [map_add]; exact add_mem ha hb
    | h_monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
      refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self K _) n)
      exact IntermediateField.algebraMap_mem _ (algebraMap F K c)
  rw [eq_top_iff]
  intro x _
  rw [← RatFunc.num_div_denom x]
  exact div_mem (hpoly (RatFunc.num x)) (hpoly (RatFunc.denom x))

private lemma Q_prime_irreducible_map (F : Type) [Field F] (f g : F[X]) (hf : f ≠ 0)
    (hg : g ≠ 0) (hcoprime : IsCoprime f g) (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    Irreducible ((f.map C - C X * g.map C : F[X][X]).map (algebraMap F[X] (RatFunc F))) := by
  classical
  letI : NormalizedGCDMonoid F[X] := UniqueFactorizationMonoid.toNormalizedGCDMonoid F[X]
  let Q' : F[X][X] := f.map C - C X * g.map C
  have hQ'_irr : Irreducible Q' := by
    have hswap : polySwapEquiv F Q' = C f - X * C g := by
      simp [polySwapEquiv, Q', polySwapHom_map_C, polySwapHom_C, polySwapHom_X]
    rw [← MulEquiv.irreducible_iff (polySwapEquiv F).toMulEquiv]
    change Irreducible (polySwapEquiv F Q')
    rw [hswap]
    exact irreducible_C_sub_X_mul_C hg hcoprime
  have hQ'_deg_pos : 0 < Q'.natDegree := by
    have hmax : 0 < max f.natDegree g.natDegree := by
      by_contra hle
      exact hfg ⟨by omega, by omega⟩
    have hcoeff_ne : Q'.coeff (max f.natDegree g.natDegree) ≠ 0 := by
      intro h0
      simp only [Q', coeff_sub, coeff_C_mul, coeff_map, sub_eq_zero] at h0
      have hc0 := congrArg (fun p : F[X] => p.coeff 0) h0
      have hc1 := congrArg (fun p : F[X] => p.coeff 1) h0
      simp only [coeff_C_zero, coeff_X_mul_zero] at hc0
      simp only [coeff_C_succ, coeff_X_mul, coeff_C_zero] at hc1
      rcases le_total f.natDegree g.natDegree with hle | hle
      · rw [max_eq_right hle] at hc1
        exact leadingCoeff_ne_zero.mpr hg hc1.symm
      · rw [max_eq_left hle] at hc0
        exact leadingCoeff_ne_zero.mpr hf hc0
    have hle := le_natDegree_of_ne_zero hcoeff_ne
    omega
  have hQ'_prim : Q'.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨w, hw⟩
    rcases hQ'_irr.isUnit_or_isUnit hw with hru | hwu
    · exact Polynomial.isUnit_C.mp hru
    · exfalso
      have hCr0 : (C r : F[X][X]) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hw
        exact hQ'_irr.ne_zero hw
      have hQ0 : Q'.natDegree = 0 := by
        rw [hw, natDegree_mul hCr0 hwu.ne_zero, natDegree_C, natDegree_eq_zero_of_isUnit hwu,
          zero_add]
      omega
  exact (IsPrimitive.irreducible_iff_irreducible_map_fraction_map hQ'_prim).mp hQ'_irr

end

/-- Let $F$ be a field, and let $f, g \in F[x] \setminus \{0\}$ be relatively prime and not both
constant. Show that $F(x)$ has finite degree $d = \max(\deg(f), \deg(g))$ over its subfield $F\left
(\frac{f}{g}\right)$. -/
theorem finrank_adjoin_dvd_eq_max_natDegree (F : Type) [Field F] (f g : F[X]) (hf : f ≠ 0)
    (hg : g ≠ 0) (hcoprime : IsCoprime f g) (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    Module.finrank F⟮(f : RatFunc F) / g⟯ (RatFunc F) = max f.natDegree g.natDegree := by
  set t : RatFunc F := (f : RatFunc F) / g
  set K : IntermediateField F (RatFunc F) := F⟮t⟯
  let tK : K := ⟨t, IntermediateField.mem_adjoin_simple_self F t⟩
  have hg_rf : (g : RatFunc F) ≠ 0 := by
    intro h0
    exact hg (IsFractionRing.injective F[X] (RatFunc F) (by rw [map_zero]; exact h0))
  have ht_not_F : ∀ c : F, t ≠ algebraMap F (RatFunc F) c :=
    ratFunc_div_not_mem_C F f g hf hg hcoprime hfg
  let P : K[X] := f.map (algebraMap F K) - C tK * g.map (algebraMap F K)
  have hP_coeff_zero : ∀ n : ℕ, P.coeff n = 0 ↔ f.coeff n = 0 ∧ g.coeff n = 0 := by
    intro n
    constructor
    · intro h0
      have h0' : algebraMap F (RatFunc F) (f.coeff n) -
          t * algebraMap F (RatFunc F) (g.coeff n) = 0 := by
        have hval := congrArg Subtype.val h0
        simpa [P, tK, coeff_sub, coeff_C_mul, coeff_map] using hval
      have hg0 : g.coeff n = 0 := by
        by_contra hgn
        have hgn' : algebraMap F (RatFunc F) (g.coeff n) ≠ 0 := by simpa using hgn
        have ht_eq : t = algebraMap F (RatFunc F) (f.coeff n / g.coeff n) := by
          rw [map_div₀]
          exact eq_div_of_mul_eq hgn' (sub_eq_zero.mp h0').symm
        exact ht_not_F (f.coeff n / g.coeff n) ht_eq
      have hf0 : f.coeff n = 0 := by
        rw [hg0, map_zero, mul_zero, sub_zero] at h0'
        exact (algebraMap F (RatFunc F)).injective (by simpa using h0')
      exact ⟨hf0, hg0⟩
    · rintro ⟨hf0, hg0⟩
      simp [P, coeff_sub, coeff_C_mul, coeff_map, hf0, hg0]
  have hP_deg : P.natDegree = max f.natDegree g.natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [hP_coeff_zero]
      exact ⟨coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hn),
             coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hn)⟩
    · apply le_natDegree_of_ne_zero
      intro h0
      rw [hP_coeff_zero] at h0
      rcases le_total f.natDegree g.natDegree with hle | hle
      · rw [max_eq_right hle] at h0
        exact leadingCoeff_ne_zero.mpr hg h0.2
      · rw [max_eq_left hle] at h0
        exact leadingCoeff_ne_zero.mpr hf h0.1
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hpos : 0 < max f.natDegree g.natDegree := by
      by_contra hle
      exact hfg ⟨by omega, by omega⟩
    rw [h0, natDegree_zero] at hP_deg
    omega
  have hP_root : aeval (RatFunc.X : RatFunc F) P = 0 := by
    have hmap : ∀ p : F[X], aeval (RatFunc.X : RatFunc F) (p.map (algebraMap F K)) =
        algebraMap F[X] (RatFunc F) p := fun p => by
      rw [aeval_map_algebraMap, ratFunc_aeval_X]
    simp only [P, map_sub, map_mul, aeval_C, hmap]
    change (f : RatFunc F) - t * (g : RatFunc F) = 0
    simp [t, div_mul_cancel₀ _ hg_rf]
  have hX_int : IsIntegral K (RatFunc.X : RatFunc F) :=
    isAlgebraic_iff_isIntegral.mp ⟨P, hP_ne0, hP_root⟩
  have hKX_top : IntermediateField.adjoin K ({(RatFunc.X : RatFunc F)} : Set (RatFunc F)) = ⊤ :=
    adjoin_X_eq_top F K
  have hφ_inj : Function.Injective (aeval tK : F[X] →ₐ[F] K) := by
    by_contra hnot
    have hnt : ∃ q : F[X], q ≠ 0 ∧ aeval tK q = 0 := by
      by_contra hall
      push_neg at hall
      apply hnot
      intro a b hab
      have hsub : aeval tK (a - b) = 0 := by rw [map_sub, hab, sub_self]
      by_contra hne
      exact hall (a - b) (sub_ne_zero.mpr hne) hsub
    obtain ⟨q, hq0, hqt⟩ := hnt
    have ht_int : IsIntegral F t := by
      rw [← isAlgebraic_iff_isIntegral]
      refine ⟨q, hq0, ?_⟩
      have h1 := aeval_algHom_apply K.val tK q
      rw [hqt, map_zero] at h1
      exact h1
    haveI : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional ht_int
    haveI : FiniteDimensional K (RatFunc F) := by
      haveI := IntermediateField.adjoin.finiteDimensional hX_int
      exact LinearEquiv.finiteDimensional
        ((IntermediateField.equivOfEq hKX_top).trans IntermediateField.topEquiv).toLinearEquiv
    haveI : FiniteDimensional F (RatFunc F) := FiniteDimensional.trans F K (RatFunc F)
    haveI : Algebra.IsAlgebraic F (RatFunc F) := Algebra.IsAlgebraic.of_finite F (RatFunc F)
    obtain ⟨r, hr0, hrX⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) (RatFunc.X : RatFunc F)
    rw [ratFunc_aeval_X] at hrX
    exact hr0 (IsFractionRing.injective F[X] (RatFunc F) (by rw [map_zero]; exact hrX))
  have hφ_nzd : nonZeroDivisors F[X] ≤ Submonoid.comap (aeval tK) (nonZeroDivisors K) := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    exact mem_nonZeroDivisors_iff_ne_zero.mp hp (hφ_inj (by rw [h0, map_zero]))
  let ψ : RatFunc F →ₐ[F] K := RatFunc.liftAlgHom (aeval tK) hφ_nzd
  have hψ_alg : ∀ p : F[X], ψ (algebraMap F[X] (RatFunc F) p) = aeval tK p := by
    intro p
    have h1 := RatFunc.liftAlgHom_apply_div (aeval tK) hφ_nzd p 1
    simpa [RatFunc.algebraMap_eq_C] using h1
  have hψ_X : ψ RatFunc.X = tK := by
    rw [← RatFunc.algebraMap_X, hψ_alg, aeval_X]
  have hψ_surj : Function.Surjective ψ := by
    intro y
    let S : IntermediateField F (RatFunc F) := (K.val.comp ψ).fieldRange
    have hKS : K ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨RatFunc.X, ?_⟩
      simp [hψ_X, tK]
    obtain ⟨w, hw⟩ := hKS y.2
    refine ⟨w, Subtype.ext ?_⟩
    simpa using hw
  let ψe : RatFunc F ≃ₐ[F] K := AlgEquiv.ofBijective ψ ⟨ψ.injective, hψ_surj⟩
  have hmap_Q' :
      ((f.map C - C X * g.map C : F[X][X]).map (algebraMap F[X] (RatFunc F))).map ψe.toRingHom =
        P := by
    rw [Polynomial.map_map]
    have hcomp : ψe.toRingHom.comp (algebraMap F[X] (RatFunc F)) = (aeval tK).toRingHom := by
      apply RingHom.ext
      intro p
      exact hψ_alg p
    rw [hcomp]
    simp only [P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    congr 1
    · congr 1; apply RingHom.ext; intro c; simp
    · congr 1
      · simp
      · congr 1; apply RingHom.ext; intro c; simp
  have hP_rf_irr := Q_prime_irreducible_map F f g hf hg hcoprime hfg
  have hP_irr : Irreducible P := by
    rw [← hmap_Q']
    exact (MulEquiv.irreducible_iff (polyMapRingEquiv ψe.toRingEquiv).toMulEquiv).mpr hP_rf_irr
  have hmp_dvd : minpoly K (RatFunc.X : RatFunc F) ∣ P := minpoly.dvd K _ hP_root
  have hmp_irr : Irreducible (minpoly K (RatFunc.X : RatFunc F)) := minpoly.irreducible hX_int
  have hassoc : Associated (minpoly K (RatFunc.X : RatFunc F)) P := by
    rcases hmp_dvd with ⟨w, hw⟩
    rcases hP_irr.isUnit_or_isUnit hw with hmu | hwu
    · exact (hmp_irr.1 hmu).elim
    · rcases hwu with ⟨u, rfl⟩
      exact ⟨u, hw.symm⟩
  have hmp_deg : (minpoly K (RatFunc.X : RatFunc F)).natDegree = max f.natDegree g.natDegree := by
    rw [← hP_deg]
    rcases hassoc with ⟨u, hu⟩
    rw [← hu]
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← hcu, mul_comm, natDegree_C_mul (isUnit_iff_ne_zero.mp hc)]
  have hfr_top : Module.finrank K (RatFunc F) =
      Module.finrank K (IntermediateField.adjoin K ({(RatFunc.X : RatFunc F)} : Set (RatFunc F))) :=
    (LinearEquiv.finrank_eq
      ((IntermediateField.equivOfEq hKX_top).trans IntermediateField.topEquiv).toLinearEquiv).symm
  rw [hfr_top, IntermediateField.adjoin.finrank hX_int, hmp_deg]
