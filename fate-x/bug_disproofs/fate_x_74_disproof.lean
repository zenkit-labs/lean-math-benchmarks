import Mathlib

open IsLocalRing ModuleCat CategoryTheory

instance (R : Type) [CommRing R] : CategoryTheory.HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)

/-- A commutative local noetherian ring $R$ is regular if $\dim m/m^2 = \dim R$. -/
class IsRegularLocalRing (R : Type) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R where
  reg : Module.finrank (ResidueField R) (CotangentSpace R) = ringKrullDim R

/-- A Noetherian local ring $R$ is a Gorenstein ring if $\mathrm{inj}.\dim_R R < +\infty$. -/
class IsGorensteinLocalRing (R : Type) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R where
  injDim_le_infity :
    ∃ n : ℕ, ∀ i : ℕ, n ≤ i →
    Subsingleton (Abelian.Ext.{0} (of.{0} R (ResidueField R)) (of.{0} R R) i)

/-- A Noetherian ring is a Gorenstein ring if its localization at every maximal ideal is a
  Gorenstein local ring. -/
class IsGorensteinRing (R : Type) [CommRing R] : Prop extends IsNoetherianRing R where
  localization_maximal_isGorensteinLocalRing :
    ∀ m : Ideal R, (_ : m.IsMaximal) → IsGorensteinLocalRing (Localization.AtPrime m)

namespace FATE_X_74_Counterexample

open MvPolynomial

abbrev R0 : Type := MvPolynomial (Fin 4) ℚ

noncomputable abbrev m0 : Ideal R0 := RingHom.ker (MvPolynomial.constantCoeff (R := ℚ) (σ := Fin 4))

instance m0_isMaximal : m0.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun q => ⟨MvPolynomial.C q, by simp⟩)

instance m0_isPrime : m0.IsPrime := m0_isMaximal.isPrime

abbrev R : Type := Localization.AtPrime m0

instance R_isNoetherianRing : IsNoetherianRing R :=
  IsLocalization.isNoetherianRing m0.primeCompl R MvPolynomial.isNoetherianRing

noncomputable abbrev toR : R0 →+* R := algebraMap R0 R

private lemma constantCoeff_ne_zero_of_mem_primeCompl (s : m0.primeCompl) :
    MvPolynomial.constantCoeff s.1 ≠ 0 := by
  intro h
  exact s.2 (RingHom.mem_ker.mpr h)

/-! ### Step 1: `IsRegularLocalRing R` -/

private lemma trdeg_strict_mono_of_surj {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (hf : Function.Surjective f) (hker : RingHom.ker f.toRingHom ≠ ⊥) :
    Algebra.trdeg ℚ B + 1 ≤ Algebra.trdeg ℚ A := by
  classical
  obtain ⟨a, ha_ker, ha_ne⟩ : ∃ a : A, f a = 0 ∧ a ≠ 0 := by
    by_contra h
    push_neg at h
    apply hker
    ext x
    simp only [RingHom.mem_ker, Ideal.mem_bot, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact ⟨fun hx => by_contra fun hne => hne (h x hx), fun hx => by rw [hx, map_zero]⟩
  obtain ⟨s, x, hx⟩ := exists_isTranscendenceBasis' ℚ B
  have hs_indep : AlgebraicIndependent ℚ x := hx.1
  have hcard_s : Cardinal.mk s = Algebra.trdeg ℚ B := hx.cardinalMk_eq_trdeg
  have hlift : ∀ j : s, ∃ y : A, f y = x j := fun j => hf (x j)
  choose lift hlift_eq using hlift
  let g : Option s → A := Option.elim' a lift
  have hcomp_eval : ∀ r : MvPolynomial (Option s) ℚ,
      MvPolynomial.aeval g r =
        Polynomial.aeval a ((MvPolynomial.optionEquivLeft ℚ s r).map (MvPolynomial.aeval lift).toRingHom) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]
      simp [AlgHom.toRingHom_eq_coe]
    | add p1 p2 ih1 ih2 =>
      simp only [map_add, Polynomial.map_add, ih1, ih2]
    | mul_X p1 i ih =>
      simp only [map_mul, Polynomial.map_mul, ih]
      cases i with
      | none =>
        simp [g, optionEquivLeft_X_none]
      | some j =>
        simp [g, optionEquivLeft_X_some]
  have hg_indep : AlgebraicIndependent ℚ g := by
    rw [algebraicIndependent_iff]
    intro p hp
    let q : Polynomial (MvPolynomial s ℚ) := MvPolynomial.optionEquivLeft ℚ s p
    have hq_eval : Polynomial.aeval a (q.map (MvPolynomial.aeval lift).toRingHom) = 0 := by
      rw [← hcomp_eval p, hp]
    suffices hq0 : q = 0 by
      exact (MvPolynomial.optionEquivLeft ℚ s).injective (by simpa [q] using hq0)
    by_contra hq_ne
    have hex : ∀ d : ℕ, ∀ r : Polynomial (MvPolynomial s ℚ), r.natDegree = d → r ≠ 0 →
        Polynomial.aeval a (r.map (MvPolynomial.aeval lift).toRingHom) = 0 →
        ∃ q' : Polynomial (MvPolynomial s ℚ), q'.coeff 0 ≠ 0 ∧
          Polynomial.aeval a (q'.map (MvPolynomial.aeval lift).toRingHom) = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro r hr_deg hr_ne hr_eval
        by_cases hc0 : r.coeff 0 = 0
        · obtain ⟨r1, hr1⟩ := Polynomial.X_dvd_iff.mpr hc0
          have hr1_ne : r1 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hr1; exact hr_ne hr1
          have hdeg : r1.natDegree < d := by
            rw [← hr_deg, hr1, Polynomial.natDegree_X_mul hr1_ne]; omega
          have hr1_eval : Polynomial.aeval a (r1.map (MvPolynomial.aeval lift).toRingHom) = 0 := by
            rw [hr1, Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X] at hr_eval
            exact (mul_eq_zero.mp hr_eval).resolve_left ha_ne
          exact ih r1.natDegree hdeg r1 rfl hr1_ne hr1_eval
        · exact ⟨r, hc0, hr_eval⟩
    obtain ⟨q', hq'0, hq'_eval⟩ := hex q.natDegree q rfl hq_ne hq_eval
    have hf0 : f (Polynomial.aeval a (q'.map (MvPolynomial.aeval lift).toRingHom)) = 0 := by
      rw [hq'_eval, map_zero]
    have hf_eval : f (Polynomial.aeval a (q'.map (MvPolynomial.aeval lift).toRingHom)) =
        MvPolynomial.aeval x (q'.coeff 0) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← AlgHom.coe_toRingHom,
          Polynomial.hom_eval₂, AlgHom.coe_toRingHom, ha_ker, Polynomial.eval₂_at_zero]
      have hcomp : f.comp (MvPolynomial.aeval lift) = MvPolynomial.aeval x := by
        ext j; simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hlift_eq]
      exact AlgHom.congr_fun hcomp (q'.coeff 0)
    rw [hf_eval] at hf0
    exact hq'0 (algebraicIndependent_iff.mp hs_indep (q'.coeff 0) hf0)
  have hle := hg_indep.cardinalMk_le_trdeg
  simp only [Cardinal.mk_option, hcard_s] at hle
  exact hle

private lemma ringKrullDim_R0_le_four : ringKrullDim R0 ≤ (4 : ℕ) := by
  rw [ringKrullDim, Order.krullDim_eq_iSup_length]
  refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
  suffices ∀ (k : ℕ) (p : LTSeries (PrimeSpectrum R0)),
      p.length = k → (k : Cardinal) + Algebra.trdeg ℚ (R0 ⧸ p.last.asIdeal) ≤ 4 by
    have h := this l.length l rfl
    have h4 : (l.length : Cardinal) ≤ 4 := le_trans (le_add_right le_rfl) h
    have h4' : l.length ≤ 4 := by exact_mod_cast h4
    exact_mod_cast h4'
  intro k
  induction k with
  | zero =>
    intro p hp
    simp only [Nat.cast_zero, zero_add]
    have h1 := trdeg_le_of_surjective
      (Ideal.Quotient.mkₐ ℚ p.last.asIdeal) Ideal.Quotient.mk_surjective
    have h2 : Algebra.trdeg ℚ R0 = 4 := by
      rw [MvPolynomial.trdeg_of_isDomain]; simp
    exact h1.trans h2.le
  | succ k ih =>
    intro p hp
    let p' : LTSeries (PrimeSpectrum R0) := p.eraseLast
    have hp'_len : p'.length = k := by simp [p', hp]
    have hih := ih p' hp'_len
    have hlt : p'.last.asIdeal < p.last.asIdeal := by
      have hstep := p.step ⟨k, by omega⟩
      have h1 : p'.last = p ⟨k, by omega⟩ := by
        dsimp [p', RelSeries.last, RelSeries.eraseLast]
        congr 1; ext; simp [hp]
      have h2 : p.last = p ⟨k + 1, by omega⟩ := by
        dsimp [RelSeries.last]
        congr 1; ext; simp [hp]
      rw [h1, h2]
      exact hstep
    let f : (R0 ⧸ p'.last.asIdeal) →ₐ[ℚ] (R0 ⧸ p.last.asIdeal) :=
      Ideal.Quotient.liftₐ p'.last.asIdeal (Ideal.Quotient.mkₐ ℚ p.last.asIdeal)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hlt.le ha))
    have hf_surj : Function.Surjective f := fun y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    have hker : RingHom.ker f.toRingHom ≠ ⊥ := by
      obtain ⟨x, hx_mem, hx_not⟩ := SetLike.exists_of_lt hlt
      intro hbot
      have h0 : f (Ideal.Quotient.mk _ x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem
      have hmem : Ideal.Quotient.mk p'.last.asIdeal x ∈ RingHom.ker f.toRingHom := h0
      rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
      exact hx_not hmem
    have hstep := trdeg_strict_mono_of_surj f hf_surj hker
    calc ((k + 1 : ℕ) : Cardinal) + Algebra.trdeg ℚ (R0 ⧸ p.last.asIdeal)
        = (k : Cardinal) + (Algebra.trdeg ℚ (R0 ⧸ p.last.asIdeal) + 1) := by
          push_cast; ring
      _ ≤ (k : Cardinal) + Algebra.trdeg ℚ (R0 ⧸ p'.last.asIdeal) :=
          add_le_add_left hstep _
      _ ≤ 4 := hih

private lemma ringKrullDim_R_eq_four : ringKrullDim R = 4 := by
  apply le_antisymm
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height m0 R, Ideal.height_eq_primeHeight]
    exact (Ideal.primeHeight_le_ringKrullDim).trans ringKrullDim_R0_le_four
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height m0 R, Ideal.height_eq_primeHeight]
    let φ : (k : Fin 5) → R0 →+* R0 := fun k =>
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin 4 => if i.val < k.val then 0 else MvPolynomial.X i)
    let P : Fin 5 → PrimeSpectrum R0 := fun k =>
      ⟨RingHom.ker (φ k), RingHom.ker_isPrime (φ k)⟩
    have hstrict : StrictMono P := by
      intro a b hab
      change RingHom.ker (φ a) < RingHom.ker (φ b)
      rw [SetLike.lt_iff_le_and_exists]
      refine ⟨?_, MvPolynomial.X ⟨a.val, by omega⟩, ?_, ?_⟩
      · intro p hp
        simp only [RingHom.mem_ker] at hp ⊢
        have hcomp : φ b = (φ b).comp (φ a) := by
          apply MvPolynomial.ringHom_ext
          · intro q; simp [φ]
          · intro i
            simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X']
            by_cases hi : i.val < a.val
            · have hi' : i.val < b.val := lt_trans hi hab
              simp [hi, hi']
            · simp [hi]
        rw [hcomp, RingHom.comp_apply, hp, map_zero]
      · simp only [RingHom.mem_ker, φ, MvPolynomial.eval₂Hom_X']
        have : a.val < b.val := hab
        simp [this]
      · simp only [RingHom.mem_ker, φ, MvPolynomial.eval₂Hom_X', lt_irrefl, ↓reduceIte]
        exact MvPolynomial.X_ne_zero _
    have hlast : (P 4).asIdeal = m0 := by
      ext p
      simp only [P, RingHom.mem_ker, m0]
      have h4 : φ 4 = MvPolynomial.C.comp MvPolynomial.constantCoeff := by
        apply MvPolynomial.ringHom_ext
        · intro q; simp [φ]
        · intro i
          simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X', constantCoeff_X, map_zero]
          have : i.val < (4 : Fin 5).val := i.isLt
          simp [this]
      rw [h4, RingHom.comp_apply, map_eq_zero_iff _ (MvPolynomial.C_injective (Fin 4) ℚ)]
    let s : LTSeries (PrimeSpectrum R0) :=
      { length := 4, toFun := P, step := fun i => hstrict (by simp [Fin.lt_def]) }
    have hle : (4 : ℕ∞) ≤ m0.primeHeight := by
      change (4 : ℕ∞) ≤ Order.height (⟨m0, m0_isPrime⟩ : PrimeSpectrum R0)
      have := Order.length_le_height (p := s) (x := ⟨m0, m0_isPrime⟩) (by
        change (P 4).asIdeal ≤ m0; rw [hlast])
      simpa [s] using this
    exact WithBot.coe_le_coe.mpr hle

private lemma m0_eq_span_X :
    m0 = Ideal.span (Set.range (MvPolynomial.X (R := ℚ) : Fin 4 → R0)) := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    rw [MvPolynomial.as_sum p]
    apply Ideal.sum_mem
    intro d _
    by_cases hd0 : d = 0
    · subst hd0
      have : MvPolynomial.coeff 0 p = 0 := by simpa [← MvPolynomial.constantCoeff_eq] using hp
      simp [this]
    · obtain ⟨i, hi⟩ : ∃ i : Fin 4, d i ≠ 0 := by
        apply Classical.byContradiction; intro h1; push_neg at h1; apply hd0; ext i; exact h1 i
      have hd_eq : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp; omega
        · simp [hj]
      rw [show MvPolynomial.monomial d (MvPolynomial.coeff d p) =
          MvPolynomial.X i * MvPolynomial.monomial (d - Finsupp.single i 1)
            (MvPolynomial.coeff d p) by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hd_eq]]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [m0]

private lemma single_add_split_eq_zero {i : Fin 4} {u v : Fin 4 →₀ ℕ}
    (huv : u + v = Finsupp.single i 1) (hu : u ≠ 0) : v = 0 := by
  have hu_pos : u i ≠ 0 := by
    intro hui
    apply hu; ext k
    have hk := DFunLike.congr_fun huv k
    simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply] at hk ⊢
    by_cases hki : i = k
    · subst hki; exact hui
    · simp [hki] at hk; omega
  ext j
  have hj := DFunLike.congr_fun huv j
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply] at hj ⊢
  by_cases hji : i = j
  · subst hji; simp at hj; omega
  · simp [hji] at hj; omega

private lemma coeff_single_eq_zero_of_mem_m0_sq {f : R0} (hf : f ∈ m0 ^ 2) (i : Fin 4) :
    MvPolynomial.coeff (Finsupp.single i 1) f = 0 := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun a b ha hb => by
    rw [MvPolynomial.coeff_add, ha, hb, add_zero])
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ⟨u, v⟩ huv
  rw [Finset.mem_antidiagonal] at huv
  by_cases hu : u = 0
  · subst hu
    have : MvPolynomial.coeff 0 a = 0 := by
      rw [← MvPolynomial.constantCoeff_eq]; exact RingHom.mem_ker.mp ha
    simp [this]
  · have hv : v = 0 := single_add_split_eq_zero huv hu
    subst hv
    have : MvPolynomial.coeff 0 b = 0 := by
      rw [← MvPolynomial.constantCoeff_eq]; exact RingHom.mem_ker.mp hb
    simp [this]

private lemma coeff_single_mul_of_mem_m0 (a b : R0) (hb : b ∈ m0) (i : Fin 4) :
    MvPolynomial.coeff (Finsupp.single i 1) (a * b) =
    MvPolynomial.constantCoeff a * MvPolynomial.coeff (Finsupp.single i 1) b := by
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (0, Finsupp.single i 1)]
  · dsimp only; rw [← MvPolynomial.constantCoeff_eq]
  · intro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : u = 0
    · subst hu
      rw [zero_add] at huv
      have heq : ((0 : Fin 4 →₀ ℕ), v) = ((0 : Fin 4 →₀ ℕ), Finsupp.single i 1) := Prod.ext rfl huv
      exact absurd heq hne
    · have hv : v = 0 := single_add_split_eq_zero huv hu
      subst hv
      have : MvPolynomial.coeff 0 b = 0 := by
        rw [← MvPolynomial.constantCoeff_eq]; exact RingHom.mem_ker.mp hb
      simp [this]
  · intro hnot; exfalso; apply hnot; exact Finset.mem_antidiagonal.mpr (zero_add _)

private lemma finrank_cotangentSpace_R :
    Module.finrank (ResidueField R) (CotangentSpace R) = 4 := by
  have hmR_eq : maximalIdeal R = Ideal.span (Set.range fun i : Fin 4 => toR (MvPolynomial.X i)) := by
    have h1 : m0.map toR = maximalIdeal R := Localization.AtPrime.map_eq_maximalIdeal
    have h2 : m0.map toR = (Ideal.span (Set.range (MvPolynomial.X (R := ℚ) : Fin 4 → R0))).map toR :=
      congr_arg (Ideal.map toR) m0_eq_span_X
    rw [← h1, h2, Ideal.map_span, ← Set.range_comp]
    rfl
  let b_vec : Fin 4 → CotangentSpace R := fun i =>
    Ideal.toCotangent (maximalIdeal R)
      ⟨toR (MvPolynomial.X i), by rw [hmR_eq]; exact Ideal.subset_span ⟨i, rfl⟩⟩
  have hgen : Submodule.span (ResidueField R) (Set.range b_vec) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ v
    rw [hmR_eq, Ideal.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, hc⟩ := hx
    have hsum : (⟨x, by rw [← hc]; rw [hmR_eq]; exact Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩ : maximalIdeal R) =
        ∑ i : Fin 4, c i • (⟨toR (MvPolynomial.X i), by
          rw [hmR_eq]; exact Ideal.subset_span ⟨i, rfl⟩⟩ : maximalIdeal R) := by
      ext; simp [← hc]
    rw [hsum, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    have hsmul : c i • b_vec i = (IsLocalRing.residue R (c i)) • b_vec i := rfl
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hlin_ind : LinearIndependent (ResidueField R) b_vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hlift : ∀ j : Fin 4, ∃ r : R, IsLocalRing.residue R r = g j :=
      fun j => IsLocalRing.residue_surjective (g j)
    choose r hr using hlift
    have hsum_mem : ∑ j : Fin 4, r j * toR (MvPolynomial.X j) ∈ (maximalIdeal R) ^ 2 := by
      have h0 : Ideal.toCotangent (maximalIdeal R)
          ⟨∑ j : Fin 4, r j * toR (MvPolynomial.X j),
            Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _
              (by rw [hmR_eq]; exact Ideal.subset_span ⟨j, rfl⟩)⟩ = 0 := by
        have : (⟨∑ j : Fin 4, r j * toR (MvPolynomial.X j),
            Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _
              (by rw [hmR_eq]; exact Ideal.subset_span ⟨j, rfl⟩)⟩ : maximalIdeal R) =
            ∑ j : Fin 4, r j • (⟨toR (MvPolynomial.X j),
              by rw [hmR_eq]; exact Ideal.subset_span ⟨j, rfl⟩⟩ : maximalIdeal R) := by
          ext; simp
        rw [this, map_sum]
        simpa [← hr, b_vec] using hg
      exact (Ideal.toCotangent_eq_zero _ _).mp h0
    have hmR2 : (maximalIdeal R) ^ 2 = (m0 ^ 2).map toR := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_pow]
    rw [hmR2] at hsum_mem
    have hmk : ∀ j : Fin 4, ∃ (p : R0) (s : m0.primeCompl), IsLocalization.mk' R p s = r j :=
      fun j => IsLocalization.mk'_surjective m0.primeCompl (r j)
    choose p s hs using hmk
    let S : m0.primeCompl := ∏ j : Fin 4, s j
    let q : Fin 4 → R0 := fun j => p j * (∏ k ∈ Finset.univ.erase j, (s k).1)
    have hS_mul : toR S.1 * (∑ j : Fin 4, r j * toR (MvPolynomial.X j)) =
        toR (∑ j : Fin 4, q j * MvPolynomial.X j) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hS_eq : S.1 = (s j).1 * ∏ k ∈ Finset.univ.erase j, (s k).1 := by
        simpa [S, Submonoid.coe_finset_prod] using
          (Finset.mul_prod_erase Finset.univ (fun k => (s k).1) (Finset.mem_univ j)).symm
      rw [← hs j, hS_eq, map_mul]
      calc toR (s j).1 * toR (∏ k ∈ Finset.univ.erase j, (s k).1) *
            (IsLocalization.mk' R (p j) (s j) * toR (MvPolynomial.X j))
          = (toR (s j).1 * IsLocalization.mk' R (p j) (s j)) *
            (toR (∏ k ∈ Finset.univ.erase j, (s k).1) * toR (MvPolynomial.X j)) := by ring
        _ = toR (p j) * (toR (∏ k ∈ Finset.univ.erase j, (s k).1) * toR (MvPolynomial.X j)) := by
            rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
        _ = toR (q j * MvPolynomial.X j) := by simp [q, map_mul, mul_assoc]
    have hmem2 : toR (∑ j : Fin 4, q j * MvPolynomial.X j) ∈ (m0 ^ 2).map toR := by
      rw [← hS_mul]
      exact Ideal.mul_mem_left _ _ hsum_mem
    obtain ⟨⟨⟨w, hw_mem⟩, t⟩, ht_eq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff m0.primeCompl R).mp hmem2
    have heqR : toR (t.1 * ∑ j : Fin 4, q j * MvPolynomial.X j) = toR w := by
      rw [map_mul, mul_comm]; exact ht_eq
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists m0.primeCompl R).mp heqR
    have huw_mem : u.1 * (t.1 * ∑ j : Fin 4, q j * MvPolynomial.X j) ∈ m0 ^ 2 := by
      rw [hu]; exact Ideal.mul_mem_left _ _ hw_mem
    have hcoeff0 := coeff_single_eq_zero_of_mem_m0_sq huw_mem i
    have hsum_m0 : ∑ j : Fin 4, q j * MvPolynomial.X j ∈ m0 := by
      apply Ideal.sum_mem
      intro j _
      exact Ideal.mul_mem_left _ _ (by simp [m0])
    have htsum_m0 : t.1 * ∑ j : Fin 4, q j * MvPolynomial.X j ∈ m0 :=
      Ideal.mul_mem_left _ _ hsum_m0
    rw [coeff_single_mul_of_mem_m0 _ _ htsum_m0 i,
        coeff_single_mul_of_mem_m0 _ _ hsum_m0 i] at hcoeff0
    have hsum_c : MvPolynomial.coeff (Finsupp.single i 1) (∑ j : Fin 4, q j * MvPolynomial.X j) =
        MvPolynomial.constantCoeff (q i) := by
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
      · rw [coeff_single_mul_of_mem_m0 (q i) (MvPolynomial.X i) (by simp [m0]) i]
        simp [MvPolynomial.coeff_X]
      · intro j _ hji
        rw [coeff_single_mul_of_mem_m0 (q j) (MvPolynomial.X j) (by simp [m0]) i]
        have hne_s : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun h =>
          hji (Finsupp.single_left_injective one_ne_zero h)
        simp [MvPolynomial.coeff_X', hne_s]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_c] at hcoeff0
    have hu0 := constantCoeff_ne_zero_of_mem_primeCompl u
    have ht0 := constantCoeff_ne_zero_of_mem_primeCompl t
    have hqi0 : MvPolynomial.constantCoeff (q i) = 0 :=
      mul_left_cancel₀ ht0 (mul_left_cancel₀ hu0 (by simpa [mul_zero] using hcoeff0))
    have hprod_ne : MvPolynomial.constantCoeff (∏ k ∈ Finset.univ.erase i, (s k).1) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => constantCoeff_ne_zero_of_mem_primeCompl (s k)
    have hpi0 : MvPolynomial.constantCoeff (p i) = 0 := by
      simp only [q, map_mul] at hqi0
      exact (mul_eq_zero.mp hqi0).resolve_right hprod_ne
    rw [← hr i, IsLocalRing.residue_eq_zero_iff, ← hs i]
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    have hpi_mem : p i ∈ m0 := RingHom.mem_ker.mpr hpi0
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem toR hpi_mem)
  let B : Basis (Fin 4) (ResidueField R) (CotangentSpace R) := Basis.mk hlin_ind hgen.ge
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

instance R_isRegularLocalRing : IsRegularLocalRing R where
  reg := by
    rw [finrank_cotangentSpace_R, ringKrullDim_R_eq_four]
    rfl

/-! ### Step 2: Regular sequence `rs = [x^2, y^2]` and `y_el = x*z + y*w` -/

noncomputable abbrev x0 : R0 := MvPolynomial.X 0
noncomputable abbrev y0 : R0 := MvPolynomial.X 1
noncomputable abbrev z0 : R0 := MvPolynomial.X 2
noncomputable abbrev w0 : R0 := MvPolynomial.X 3

noncomputable abbrev rs : List R := [toR (x0 ^ 2), toR (y0 ^ 2)]
noncomputable abbrev y_el : R := toR (x0 * z0 + y0 * w0)

private lemma mem_span_x0_sq_iff (f : R0) :
    f ∈ Ideal.span ({x0 ^ 2} : Set R0) ↔ ∀ d : Fin 4 →₀ ℕ, d 0 < 2 → MvPolynomial.coeff d f = 0 := by
  constructor
  · intro hf d hd
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨g, rfl⟩ := hf
    have hsq : x0 ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
      simp [x0, MvPolynomial.X, MvPolynomial.monomial_pow]
    rw [hsq, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · exfalso; have := hle 0; simp at this; omega
    · rfl
  · intro h
    rw [Ideal.mem_span_singleton]
    refine ⟨∑ d ∈ f.support, MvPolynomial.monomial (d - Finsupp.single 0 2) (MvPolynomial.coeff d f), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [MvPolynomial.as_sum f]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd2 : 2 ≤ d 0 := by
      by_contra hlt; push_neg at hlt
      exact (MvPolynomial.mem_support_iff.mp hd) (h d hlt)
    have hsq : x0 ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
      simp [x0, MvPolynomial.X, MvPolynomial.monomial_pow]
    rw [hsq, MvPolynomial.monomial_mul, one_mul]
    have hle : Finsupp.single (0 : Fin 4) 2 ≤ d := by
      intro j; simp only [Finsupp.single_apply]; split_ifs with hj
      · subst hj; exact hd2
      · exact Nat.zero_le _
    rw [add_tsub_cancel_of_le hle]

private lemma mem_span_x0_sq_of_mul_primeCompl {s : m0.primeCompl} {f : R0}
    (h : s.1 * f ∈ Ideal.span ({x0 ^ 2} : Set R0)) :
    f ∈ Ideal.span ({x0 ^ 2} : Set R0) := by
  rw [mem_span_x0_sq_iff] at h ⊢
  intro d hd
  generalize hdeg : (d 0 + d 1 + d 2 + d 3) = n
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    have hsf := h d hd
    rw [MvPolynomial.coeff_mul] at hsf
    have hsum : ∑ x ∈ Finset.antidiagonal d, MvPolynomial.coeff x.1 s.1 * MvPolynomial.coeff x.2 f =
        MvPolynomial.constantCoeff s.1 * MvPolynomial.coeff d f := by
      rw [Finset.sum_eq_single (0, d)]
      · dsimp only; rw [← MvPolynomial.constantCoeff_eq]
      · intro ⟨u, v⟩ huv hne
        rw [Finset.mem_antidiagonal] at huv
        have hu_ne : u ≠ 0 := by
          intro hu; subst hu; rw [zero_add] at huv
          have heq : ((0 : Fin 4 →₀ ℕ), v) = ((0 : Fin 4 →₀ ℕ), d) := Prod.ext rfl huv
          exact hne heq
        have hv0 : v 0 < 2 := by
          have := DFunLike.congr_fun huv 0; simp at this; omega
        have hv_lt : v 0 + v 1 + v 2 + v 3 < n := by
          have h0 := DFunLike.congr_fun huv 0
          have h1 := DFunLike.congr_fun huv 1
          have h2 := DFunLike.congr_fun huv 2
          have h3 := DFunLike.congr_fun huv 3
          simp only [Finsupp.add_apply] at h0 h1 h2 h3
          have hu_pos : u 0 + u 1 + u 2 + u 3 > 0 := by
            apply Classical.byContradiction; intro hle; push_neg at hle
            apply hu_ne; ext j; fin_cases j <;> simp <;> omega
          omega
        rw [ih _ hv_lt v hv0 rfl, mul_zero]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_antidiagonal.mpr (zero_add _)
    rw [hsum] at hsf
    exact (mul_eq_zero.mp hsf).resolve_left (constantCoeff_ne_zero_of_mem_primeCompl s)

private lemma rs_ofList_eq : Ideal.ofList rs = (Ideal.span ({x0 ^ 2, y0 ^ 2} : Set R0)).map toR := by
  rw [Ideal.ofList, Ideal.map_span]
  congr 1
  ext r
  simp [rs, eq_comm]

private lemma rs_isRegular : RingTheory.Sequence.IsRegular R rs := by
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨⟨fun i hi => ?_⟩, ?_⟩
  · simp only [rs, List.length_cons, List.length_nil] at hi
    interval_cases i
    · intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      change Submodule.Quotient.mk (toR (x0 ^ 2) • a) = Submodule.Quotient.mk (toR (x0 ^ 2) • b) at hab
      rw [Submodule.Quotient.eq, List.take_zero, Ideal.ofList_nil, Submodule.bot_smul,
          Submodule.mem_bot] at hab ⊢
      have hne : toR (x0 ^ 2) ≠ 0 := by
        intro h0
        obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m0.primeCompl R _).mp h0
        have h1 : s.1 ≠ 0 := fun h => constantCoeff_ne_zero_of_mem_primeCompl s (by simp [h])
        have h2 : x0 ^ 2 ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)
        exact mul_ne_zero h1 h2 hs
      have hmul : toR (x0 ^ 2) * (a - b) = 0 := by
        have : toR (x0 ^ 2) * a - toR (x0 ^ 2) * b = 0 := by
          simpa [smul_eq_mul] using hab
        linear_combination this
      exact (mul_eq_zero.mp hmul).resolve_left hne
    · intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      change Submodule.Quotient.mk (toR (y0 ^ 2) • a) = Submodule.Quotient.mk (toR (y0 ^ 2) • b) at hab
      rw [Submodule.Quotient.eq] at hab ⊢
      simp only [rs, List.take_succ_cons, List.take_zero, Ideal.ofList_singleton,
        smul_eq_mul, Ideal.mul_top] at hab ⊢
      change toR (y0 ^ 2) * a - toR (y0 ^ 2) * b ∈ Ideal.span ({toR (x0 ^ 2)} : Set R) at hab
      change a - b ∈ Ideal.span ({toR (x0 ^ 2)} : Set R)
      obtain ⟨f, s, hfs⟩ := IsLocalization.mk'_surjective m0.primeCompl (a - b)
      rw [← hfs]
      have hab' : toR (y0 ^ 2) * IsLocalization.mk' R f s ∈ Ideal.span ({toR (x0 ^ 2)} : Set R) := by
        rw [hfs]; convert hab using 1; ring
      have hmap_span : Ideal.span ({toR (x0 ^ 2)} : Set R) = (Ideal.span ({x0 ^ 2} : Set R0)).map toR := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [hmap_span] at hab' ⊢
      have h1 : toR (y0 ^ 2 * f) ∈ (Ideal.span ({x0 ^ 2} : Set R0)).map toR := by
        have : toR s.1 * (toR (y0 ^ 2) * IsLocalization.mk' R f s) = toR (y0 ^ 2 * f) := by
          rw [mul_left_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
              IsLocalization.mk'_mul_cancel_left, map_mul]
        rw [← this]
        exact Ideal.mul_mem_left _ _ hab'
      obtain ⟨⟨⟨w, hw⟩, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff m0.primeCompl R).mp h1
      have heq : toR (t.1 * (y0 ^ 2 * f)) = toR w := by rw [map_mul, mul_comm]; exact ht
      obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists m0.primeCompl R).mp heq
      have hmem0 : u.1 * (t.1 * (y0 ^ 2 * f)) ∈ Ideal.span ({x0 ^ 2} : Set R0) := by
        rw [hu]; exact Ideal.mul_mem_left _ _ hw
      have hmem1 : y0 ^ 2 * f ∈ Ideal.span ({x0 ^ 2} : Set R0) :=
        mem_span_x0_sq_of_mul_primeCompl (s := t) (mem_span_x0_sq_of_mul_primeCompl (s := u) hmem0)
      have hf_mem : f ∈ Ideal.span ({x0 ^ 2} : Set R0) := by
        rw [mem_span_x0_sq_iff] at hmem1 ⊢
        intro d hd
        have hshift := hmem1 (d + Finsupp.single 1 2) (by simp [hd])
        have hsq : y0 ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
          simp [y0, MvPolynomial.X, MvPolynomial.monomial_pow]
        rw [hsq, MvPolynomial.coeff_monomial_mul'] at hshift
        have hle : Finsupp.single (1 : Fin 4) 2 ≤ d + Finsupp.single 1 2 := le_add_left le_rfl
        simp only [hle, ↓reduceIte, add_tsub_cancel_right, one_mul] at hshift
        exact hshift
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem toR hf_mem)
  · intro htop
    have hle : Ideal.ofList rs ≤ maximalIdeal R := by
      rw [Ideal.ofList, Ideal.span_le]
      intro r hr
      simp only [Set.mem_setOf_eq, rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      rcases hr with rfl | rfl
      · exact Ideal.mem_map_of_mem toR (by simp [m0, x0])
      · exact Ideal.mem_map_of_mem toR (by simp [m0, y0])
    have h1 : (1 : R) ∈ maximalIdeal R := by
      have : (1 : R) ∈ Ideal.ofList rs • (⊤ : Submodule R R) := by rw [← htop]; trivial
      rw [smul_eq_mul, Ideal.mul_top] at this
      exact hle this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private lemma y_el_not_mem_rs : y_el ∉ Ideal.ofList rs := by
  intro hmem
  rw [rs_ofList_eq] at hmem
  obtain ⟨⟨⟨w, hw⟩, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff m0.primeCompl R).mp hmem
  have heq : toR (t.1 * (x0 * z0 + y0 * w0)) = toR w := by
    rw [map_mul, mul_comm]; exact ht
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists m0.primeCompl R).mp heq
  have hmem0 : (u.1 * t.1) * (x0 * z0 + y0 * w0) ∈ Ideal.span ({x0 ^ 2, y0 ^ 2} : Set R0) := by
    rw [mul_assoc, hu]; exact Ideal.mul_mem_left _ _ hw
  let d : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  have hrhs0 : ∀ f ∈ Ideal.span ({x0 ^ 2, y0 ^ 2} : Set R0), MvPolynomial.coeff d f = 0 := by
    intro f hf
    rw [Ideal.mem_span_pair] at hf
    obtain ⟨a, b, rfl⟩ := hf
    rw [MvPolynomial.coeff_add, mul_comm a, mul_comm b]
    have hx2 : x0 ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
      simp [x0, MvPolynomial.X, MvPolynomial.monomial_pow]
    have hy2 : y0 ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
      simp [y0, MvPolynomial.X, MvPolynomial.monomial_pow]
    rw [hx2, hy2, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    have h1 : ¬ Finsupp.single (0 : Fin 4) 2 ≤ d := fun h => by
      have := h 0; simp [d] at this
    have h2 : ¬ Finsupp.single (1 : Fin 4) 2 ≤ d := fun h => by
      have := h 1; simp [d] at this
    simp [h1, h2]
  have hc0 := hrhs0 _ hmem0
  have hlhs : MvPolynomial.coeff d ((u.1 * t.1) * (x0 * z0 + y0 * w0)) =
      MvPolynomial.constantCoeff (u.1 * t.1) := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (0, d)]
    · dsimp only; rw [← MvPolynomial.constantCoeff_eq]
      have hxz : MvPolynomial.coeff d (x0 * z0 + y0 * w0) = 1 := by
        rw [MvPolynomial.coeff_add]
        have h1 : x0 * z0 = MvPolynomial.monomial d (1 : ℚ) := by
          simp [x0, z0, d, MvPolynomial.X, MvPolynomial.monomial_mul]
        have h2 : y0 * w0 = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) (1 : ℚ) := by
          simp [y0, w0, MvPolynomial.X, MvPolynomial.monomial_mul]
        rw [h1, h2, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 ≠ d := by
          intro heq; have := DFunLike.congr_fun heq 0; simp [d] at this
        simp [hne]
      rw [hxz, mul_one]
    · intro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have h1 : x0 * z0 = MvPolynomial.monomial d (1 : ℚ) := by
        simp [x0, z0, d, MvPolynomial.X, MvPolynomial.monomial_mul]
      have h2 : y0 * w0 = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) (1 : ℚ) := by
        simp [y0, w0, MvPolynomial.X, MvPolynomial.monomial_mul]
      rw [h1, h2, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hb1 : b ≠ d := by
        intro hb; subst hb
        have ha : a = 0 := by
          ext j; have := DFunLike.congr_fun hab j; simp at this ⊢; omega
        subst ha; exact hne rfl
      have hb2 : b ≠ Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 := by
        intro hb; subst hb
        have := DFunLike.congr_fun hab 1; simp [d] at this
      simp [hb1.symm, hb2.symm]
    · intro hnot; exfalso; apply hnot; exact Finset.mem_antidiagonal.mpr (zero_add _)
  rw [hlhs, map_mul] at hc0
  exact mul_ne_zero (constantCoeff_ne_zero_of_mem_primeCompl u)
    (constantCoeff_ne_zero_of_mem_primeCompl t) hc0

/-! ### Step 3: Exact description of `J = ((x^2, y^2) : (x*z + y*w))` -/

noncomputable def J : Ideal R := Ideal.ofList rs / Ideal.span {y_el}
noncomputable def J0 : Ideal R0 := Ideal.span ({x0 ^ 2, y0 ^ 2, x0 * y0, z0 * x0 - w0 * y0} : Set R0)

private lemma J0_le_comap_J : J0.map toR ≤ J := by
  rw [Ideal.map_le_iff_le_comap, J0, Ideal.span_le]
  intro f hf
  change toR f ∈ Ideal.ofList rs / Ideal.span {y_el}
  rw [Submodule.mem_div_iff_forall_mul_mem]
  intro g hg
  rw [Ideal.mem_span_singleton] at hg
  obtain ⟨c, rfl⟩ := hg
  have hrs_eq : Ideal.ofList rs = Ideal.span ({toR (x0 ^ 2), toR (y0 ^ 2)} : Set R) := by
    rw [rs_ofList_eq, Ideal.map_span, Set.image_pair]
  rw [hrs_eq]
  have hmul : toR f * (y_el * c) = toR (f * (x0 * z0 + y0 * w0)) * c := by
    simp [y_el, map_mul, mul_assoc]
  rw [hmul]
  apply Ideal.mul_mem_right
  have h1_in : toR (x0 ^ 2) ∈ Ideal.span ({toR (x0 ^ 2), toR (y0 ^ 2)} : Set R) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h2_in : toR (y0 ^ 2) ∈ Ideal.span ({toR (x0 ^ 2), toR (y0 ^ 2)} : Set R) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · rw [map_mul]; exact Ideal.mul_mem_right _ _ h1_in
  · rw [map_mul]; exact Ideal.mul_mem_right _ _ h2_in
  · have : x0 * y0 * (x0 * z0 + y0 * w0) = x0 ^ 2 * (y0 * z0) + y0 ^ 2 * (x0 * w0) := by ring
    rw [this, map_add, map_mul toR (x0 ^ 2), map_mul toR (y0 ^ 2)]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1_in) (Ideal.mul_mem_right _ _ h2_in)
  · have : (z0 * x0 - w0 * y0) * (x0 * z0 + y0 * w0) = x0 ^ 2 * z0 ^ 2 + y0 ^ 2 * (-w0 ^ 2) := by ring
    rw [this, map_add, map_mul toR (x0 ^ 2), map_mul toR (y0 ^ 2)]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1_in) (Ideal.mul_mem_right _ _ h2_in)

private noncomputable def part00 (f : R0) : R0 :=
  ∑ d ∈ f.support.filter (fun d => d 0 = 0 ∧ d 1 = 0),
    MvPolynomial.monomial d (MvPolynomial.coeff d f)
private noncomputable def part10 (f : R0) : R0 :=
  ∑ d ∈ f.support.filter (fun d => d 0 = 1 ∧ d 1 = 0),
    MvPolynomial.monomial (d - Finsupp.single 0 1) (MvPolynomial.coeff d f)
private noncomputable def part01 (f : R0) : R0 :=
  ∑ d ∈ f.support.filter (fun d => d 0 = 0 ∧ d 1 = 1),
    MvPolynomial.monomial (d - Finsupp.single 1 1) (MvPolynomial.coeff d f)

private lemma coeff_part00 (f : R0) (d : Fin 4 →₀ ℕ) :
    MvPolynomial.coeff d (part00 f) =
      if d 0 = 0 ∧ d 1 = 0 then MvPolynomial.coeff d f else 0 := by
  simp only [part00, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases h : d 0 = 0 ∧ d 1 = 0
  · rw [if_pos h]
    by_cases hmem : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [hed]
      · intro hn; exact absurd (Finset.mem_filter.mpr ⟨hmem, h⟩) hn
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.not_mem_support_iff.mp hmem).symm
      · intro e he
        have hed : e ≠ d := fun h' => hmem (h' ▸ (Finset.mem_filter.mp he).1)
        simp [hed]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro e he
    have hed : e ≠ d := fun h' => h (h' ▸ (Finset.mem_filter.mp he).2)
    simp [hed]

private lemma coeff_part10 (f : R0) (d : Fin 4 →₀ ℕ) :
    MvPolynomial.coeff d (part10 f) =
      if d 0 = 0 ∧ d 1 = 0 then MvPolynomial.coeff (d + Finsupp.single 0 1) f else 0 := by
  simp only [part10, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases h : d 0 = 0 ∧ d 1 = 0
  · rw [if_pos h]
    let d' := d + Finsupp.single 0 1
    have hd'_sub : d' - Finsupp.single 0 1 = d := add_tsub_cancel_right d _
    have hd'_prop : d' 0 = 1 ∧ d' 1 = 0 := by simp [d', h.1, h.2]
    by_cases hmem : d' ∈ f.support
    · rw [Finset.sum_eq_single d']
      · simp [hd'_sub, d']
      · intro e he hed
        have hsub : e - Finsupp.single 0 1 ≠ d := by
          intro hEq; apply hed
          have he2 := (Finset.mem_filter.mp he).2
          ext j
          have hj := DFunLike.congr_fun hEq j
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, d', Finsupp.add_apply] at hj ⊢
          by_cases h0j : (0 : Fin 4) = j
          · subst h0j; simp at hj ⊢; omega
          · simp [h0j] at hj ⊢; exact hj
        simp [hsub]
      · intro hn; exact absurd (Finset.mem_filter.mpr ⟨hmem, hd'_prop⟩) hn
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.not_mem_support_iff.mp hmem).symm
      · intro e he
        have he2 := (Finset.mem_filter.mp he).2
        have hsub : e - Finsupp.single 0 1 ≠ d := by
          intro hEq; apply hmem
          convert (Finset.mem_filter.mp he).1
          ext j
          have hj := DFunLike.congr_fun hEq j
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, d', Finsupp.add_apply] at hj ⊢
          by_cases h0j : (0 : Fin 4) = j
          · subst h0j; simp at hj ⊢; omega
          · simp [h0j] at hj ⊢; exact hj.symm
        simp [hsub]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro e he
    have he2 := (Finset.mem_filter.mp he).2
    have hsub : e - Finsupp.single 0 1 ≠ d := by
      intro hEq; apply h
      have h0 := DFunLike.congr_fun hEq 0
      have h1 := DFunLike.congr_fun hEq 1
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h0 h1
      rcases he2 with ⟨he0, he1⟩
      exact ⟨by omega, by omega⟩
    simp [hsub]

private lemma coeff_part01 (f : R0) (d : Fin 4 →₀ ℕ) :
    MvPolynomial.coeff d (part01 f) =
      if d 0 = 0 ∧ d 1 = 0 then MvPolynomial.coeff (d + Finsupp.single 1 1) f else 0 := by
  simp only [part01, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases h : d 0 = 0 ∧ d 1 = 0
  · rw [if_pos h]
    let d' := d + Finsupp.single 1 1
    have hd'_sub : d' - Finsupp.single 1 1 = d := add_tsub_cancel_right d _
    have hd'_prop : d' 0 = 0 ∧ d' 1 = 1 := by simp [d', h.1, h.2]
    by_cases hmem : d' ∈ f.support
    · rw [Finset.sum_eq_single d']
      · simp [hd'_sub, d']
      · intro e he hed
        have hsub : e - Finsupp.single 1 1 ≠ d := by
          intro hEq; apply hed
          have he2 := (Finset.mem_filter.mp he).2
          ext j
          have hj := DFunLike.congr_fun hEq j
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, d', Finsupp.add_apply] at hj ⊢
          by_cases h1j : (1 : Fin 4) = j
          · subst h1j; simp at hj ⊢; omega
          · simp [h1j] at hj ⊢; exact hj
        simp [hsub]
      · intro hn; exact absurd (Finset.mem_filter.mpr ⟨hmem, hd'_prop⟩) hn
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.not_mem_support_iff.mp hmem).symm
      · intro e he
        have he2 := (Finset.mem_filter.mp he).2
        have hsub : e - Finsupp.single 1 1 ≠ d := by
          intro hEq; apply hmem
          convert (Finset.mem_filter.mp he).1
          ext j
          have hj := DFunLike.congr_fun hEq j
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, d', Finsupp.add_apply] at hj ⊢
          by_cases h1j : (1 : Fin 4) = j
          · subst h1j; simp at hj ⊢; omega
          · simp [h1j] at hj ⊢; exact hj.symm
        simp [hsub]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro e he
    have he2 := (Finset.mem_filter.mp he).2
    have hsub : e - Finsupp.single 1 1 ≠ d := by
      intro hEq; apply h
      have h0 := DFunLike.congr_fun hEq 0
      have h1 := DFunLike.congr_fun hEq 1
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h0 h1
      rcases he2 with ⟨he0, he1⟩
      exact ⟨by omega, by omega⟩
    simp [hsub]

private lemma coeff_mul_X_le (f : R0) (i : Fin 4) (d : Fin 4 →₀ ℕ) :
    MvPolynomial.coeff d (f * MvPolynomial.X i) =
      if Finsupp.single i 1 ≤ d then MvPolynomial.coeff (d - Finsupp.single i 1) f else 0 := by
  rw [MvPolynomial.coeff_mul_X']
  have hiff : i ∈ d.support ↔ Finsupp.single i 1 ≤ d := by
    rw [Finsupp.mem_support_iff]
    constructor
    · intro hi j
      simp only [Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · exact Nat.zero_le _
    · intro hle
      have := hle i; simp at this; omega
  simp [hiff]

private lemma sub_parts_mem_quad (f : R0) :
    f - (part00 f + part10 f * x0 + part01 f * y0) ∈
      Ideal.span ({x0 ^ 2, y0 ^ 2, x0 * y0} : Set R0) := by
  let g := f - (part00 f + part10 f * x0 + part01 f * y0)
  change g ∈ Ideal.span ({x0 ^ 2, y0 ^ 2, x0 * y0} : Set R0)
  rw [MvPolynomial.as_sum g]
  apply Ideal.sum_mem
  intro d hd
  have hne : MvPolynomial.coeff d g ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hcoeff_g : ∀ e : Fin 4 →₀ ℕ, e 0 + e 1 ≤ 1 → MvPolynomial.coeff e g = 0 := by
    intro e he
    have hcases : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by omega
    simp only [g, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, x0, y0, coeff_mul_X_le]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hnot0 : ¬ Finsupp.single (0 : Fin 4) 1 ≤ e := fun h => by
        have := h 0; simp [h0] at this
      have hnot1 : ¬ Finsupp.single (1 : Fin 4) 1 ≤ e := fun h => by
        have := h 1; simp [h1] at this
      rw [coeff_part00]; simp [h0, h1, hnot0, hnot1]
    · have hle0 : Finsupp.single (0 : Fin 4) 1 ≤ e := by
        intro j; simp only [Finsupp.single_apply]; split_ifs with hj
        · subst hj; omega
        · exact Nat.zero_le _
      have hnot1 : ¬ Finsupp.single (1 : Fin 4) 1 ≤ e := fun h => by
        have := h 1; simp [h1] at this
      have hsub : e - Finsupp.single 0 1 + Finsupp.single 0 1 = e := tsub_add_cancel_of_le hle0
      rw [coeff_part00, if_neg (by omega), if_pos hle0, if_neg hnot1, coeff_part10]
      simp [h0, h1, hsub]
    · have hnot0 : ¬ Finsupp.single (0 : Fin 4) 1 ≤ e := fun h => by
        have := h 0; simp [h0] at this
      have hle1 : Finsupp.single (1 : Fin 4) 1 ≤ e := by
        intro j; simp only [Finsupp.single_apply]; split_ifs with hj
        · subst hj; omega
        · exact Nat.zero_le _
      have hsub : e - Finsupp.single 1 1 + Finsupp.single 1 1 = e := tsub_add_cancel_of_le hle1
      rw [coeff_part00, if_neg (by omega), if_neg hnot0, if_pos hle1, coeff_part01]
      simp [h0, h1, hsub]
  have hd_ge : 2 ≤ d 0 + d 1 := by
    by_contra hlt; exact hne (hcoeff_g d (by omega))
  have hcases : 2 ≤ d 0 ∨ 2 ≤ d 1 ∨ (1 ≤ d 0 ∧ 1 ≤ d 1) := by omega
  rcases hcases with h20 | h21 | ⟨h10, h11⟩
  · have hle : Finsupp.single (0 : Fin 4) 2 ≤ d := by
      intro j; simp only [Finsupp.single_apply]; split_ifs with hj
      · subst hj; exact h20
      · exact Nat.zero_le _
    rw [show MvPolynomial.monomial d (MvPolynomial.coeff d g) =
        x0 ^ 2 * MvPolynomial.monomial (d - Finsupp.single 0 2) (MvPolynomial.coeff d g) by
      rw [show x0 ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) by
        simp [x0, MvPolynomial.X, MvPolynomial.monomial_pow]]
      rw [MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le hle]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · have hle : Finsupp.single (1 : Fin 4) 2 ≤ d := by
      intro j; simp only [Finsupp.single_apply]; split_ifs with hj
      · subst hj; exact h21
      · exact Nat.zero_le _
    rw [show MvPolynomial.monomial d (MvPolynomial.coeff d g) =
        y0 ^ 2 * MvPolynomial.monomial (d - Finsupp.single 1 2) (MvPolynomial.coeff d g) by
      rw [show y0 ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) by
        simp [y0, MvPolynomial.X, MvPolynomial.monomial_pow]]
      rw [MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le hle]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · let e := Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1
    have hle : e ≤ d := by
      intro j; simp only [e, Finsupp.add_apply, Finsupp.single_apply]
      fin_cases j <;> simp <;> omega
    rw [show MvPolynomial.monomial d (MvPolynomial.coeff d g) =
        (x0 * y0) * MvPolynomial.monomial (d - e) (MvPolynomial.coeff d g) by
      rw [show x0 * y0 = MvPolynomial.monomial e (1 : ℚ) by
        simp [x0, y0, e, MvPolynomial.X, MvPolynomial.monomial_mul]]
      rw [MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le hle]]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

private lemma parts_of_mul_y_mem {f : R0}
    (hmul_mem : f * (x0 * z0 + y0 * w0) ∈ Ideal.span ({x0 ^ 2, y0 ^ 2} : Set R0)) :
    part00 f = 0 ∧ part10 f * w0 + part01 f * z0 = 0 := by
  have hzero : ∀ d : Fin 4 →₀ ℕ, d 0 < 2 → d 1 < 2 →
      MvPolynomial.coeff d (f * (x0 * z0 + y0 * w0)) = 0 := by
    intro d hd0 hd1
    rw [Ideal.mem_span_pair] at hmul_mem
    obtain ⟨a, b, hab⟩ := hmul_mem
    rw [← hab, MvPolynomial.coeff_add, mul_comm a, mul_comm b]
    have hx2 : x0 ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
      simp [x0, MvPolynomial.X, MvPolynomial.monomial_pow]
    have hy2 : y0 ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
      simp [y0, MvPolynomial.X, MvPolynomial.monomial_pow]
    rw [hx2, hy2, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    have h1 : ¬ Finsupp.single (0 : Fin 4) 2 ≤ d := fun h => by have := h 0; simp at this; omega
    have h2 : ¬ Finsupp.single (1 : Fin 4) 2 ≤ d := fun h => by have := h 1; simp at this; omega
    simp [h1, h2]
  constructor
  · ext d
    rw [coeff_part00, MvPolynomial.coeff_zero]
    split_ifs with hd
    · have h1 := hzero (d + Finsupp.single 0 1 + Finsupp.single 2 1)
        (by simp [hd.1]) (by simp [hd.2])
      rw [mul_add, MvPolynomial.coeff_add] at h1
      have h_yz : MvPolynomial.coeff (d + Finsupp.single 0 1 + Finsupp.single 2 1) (f * (y0 * w0)) = 0 := by
        rw [show y0 * w0 = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) (1 : ℚ) by
          simp [y0, w0, MvPolynomial.X, MvPolynomial.monomial_mul]]
        rw [mul_comm, MvPolynomial.coeff_monomial_mul']
        have : ¬ Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 ≤
            d + Finsupp.single 0 1 + Finsupp.single 2 1 := fun h => by
          have := h 1; simp [hd.2] at this
        simp [this]
      have h_xz : MvPolynomial.coeff (d + Finsupp.single 0 1 + Finsupp.single 2 1) (f * (x0 * z0)) =
          MvPolynomial.coeff d f := by
        rw [show x0 * z0 = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (1 : ℚ) by
          simp [x0, z0, MvPolynomial.X, MvPolynomial.monomial_mul]]
        rw [mul_comm, MvPolynomial.coeff_monomial_mul']
        have hle : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ≤
            d + Finsupp.single 0 1 + Finsupp.single 2 1 := by
          rw [add_assoc]; exact le_add_left le_rfl
        rw [if_pos hle, add_assoc, add_tsub_cancel_right, one_mul]
      rw [h_xz, h_yz, add_zero] at h1
      exact h1
    · rfl
  · ext d
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, w0, z0,
        coeff_mul_X_le, coeff_mul_X_le]
    by_cases hd : d 0 = 0 ∧ d 1 = 0
    · have h1 := hzero (d + Finsupp.single 0 1 + Finsupp.single 1 1)
        (by simp [hd.1]) (by simp [hd.2])
      rw [mul_add, MvPolynomial.coeff_add] at h1
      have h_xz : MvPolynomial.coeff (d + Finsupp.single 0 1 + Finsupp.single 1 1) (f * (x0 * z0)) =
          if Finsupp.single (2 : Fin 4) 1 ≤ d then
            MvPolynomial.coeff (d - Finsupp.single 2 1) (part01 f) else 0 := by
        rw [show x0 * z0 = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (1 : ℚ) by
          simp [x0, z0, MvPolynomial.X, MvPolynomial.monomial_mul]]
        rw [mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
        by_cases h2 : Finsupp.single (2 : Fin 4) 1 ≤ d
        · have hle : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ≤
              d + Finsupp.single 0 1 + Finsupp.single 1 1 := by
            intro j; have := h2 j; simp only [Finsupp.add_apply, Finsupp.single_apply] at this ⊢
            fin_cases j <;> (simp at this ⊢; try omega)
          rw [if_pos hle, if_pos h2, coeff_part01, if_pos (by simp [hd.1, hd.2])]
          congr 1; ext j
          have := h2 j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
          fin_cases j <;> simp at this ⊢
        · have hnot : ¬ Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ≤
              d + Finsupp.single 0 1 + Finsupp.single 1 1 := by
            intro hle; apply h2; intro j
            have := hle j; simp only [Finsupp.add_apply, Finsupp.single_apply] at this ⊢
            fin_cases j <;> (simp at this ⊢; try omega)
          rw [if_neg hnot, if_neg h2]
      have h_yw : MvPolynomial.coeff (d + Finsupp.single 0 1 + Finsupp.single 1 1) (f * (y0 * w0)) =
          if Finsupp.single (3 : Fin 4) 1 ≤ d then
            MvPolynomial.coeff (d - Finsupp.single 3 1) (part10 f) else 0 := by
        rw [show y0 * w0 = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) (1 : ℚ) by
          simp [y0, w0, MvPolynomial.X, MvPolynomial.monomial_mul]]
        rw [mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
        by_cases h3 : Finsupp.single (3 : Fin 4) 1 ≤ d
        · have hle : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 ≤
              d + Finsupp.single 0 1 + Finsupp.single 1 1 := by
            intro j; have := h3 j; simp only [Finsupp.add_apply, Finsupp.single_apply] at this ⊢
            fin_cases j <;> (simp at this ⊢; try omega)
          rw [if_pos hle, if_pos h3, coeff_part10, if_pos (by simp [hd.1, hd.2])]
          congr 1; ext j
          have := h3 j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
          fin_cases j <;> simp at this ⊢
        · have hnot : ¬ Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 ≤
              d + Finsupp.single 0 1 + Finsupp.single 1 1 := by
            intro hle; apply h3; intro j
            have := hle j; simp only [Finsupp.add_apply, Finsupp.single_apply] at this ⊢
            fin_cases j <;> (simp at this ⊢; try omega)
          rw [if_neg hnot, if_neg h3]
      rw [h_xz, h_yw] at h1
      linarith
    · have hc10 : (if Finsupp.single (3 : Fin 4) 1 ≤ d then
          MvPolynomial.coeff (d - Finsupp.single 3 1) (part10 f) else 0) = 0 := by
        split_ifs with h3
        · rw [coeff_part10, if_neg]; simp [hd]
        · rfl
      have hc01 : (if Finsupp.single (2 : Fin 4) 1 ≤ d then
          MvPolynomial.coeff (d - Finsupp.single 2 1) (part01 f) else 0) = 0 := by
        split_ifs with h2
        · rw [coeff_part01, if_neg]; simp [hd]
        · rfl
      rw [hc10, hc01, add_zero]

private lemma mem_J0_iff_parts (f : R0) :
    f ∈ J0 ↔ part00 f = 0 ∧ part10 f * w0 + part01 f * z0 = 0 := by
  constructor
  · intro hf
    apply parts_of_mul_y_mem
    refine Submodule.span_induction (fun g hg => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [add_mul]; exact Ideal.add_mem _ ha hb)
      (fun c a _ ha => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ ha) hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · rw [show x0 * y0 * (x0 * z0 + y0 * w0) = x0 ^ 2 * (y0 * z0) + y0 ^ 2 * (x0 * w0) by ring]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [show (z0 * x0 - w0 * y0) * (x0 * z0 + y0 * w0) =
          x0 ^ 2 * z0 ^ 2 + y0 ^ 2 * (-w0 ^ 2) by ring]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rintro ⟨h00, hrel⟩
    have hrem := sub_parts_mem_quad f
    have hquad_le : Ideal.span ({x0 ^ 2, y0 ^ 2, x0 * y0} : Set R0) ≤ J0 := by
      rw [J0]; apply Ideal.span_mono; intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto
    let h : R0 := ∑ d ∈ (part10 f).support,
      MvPolynomial.monomial (d - Finsupp.single 2 1) (MvPolynomial.coeff d (part10 f))
    have h10_eq : part10 f = h * z0 := by
      ext d
      rw [z0, coeff_mul_X_le]
      by_cases h2 : Finsupp.single (2 : Fin 4) 1 ≤ d
      · rw [if_pos h2]
        simp only [h, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hmem : d ∈ (part10 f).support
        · rw [Finset.sum_eq_single d]
          · simp
          · intro e he hed
            have he2 : 1 ≤ e 2 := by
              have hc := congr_arg (MvPolynomial.coeff (e + Finsupp.single 3 1)) hrel
              rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, w0, z0,
                  coeff_mul_X_le, coeff_mul_X_le] at hc
              have hle3 : Finsupp.single (3 : Fin 4) 1 ≤ e + Finsupp.single 3 1 := le_add_left le_rfl
              rw [if_pos hle3, add_tsub_cancel_right] at hc
              by_contra hlt; push_neg at hlt
              have hnot2 : ¬ Finsupp.single (2 : Fin 4) 1 ≤ e + Finsupp.single 3 1 := fun h => by
                have := h 2; simp at this; omega
              rw [if_neg hnot2, add_zero] at hc
              exact (MvPolynomial.mem_support_iff.mp he) hc
            have hsub : e - Finsupp.single 2 1 ≠ d - Finsupp.single 2 1 := by
              intro hEq; apply hed
              ext j
              have hj := DFunLike.congr_fun hEq j
              have hd2 := h2 j
              simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj hd2 ⊢
              by_cases h2j : (2 : Fin 4) = j
              · subst h2j; simp at hj hd2 ⊢; omega
              · simp [h2j] at hj; exact hj
            simp [hsub]
          · intro hn; exact absurd hmem hn
        · rw [Finset.sum_eq_zero]
          · exact MvPolynomial.not_mem_support_iff.mp hmem
          · intro e he
            have he2 : 1 ≤ e 2 := by
              have hc := congr_arg (MvPolynomial.coeff (e + Finsupp.single 3 1)) hrel
              rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, w0, z0,
                  coeff_mul_X_le, coeff_mul_X_le] at hc
              have hle3 : Finsupp.single (3 : Fin 4) 1 ≤ e + Finsupp.single 3 1 := le_add_left le_rfl
              rw [if_pos hle3, add_tsub_cancel_right] at hc
              by_contra hlt; push_neg at hlt
              have hnot2 : ¬ Finsupp.single (2 : Fin 4) 1 ≤ e + Finsupp.single 3 1 := fun h => by
                have := h 2; simp at this; omega
              rw [if_neg hnot2, add_zero] at hc
              exact (MvPolynomial.mem_support_iff.mp he) hc
            have hsub : e - Finsupp.single 2 1 ≠ d - Finsupp.single 2 1 := by
              intro hEq; apply hmem
              convert he
              ext j
              have hj := DFunLike.congr_fun hEq j
              have hd2 := h2 j
              simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj hd2 ⊢
              by_cases h2j : (2 : Fin 4) = j
              · subst h2j; simp at hj hd2 ⊢; omega
              · simp [h2j] at hj; exact hj.symm
            simp [hsub]
      · rw [if_neg h2]
        have hc := congr_arg (MvPolynomial.coeff (d + Finsupp.single 3 1)) hrel
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, w0, z0,
            coeff_mul_X_le, coeff_mul_X_le] at hc
        have hle3 : Finsupp.single (3 : Fin 4) 1 ≤ d + Finsupp.single 3 1 := le_add_left le_rfl
        have hnot2 : ¬ Finsupp.single (2 : Fin 4) 1 ≤ d + Finsupp.single 3 1 := by
          intro hle; apply h2; intro j
          have := hle j; simp only [Finsupp.add_apply, Finsupp.single_apply] at this ⊢
          fin_cases j <;> (simp at this ⊢; try omega)
        rw [if_pos hle3, add_tsub_cancel_right, if_neg hnot2, add_zero] at hc
        exact hc
    have h01_eq : part01 f = -h * w0 := by
      have hz_ne : z0 ≠ 0 := MvPolynomial.X_ne_zero 2
      have hmul : (part01 f + h * w0) * z0 = 0 := by
        calc (part01 f + h * w0) * z0 = (h * z0) * w0 + part01 f * z0 := by ring
          _ = part10 f * w0 + part01 f * z0 := by rw [h10_eq]
          _ = 0 := hrel
      have hsum0 := (mul_eq_zero.mp hmul).resolve_right hz_ne
      linear_combination hsum0
    have hlin_mem : part10 f * x0 + part01 f * y0 ∈ J0 := by
      rw [h10_eq, h01_eq,
          show h * z0 * x0 + -h * w0 * y0 = h * (z0 * x0 - w0 * y0) by ring]
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ rfl))))
    have hsub : f = (f - (part00 f + part10 f * x0 + part01 f * y0)) +
        (part10 f * x0 + part01 f * y0) := by rw [h00, zero_add]; ring
    rw [hsub]
    exact Ideal.add_mem _ (hquad_le hrem) hlin_mem

private lemma J_eq_map_J0 : J = J0.map toR := by
  apply le_antisymm _ J0_le_comap_J
  intro r hr
  obtain ⟨f, s, rfl⟩ := IsLocalization.mk'_surjective m0.primeCompl r
  change IsLocalization.mk' R f s ∈ Ideal.ofList rs / Ideal.span {y_el} at hr
  rw [Submodule.mem_div_iff_forall_mul_mem] at hr
  have h1 := hr y_el (Ideal.subset_span rfl)
  rw [rs_ofList_eq] at h1
  have h2 : toR (f * (x0 * z0 + y0 * w0)) ∈ (Ideal.span ({x0 ^ 2, y0 ^ 2} : Set R0)).map toR := by
    have : toR s.1 * (IsLocalization.mk' R f s * y_el) = toR (f * (x0 * z0 + y0 * w0)) := by
      rw [← mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
          IsLocalization.mk'_mul_cancel_left, y_el, map_mul]
    rw [← this]
    exact Ideal.mul_mem_left _ _ h1
  obtain ⟨⟨⟨w, hw⟩, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff m0.primeCompl R).mp h2
  have heq : toR (t.1 * (f * (x0 * z0 + y0 * w0))) = toR w := by
    rw [map_mul, mul_comm]; exact ht
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists m0.primeCompl R).mp heq
  have hmem0 : ((u.1 * t.1) * f) * (x0 * z0 + y0 * w0) ∈ Ideal.span ({x0 ^ 2, y0 ^ 2} : Set R0) := by
    rw [mul_assoc, mul_assoc, hu]; exact Ideal.mul_mem_left _ _ hw
  let f' := (u.1 * t.1) * f
  have hf'_mem : f' ∈ J0 := (mem_J0_iff_parts f').mpr (parts_of_mul_y_mem hmem0)
  let ut : m0.primeCompl := u * t
  have hmk_eq : IsLocalization.mk' R f s = IsLocalization.mk' R f' (ut * s) := by
    rw [IsLocalization.mk'_eq_iff_eq]
    simp [f', ut, map_mul]; ring
  rw [hmk_eq, IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem toR hf'_mem)

/-! ### Step 4: `A = R ⧸ J`, `z` is regular on `A`, and `Bconc = S × S × ℚ` -/

abbrev A : Type := R ⧸ J

private lemma J_ne_top : J ≠ ⊤ := by
  intro htop
  have h1 : (1 : R) ∈ J := htop ▸ Submodule.mem_top
  change (1 : R) ∈ Ideal.ofList rs / Ideal.span {y_el} at h1
  rw [Submodule.mem_div_iff_forall_mul_mem] at h1
  have := h1 y_el (Ideal.subset_span rfl)
  rw [one_mul] at this
  exact y_el_not_mem_rs this

instance A_nontrivial : Nontrivial A := Ideal.Quotient.nontrivial J_ne_top

instance A_isLocalRing : IsLocalRing A := by
  have hJ_le : J ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal J_ne_top
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb => ?_
  obtain ⟨r1, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨r2, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hr1 : r1 ∈ maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal]; intro hu; exact ha (hu.map (Ideal.Quotient.mk J))
  have hr2 : r2 ∈ maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal]; intro hu; exact hb (hu.map (Ideal.Quotient.mk J))
  intro hu
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  obtain ⟨r3, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hmem : (r1 + r2) * r3 - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, RingHom.map_mul, RingHom.map_add,
        RingHom.map_one, hc, sub_self]
  have h1 : (1 : R) ∈ maximalIdeal R := by
    have hsum := Ideal.sub_mem (maximalIdeal R)
      (Ideal.mul_mem_right r3 _ (Ideal.add_mem _ hr1 hr2)) (hJ_le hmem)
    simpa only [sub_sub_cancel] using hsum
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

noncomputable abbrev zA : A := Ideal.Quotient.mk J (toR z0)

private lemma zA_regular : ∀ a : A, zA * a = 0 → a = 0 := by
  intro a ha
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨f, s, rfl⟩ := IsLocalization.mk'_surjective m0.primeCompl r
  change Ideal.Quotient.mk J (toR z0) * Ideal.Quotient.mk J (IsLocalization.mk' R f s) = 0 at ha
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, J_eq_map_J0] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, J_eq_map_J0]
  have h1 : toR (z0 * f) ∈ J0.map toR := by
    have : toR s.1 * (toR z0 * IsLocalization.mk' R f s) = toR (z0 * f) := by
      rw [mul_left_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
          IsLocalization.mk'_mul_cancel_left, map_mul]
    rw [← this]
    exact Ideal.mul_mem_left _ _ ha
  obtain ⟨⟨⟨w, hw⟩, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff m0.primeCompl R).mp h1
  have heq : toR (t.1 * (z0 * f)) = toR w := by rw [map_mul, mul_comm]; exact ht
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists m0.primeCompl R).mp heq
  have hmem0 : z0 * ((u.1 * t.1) * f) ∈ J0 := by
    rw [show z0 * ((u.1 * t.1) * f) = u.1 * (t.1 * (z0 * f)) by ring, hu]
    exact Ideal.mul_mem_left _ _ hw
  let f' := (u.1 * t.1) * f
  have hparts_z : part00 (z0 * f') = z0 * part00 f' ∧
      part10 (z0 * f') = z0 * part10 f' ∧ part01 (z0 * f') = z0 * part01 f' := by
    refine ⟨?_, ?_, ?_⟩
    · ext d
      rw [coeff_part00, mul_comm z0 (part00 f'), mul_comm z0 f', z0, coeff_mul_X_le, coeff_mul_X_le]
      by_cases h2 : Finsupp.single (2 : Fin 4) 1 ≤ d
      · rw [if_pos h2, if_pos h2, coeff_part00]
        have h01 : (d - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 0 = d 0 ∧
            (d - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 1 = d 1 := by simp
        simp only [h01]
      · rw [if_neg h2, if_neg h2]; simp
    · ext d
      rw [coeff_part10, mul_comm z0 (part10 f'), mul_comm z0 f', z0, coeff_mul_X_le, coeff_mul_X_le]
      by_cases h2 : Finsupp.single (2 : Fin 4) 1 ≤ d
      · rw [if_pos h2, coeff_part10]
        have h01 : (d - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 0 = d 0 ∧
            (d - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 1 = d 1 := by simp
        simp only [h01]
        by_cases hd : d 0 = 0 ∧ d 1 = 0
        · rw [if_pos hd, if_pos hd]
          have h2' : Finsupp.single (2 : Fin 4) 1 ≤ d + Finsupp.single 0 1 := h2.trans le_self_add
          rw [if_pos h2']
          congr 1; ext j; have := h2 j
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
          fin_cases j <;> (simp at this ⊢; try omega)
        · rw [if_neg hd, if_neg hd]
      · rw [if_neg h2]
        by_cases hd : d 0 = 0 ∧ d 1 = 0
        · rw [if_pos hd]
          have hnot : ¬ Finsupp.single (2 : Fin 4) 1 ≤ d + Finsupp.single 0 1 := by
            intro hle; apply h2; intro j
            have := hle j; simp only [Finsupp.add_apply, Finsupp.single_apply] at this ⊢
            fin_cases j <;> (simp at this ⊢; try omega)
          rw [if_neg hnot]
        · rw [if_neg hd]
    · ext d
      rw [coeff_part01, mul_comm z0 (part01 f'), mul_comm z0 f', z0, coeff_mul_X_le, coeff_mul_X_le]
      by_cases h2 : Finsupp.single (2 : Fin 4) 1 ≤ d
      · rw [if_pos h2, coeff_part01]
        have h01 : (d - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 0 = d 0 ∧
            (d - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 1 = d 1 := by simp
        simp only [h01]
        by_cases hd : d 0 = 0 ∧ d 1 = 0
        · rw [if_pos hd, if_pos hd]
          have h2' : Finsupp.single (2 : Fin 4) 1 ≤ d + Finsupp.single 1 1 := h2.trans le_self_add
          rw [if_pos h2']
          congr 1; ext j; have := h2 j
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
          fin_cases j <;> (simp at this ⊢; try omega)
        · rw [if_neg hd, if_neg hd]
      · rw [if_neg h2]
        by_cases hd : d 0 = 0 ∧ d 1 = 0
        · rw [if_pos hd]
          have hnot : ¬ Finsupp.single (2 : Fin 4) 1 ≤ d + Finsupp.single 1 1 := by
            intro hle; apply h2; intro j
            have := hle j; simp only [Finsupp.add_apply, Finsupp.single_apply] at this ⊢
            fin_cases j <;> (simp at this ⊢; try omega)
          rw [if_neg hnot]
        · rw [if_neg hd]
  have hf'_mem : f' ∈ J0 := by
    rw [mem_J0_iff_parts] at hmem0 ⊢
    rcases hmem0 with ⟨h00, hrel⟩
    rw [hparts_z.1] at h00
    rw [hparts_z.2.1, hparts_z.2.2] at hrel
    have hz_ne : z0 ≠ 0 := MvPolynomial.X_ne_zero 2
    refine ⟨(mul_eq_zero.mp h00).resolve_left hz_ne, ?_⟩
    have : z0 * (part10 f' * w0 + part01 f' * z0) = 0 := by linear_combination hrel
    exact (mul_eq_zero.mp this).resolve_left hz_ne
  let ut : m0.primeCompl := u * t
  have hmk_eq : IsLocalization.mk' R f s = IsLocalization.mk' R f' (ut * s) := by
    rw [IsLocalization.mk'_eq_iff_eq]
    simp [f', ut, map_mul]; ring
  rw [hmk_eq, IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem toR hf'_mem)

/-! Concrete ring `Bconc = S × S × ℚ` where `S = ℚ[w]_{(w)}`. -/

abbrev S0 : Type := Polynomial ℚ
noncomputable abbrev mw : Ideal S0 := RingHom.ker (Polynomial.evalRingHom (0 : ℚ))
instance mw_isMaximal : mw.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun q => ⟨Polynomial.C q, by simp⟩)
instance mw_isPrime : mw.IsPrime := mw_isMaximal.isPrime
abbrev S : Type := Localization.AtPrime mw
noncomputable abbrev evalS : S →+* ℚ :=
  IsLocalization.lift (M := mw.primeCompl) (g := Polynomial.evalRingHom (0 : ℚ))
    (fun ⟨s, hs⟩ => IsUnit.mk0 _ (by intro h; exact hs (RingHom.mem_ker.mpr h)))

structure Bconc : Type where
  a : S
  b : S
  c : ℚ

@[ext]
private lemma Bconc.ext {u v : Bconc} (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) :
    u = v := by cases u; cases v; congr

noncomputable instance : CommRing Bconc where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c⟩
  neg u := ⟨-u.a, -u.b, -u.c⟩
  sub u v := ⟨u.a - v.a, u.b - v.b, u.c - v.c⟩
  mul u v := ⟨u.a * v.a, u.a * v.b + u.b * v.a, evalS u.a * v.c + u.c * evalS v.a⟩
  nsmul n u := ⟨n • u.a, n • u.b, n • u.c⟩
  zsmul n u := ⟨n • u.a, n • u.b, n • u.c⟩
  add_assoc u v w := by
    apply Bconc.ext
    · change (u.a + v.a) + w.a = u.a + (v.a + w.a); ring
    · change (u.b + v.b) + w.b = u.b + (v.b + w.b); ring
    · change (u.c + v.c) + w.c = u.c + (v.c + w.c); ring
  zero_add u := by
    apply Bconc.ext
    · change 0 + u.a = u.a; ring
    · change 0 + u.b = u.b; ring
    · change 0 + u.c = u.c; ring
  add_zero u := by
    apply Bconc.ext
    · change u.a + 0 = u.a; ring
    · change u.b + 0 = u.b; ring
    · change u.c + 0 = u.c; ring
  add_comm u v := by
    apply Bconc.ext
    · change u.a + v.a = v.a + u.a; ring
    · change u.b + v.b = v.b + u.b; ring
    · change u.c + v.c = v.c + u.c; ring
  neg_add_cancel u := by
    apply Bconc.ext
    · change -u.a + u.a = 0; ring
    · change -u.b + u.b = 0; ring
    · change -u.c + u.c = 0; ring
  sub_eq_add_neg u v := by
    apply Bconc.ext
    · change u.a - v.a = u.a + -v.a; ring
    · change u.b - v.b = u.b + -v.b; ring
    · change u.c - v.c = u.c + -v.c; ring
  mul_assoc u v w := by
    apply Bconc.ext
    · change (u.a * v.a) * w.a = u.a * (v.a * w.a); ring
    · change (u.a * v.a) * w.b + (u.a * v.b + u.b * v.a) * w.a =
          u.a * (v.a * w.b + v.b * w.a) + u.b * (v.a * w.a); ring
    · change evalS (u.a * v.a) * w.c + (evalS u.a * v.c + u.c * evalS v.a) * evalS w.a =
          evalS u.a * (evalS v.a * w.c + v.c * evalS w.a) + u.c * evalS (v.a * w.a)
      rw [map_mul, map_mul]; ring
  one_mul u := by
    apply Bconc.ext
    · change 1 * u.a = u.a; ring
    · change 1 * u.b + 0 * u.a = u.b; ring
    · change evalS 1 * u.c + 0 * evalS u.a = u.c; rw [map_one]; ring
  mul_one u := by
    apply Bconc.ext
    · change u.a * 1 = u.a; ring
    · change u.a * 0 + u.b * 1 = u.b; ring
    · change evalS u.a * 0 + u.c * evalS 1 = u.c; rw [map_one]; ring
  mul_comm u v := by
    apply Bconc.ext
    · change u.a * v.a = v.a * u.a; ring
    · change u.a * v.b + u.b * v.a = v.a * u.b + v.b * u.a; ring
    · change evalS u.a * v.c + u.c * evalS v.a = evalS v.a * u.c + v.c * evalS u.a; ring
  left_distrib u v w := by
    apply Bconc.ext
    · change u.a * (v.a + w.a) = u.a * v.a + u.a * w.a; ring
    · change u.a * (v.b + w.b) + u.b * (v.a + w.a) =
          (u.a * v.b + u.b * v.a) + (u.a * w.b + u.b * w.a); ring
    · change evalS u.a * (v.c + w.c) + u.c * evalS (v.a + w.a) =
          (evalS u.a * v.c + u.c * evalS v.a) + (evalS u.a * w.c + u.c * evalS w.a)
      rw [map_add]; ring
  right_distrib u v w := by
    apply Bconc.ext
    · change (u.a + v.a) * w.a = u.a * w.a + v.a * w.a; ring
    · change (u.a + v.a) * w.b + (u.b + v.b) * w.a =
          (u.a * w.b + u.b * w.a) + (v.a * w.b + v.b * w.a); ring
    · change evalS (u.a + v.a) * w.c + (u.c + v.c) * evalS w.a =
          (evalS u.a * w.c + u.c * evalS w.a) + (evalS v.a * w.c + v.c * evalS w.a)
      rw [map_add]; ring
  zero_mul u := by
    apply Bconc.ext
    · change 0 * u.a = 0; ring
    · change 0 * u.b + 0 * u.a = 0; ring
    · change evalS 0 * u.c + 0 * evalS u.a = 0; rw [map_zero]; ring
  mul_zero u := by
    apply Bconc.ext
    · change u.a * 0 = 0; ring
    · change u.a * 0 + u.b * 0 = 0; ring
    · change evalS u.a * 0 + u.c * evalS 0 = 0; rw [map_zero]; ring
  nsmul_zero u := by
    apply Bconc.ext
    · change (0 : ℕ) • u.a = 0; simp
    · change (0 : ℕ) • u.b = 0; simp
    · change (0 : ℕ) • u.c = 0; simp
  nsmul_succ n u := by
    apply Bconc.ext
    · change (n + 1) • u.a = n • u.a + u.a; exact succ_nsmul _ _
    · change (n + 1) • u.b = n • u.b + u.b; exact succ_nsmul _ _
    · change (n + 1) • u.c = n • u.c + u.c; exact succ_nsmul _ _
  zsmul_zero' u := by
    apply Bconc.ext
    · change (0 : ℤ) • u.a = 0; simp
    · change (0 : ℤ) • u.b = 0; simp
    · change (0 : ℤ) • u.c = 0; simp
  zsmul_succ' n u := by
    apply Bconc.ext
    · change (Int.ofNat n.succ) • u.a = (Int.ofNat n) • u.a + u.a; simp [add_zsmul]; ring
    · change (Int.ofNat n.succ) • u.b = (Int.ofNat n) • u.b + u.b; simp [add_zsmul]; ring
    · change (Int.ofNat n.succ) • u.c = (Int.ofNat n) • u.c + u.c; simp [add_zsmul]; ring
  zsmul_neg' n u := by
    apply Bconc.ext
    · change (Int.negSucc n) • u.a = -((n.succ : ℤ) • u.a); simp [negSucc_zsmul]; ring
    · change (Int.negSucc n) • u.b = -((n.succ : ℤ) • u.b); simp [negSucc_zsmul]; ring
    · change (Int.negSucc n) • u.c = -((n.succ : ℤ) • u.c); simp [negSucc_zsmul]; ring

@[simp] private lemma Bconc.add_a (u v : Bconc) : (u + v).a = u.a + v.a := rfl
@[simp] private lemma Bconc.add_b (u v : Bconc) : (u + v).b = u.b + v.b := rfl
@[simp] private lemma Bconc.add_c (u v : Bconc) : (u + v).c = u.c + v.c := rfl
@[simp] private lemma Bconc.mul_a (u v : Bconc) : (u * v).a = u.a * v.a := rfl
@[simp] private lemma Bconc.mul_b (u v : Bconc) : (u * v).b = u.a * v.b + u.b * v.a := rfl
@[simp] private lemma Bconc.mul_c (u v : Bconc) : (u * v).c = evalS u.a * v.c + u.c * evalS v.a := rfl
@[simp] private lemma Bconc.zero_a : (0 : Bconc).a = 0 := rfl
@[simp] private lemma Bconc.zero_b : (0 : Bconc).b = 0 := rfl
@[simp] private lemma Bconc.zero_c : (0 : Bconc).c = 0 := rfl
@[simp] private lemma Bconc.sub_a (u v : Bconc) : (u - v).a = u.a - v.a := rfl
@[simp] private lemma Bconc.sub_b (u v : Bconc) : (u - v).b = u.b - v.b := rfl
@[simp] private lemma Bconc.sub_c (u v : Bconc) : (u - v).c = u.c - v.c := rfl
@[simp] private lemma Bconc.one_a : (1 : Bconc).a = 1 := rfl
@[simp] private lemma Bconc.one_b : (1 : Bconc).b = 0 := rfl
@[simp] private lemma Bconc.one_c : (1 : Bconc).c = 0 := rfl

private lemma isUnit_Bconc_of_isUnit_a {u : Bconc} (ha : IsUnit u.a) : IsUnit u := by
  obtain ⟨ua, hua⟩ := ha
  have hev : evalS u.a ≠ 0 := by
    intro h0
    have h1 : IsUnit (evalS u.a) := (hua ▸ ua.isUnit).map evalS
    rw [h0] at h1; exact not_isUnit_zero h1
  let inv_a : S := ↑(ua⁻¹)
  have hmul_a : u.a * inv_a = 1 := by simp [inv_a, ← hua]
  have hev_inv : evalS inv_a = (evalS u.a)⁻¹ := by
    apply mul_left_cancel₀ hev
    rw [← map_mul, hmul_a, map_one, mul_inv_cancel₀ hev]
  refine ⟨⟨u, ⟨inv_a, -inv_a * inv_a * u.b, -(evalS u.a)⁻¹ * (evalS u.a)⁻¹ * u.c⟩, ?_, ?_⟩, rfl⟩
  · ext
    · exact hmul_a
    · simp only [Bconc.mul_b, Bconc.one_b]
      calc u.a * (-inv_a * inv_a * u.b) + u.b * inv_a
          = -(u.a * inv_a) * inv_a * u.b + u.b * inv_a := by ring
        _ = 0 := by rw [hmul_a]; ring
    · simp only [Bconc.mul_c, Bconc.one_c, hev_inv]; field_simp; ring
  · ext
    · simp only [Bconc.mul_a, Bconc.one_a]
      rw [mul_comm]; exact hmul_a
    · simp only [Bconc.mul_b, Bconc.one_b]
      calc inv_a * u.b + (-inv_a * inv_a * u.b) * u.a
          = inv_a * u.b - (u.a * inv_a) * inv_a * u.b := by ring
        _ = 0 := by rw [hmul_a]; ring
    · simp only [Bconc.mul_c, Bconc.one_c, hev_inv]; field_simp; ring

noncomputable def phiR0 : R0 →+* Bconc :=
  MvPolynomial.eval₂Hom
    { toFun := fun q => ⟨algebraMap S0 S (Polynomial.C q), 0, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y => by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp }
    (fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => ⟨0, 1, 0⟩
      | ⟨1, _⟩ => ⟨0, 0, 1⟩
      | ⟨2, _⟩ => ⟨0, 0, 0⟩
      | ⟨3, _⟩ => ⟨algebraMap S0 S Polynomial.X, 0, 0⟩)

private lemma phiR0_a (f : R0) :
    (phiR0 f).a = algebraMap S0 S (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 4 => match i with | ⟨3, _⟩ => Polynomial.X | _ => 0) f) := by
  induction f using MvPolynomial.induction_on with
  | C q => simp [phiR0]
  | add p1 p2 ih1 ih2 =>
    rw [map_add, map_add, map_add, Bconc.add_a, ih1, ih2]
  | mul_X p1 i ih =>
    rw [map_mul, map_mul, map_mul, Bconc.mul_a, ih]
    fin_cases i <;> simp [phiR0]

private lemma evalS_phiR0_a (f : R0) : evalS (phiR0 f).a = MvPolynomial.constantCoeff f := by
  rw [phiR0_a, IsLocalization.lift_eq]
  induction f using MvPolynomial.induction_on with
  | C q => simp
  | add p1 p2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
  | mul_X p1 i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    fin_cases i <;> simp

noncomputable def phiR : R →+* Bconc :=
  IsLocalization.lift (M := m0.primeCompl) (g := phiR0) fun ⟨s, hs⟩ => by
    apply isUnit_Bconc_of_isUnit_a
    rw [phiR0_a]
    let g : S0 := MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 4 => match i with | ⟨3, _⟩ => Polynomial.X | _ => 0) s
    have hg : g ∈ mw.primeCompl := by
      intro hmem
      have hmem' : Polynomial.evalRingHom (0 : ℚ) g = 0 := RingHom.mem_ker.mp hmem
      have h0 : evalS (phiR0 s).a = 0 := by rw [phiR0_a, IsLocalization.lift_eq]; exact hmem'
      rw [evalS_phiR0_a] at h0
      exact hs (RingHom.mem_ker.mpr h0)
    exact IsLocalization.map_units S (⟨g, hg⟩ : mw.primeCompl)

private lemma phiR_ker_J : J ≤ RingHom.ker phiR := by
  rw [J_eq_map_J0, Ideal.map_le_iff_le_comap, J0, Ideal.span_le]
  intro f hf
  change phiR (toR f) = 0
  rw [phiR, IsLocalization.lift_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · ext <;> simp [phiR0, x0, pow_two]
  · ext <;> simp [phiR0, y0, pow_two]
  · ext <;> simp [phiR0, x0, y0]
  · ext
    · simp [phiR0, z0, x0, w0, y0]
    · simp [phiR0, z0, x0, w0, y0]
    · simp only [map_sub, map_mul, phiR0, z0, x0, w0, y0, MvPolynomial.eval₂Hom_X',
        Bconc.sub_c, Bconc.mul_c, Bconc.zero_c, map_zero, zero_mul, mul_zero, add_zero, sub_eq_zero]
      rw [mul_one, IsLocalization.lift_eq]; simp

noncomputable def phiA : A →+* Bconc := Ideal.Quotient.lift J phiR phiR_ker_J

private lemma phiA_zA : phiA zA = 0 := by
  change phiR (toR z0) = 0
  rw [phiR, IsLocalization.lift_eq]
  ext <;> simp [phiR0, z0]

private lemma phiA_surjective : Function.Surjective phiA := by
  intro ⟨a, b, c⟩
  obtain ⟨pa, sa, hsa⟩ := IsLocalization.mk'_surjective mw.primeCompl a
  obtain ⟨pb, sb, hsb⟩ := IsLocalization.mk'_surjective mw.primeCompl b
  let embedW : S0 →+* R0 := Polynomial.eval₂RingHom MvPolynomial.C w0
  have hembed_phi : ∀ q : S0, phiR0 (embedW q) = ⟨algebraMap S0 S q, 0, 0⟩ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [map_add, map_add, map_add, ih1, ih2]; ext <;> simp
    | monomial n r =>
      simp only [embedW, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      rw [map_mul, map_pow]
      have hC : phiR0 (MvPolynomial.C r) = ⟨algebraMap S0 S (Polynomial.C r), 0, 0⟩ := by
        simp [phiR0]
      have hw : phiR0 w0 = ⟨algebraMap S0 S Polynomial.X, 0, 0⟩ := by simp [phiR0, w0]
      rw [hC, hw]
      have hpow : (⟨algebraMap S0 S Polynomial.X, 0, 0⟩ : Bconc) ^ n =
          ⟨algebraMap S0 S (Polynomial.X ^ n), 0, 0⟩ := by
        induction n with
        | zero => ext <;> simp
        | succ k ih => rw [pow_succ, pow_succ, ih, map_mul]; ext <;> simp
      rw [hpow]
      ext
      · simp only [Bconc.mul_a, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
      · simp
      · simp
  have hembed_m0 : ∀ s : mw.primeCompl, embedW s.1 ∈ m0.primeCompl := by
    intro s hs
    have h0 : evalS (phiR0 (embedW s.1)).a = 0 := by
      rw [evalS_phiR0_a]; exact RingHom.mem_ker.mp hs
    rw [hembed_phi, IsLocalization.lift_eq] at h0
    exact s.2 (RingHom.mem_ker.mpr h0)
  let sa' : m0.primeCompl := ⟨embedW sa.1, hembed_m0 sa⟩
  let sb' : m0.primeCompl := ⟨embedW sb.1, hembed_m0 sb⟩
  let r : R := IsLocalization.mk' R (embedW pa) sa' +
      IsLocalization.mk' R (embedW pb) sb' * toR x0 + toR (MvPolynomial.C c * y0)
  refine ⟨Ideal.Quotient.mk J r, ?_⟩
  change phiR r = ⟨a, b, c⟩
  have hmk_eq : ∀ (pq : S0) (sq : mw.primeCompl) (q : S)
      (hq : IsLocalization.mk' S pq sq = q),
      phiR (IsLocalization.mk' R (embedW pq) ⟨embedW sq.1, hembed_m0 sq⟩) = ⟨q, 0, 0⟩ := by
    intro pq sq q hq
    let sq' : m0.primeCompl := ⟨embedW sq.1, hembed_m0 sq⟩
    have hspec : phiR (toR sq'.1) * phiR (IsLocalization.mk' R (embedW pq) sq') =
        phiR (toR (embedW pq)) := by
      rw [← map_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
    rw [phiR, IsLocalization.lift_eq, IsLocalization.lift_eq, hembed_phi, hembed_phi] at hspec
    have hspec_a : algebraMap S0 S sq.1 * (phiR (IsLocalization.mk' R (embedW pq) sq')).a =
        algebraMap S0 S pq := congr_arg Bconc.a hspec
    have hspec_b : algebraMap S0 S sq.1 * (phiR (IsLocalization.mk' R (embedW pq) sq')).b = 0 := by
      have := congr_arg Bconc.b hspec
      simp only [Bconc.mul_b, zero_mul, add_zero] at this
      exact this
    have hspec_c : evalS (algebraMap S0 S sq.1) * (phiR (IsLocalization.mk' R (embedW pq) sq')).c = 0 := by
      have := congr_arg Bconc.c hspec
      simp only [Bconc.mul_c, zero_mul, add_zero] at this
      exact this
    have hsq_unit : IsUnit (algebraMap S0 S sq.1) := IsLocalization.map_units S sq
    have hev_ne : evalS (algebraMap S0 S sq.1) ≠ 0 := by
      rw [IsLocalization.lift_eq]; intro h; exact sq.2 (RingHom.mem_ker.mpr h)
    ext
    · rw [← hq]
      apply hsq_unit.mul_left_cancel
      rw [hspec_a, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
    · exact hsq_unit.mul_left_cancel (by rw [mul_zero]; exact hspec_b)
    · exact (mul_eq_zero.mp hspec_c).resolve_left hev_ne
  have hmk_a := hmk_eq pa sa a hsa
  have hmk_b := hmk_eq pb sb b hsb
  have hx : phiR (toR x0) = ⟨0, 1, 0⟩ := by rw [phiR, IsLocalization.lift_eq]; simp [phiR0, x0]
  have hcy : phiR (toR (MvPolynomial.C c * y0)) = ⟨0, 0, c⟩ := by
    rw [phiR, IsLocalization.lift_eq, map_mul]
    have h1 : phiR0 (MvPolynomial.C c) = ⟨algebraMap S0 S (Polynomial.C c), 0, 0⟩ := by simp [phiR0]
    have h2 : phiR0 y0 = ⟨0, 0, 1⟩ := by simp [phiR0, y0]
    rw [h1, h2]
    ext
    · simp
    · simp
    · simp [IsLocalization.lift_eq]
  change phiR (IsLocalization.mk' R (embedW pa) sa' +
      IsLocalization.mk' R (embedW pb) sb' * toR x0 + toR (MvPolynomial.C c * y0)) = ⟨a, b, c⟩
  rw [map_add, map_add, map_mul, hmk_a, hmk_b, hx, hcy]
  ext <;> simp

private noncomputable def evalW0 : R0 →+* S0 :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 4 => match i with | ⟨3, _⟩ => Polynomial.X | _ => 0)

private lemma dvd_z0_of_evalW0_eq_zero (g : R0) (hg : ∀ d ∈ g.support, d 0 = 0 ∧ d 1 = 0)
    (hev : evalW0 g = 0) : g ∈ Ideal.span ({z0} : Set R0) := by
  rw [MvPolynomial.as_sum g]
  apply Ideal.sum_mem
  intro d hd
  have hd01 := hg d hd
  by_cases hd2 : d 2 = 0
  · exfalso
    have hce : (evalW0 g).coeff (d 3) = MvPolynomial.coeff d g := by
      conv_lhs => rw [MvPolynomial.as_sum g, map_sum, Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single d]
      · have hd_eq : d = Finsupp.single 3 (d 3) := by
          ext j; fin_cases j <;> simp [hd01.1, hd01.2, hd2]
        conv_lhs => rw [hd_eq, MvPolynomial.monomial_eq]
        have hprod : (Finsupp.single (3 : Fin 4) (d 3)).prod (fun n e => MvPolynomial.X n ^ e) =
            (MvPolynomial.X 3 : R0) ^ (d 3) :=
          Finsupp.prod_single_index (pow_zero _)
        rw [hprod, ← hd_eq]
        simp [evalW0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro e he hed
        have he01 := hg e he
        by_cases he2 : e 2 = 0
        · have he_eq : e = Finsupp.single 3 (e 3) := by
            ext j; fin_cases j <;> simp [he01.1, he01.2, he2]
          have hne3 : e 3 ≠ d 3 := by
            intro h3; apply hed; ext j
            fin_cases j <;> simp [he01.1, he01.2, he2, hd01.1, hd01.2, hd2, h3]
          rw [he_eq, MvPolynomial.monomial_eq]
          have hprod : (Finsupp.single (3 : Fin 4) (e 3)).prod (fun n e => MvPolynomial.X n ^ e) =
              (MvPolynomial.X 3 : R0) ^ (e 3) :=
            Finsupp.prod_single_index (pow_zero _)
          rw [hprod]
          simp [evalW0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne3.symm]
        · have hle2 : Finsupp.single (2 : Fin 4) 1 ≤ e := by
            intro j; simp only [Finsupp.single_apply]; split_ifs with hj
            · subst hj; omega
            · exact Nat.zero_le _
          rw [show MvPolynomial.monomial e (MvPolynomial.coeff e g) =
              z0 * MvPolynomial.monomial (e - Finsupp.single 2 1) (MvPolynomial.coeff e g) by
            rw [z0, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le hle2]]
          simp [evalW0, z0]
      · intro hn; exact absurd hd hn
    rw [hev, Polynomial.coeff_zero] at hce
    exact (MvPolynomial.mem_support_iff.mp hd) hce.symm
  · have hle2 : Finsupp.single (2 : Fin 4) 1 ≤ d := by
      intro j; simp only [Finsupp.single_apply]; split_ifs with hj
      · subst hj; omega
      · exact Nat.zero_le _
    rw [show MvPolynomial.monomial d (MvPolynomial.coeff d g) =
        z0 * MvPolynomial.monomial (d - Finsupp.single 2 1) (MvPolynomial.coeff d g) by
      rw [z0, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le hle2]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

private lemma phiA_ker_eq_span_zA : RingHom.ker phiA = Ideal.span {zA} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨f, s, rfl⟩ := IsLocalization.mk'_surjective m0.primeCompl r
    rw [RingHom.mem_ker] at ha
    have h0 : phiR (toR f) = 0 := by
      have : phiR (toR s.1) * phiR (IsLocalization.mk' R f s) = phiR (toR f) := by
        rw [← map_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
      rw [← this]
      change phiR (toR s.1) * phiA (Ideal.Quotient.mk J (IsLocalization.mk' R f s)) = 0
      rw [ha, mul_zero]
    rw [phiR, IsLocalization.lift_eq] at h0
    have hrem := sub_parts_mem_quad f
    have hquad_le : Ideal.span ({x0 ^ 2, y0 ^ 2, x0 * y0} : Set R0) ≤ J0 := by
      rw [J0]; apply Ideal.span_mono; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto
    let evalW : R0 →+* S0 := evalW0
    have hzw_phi : ∀ g : R0, (∀ d ∈ g.support, d 0 = 0 ∧ d 1 = 0) →
        phiR0 g = ⟨algebraMap S0 S (evalW g), 0, 0⟩ := by
      intro g hg
      rw [MvPolynomial.as_sum g, map_sum, map_sum, map_sum]
      have hterm : ∀ d ∈ g.support,
          phiR0 (MvPolynomial.monomial d (MvPolynomial.coeff d g)) =
          ⟨algebraMap S0 S (evalW (MvPolynomial.monomial d (MvPolynomial.coeff d g))), 0, 0⟩ := by
        intro d hd
        have hd01 := hg d hd
        by_cases hd2 : d 2 = 0
        · have hd_eq : d = Finsupp.single 3 (d 3) := by
            ext j; fin_cases j <;> simp [hd01.1, hd01.2, hd2]
          rw [hd_eq, MvPolynomial.monomial_eq]
          have hprod : (Finsupp.single (3 : Fin 4) (d 3)).prod (fun n e => MvPolynomial.X n ^ e) =
              (MvPolynomial.X 3 : R0) ^ (d 3) :=
            Finsupp.prod_single_index (pow_zero _)
          rw [hprod]
          rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
          have hC : phiR0 (MvPolynomial.C (MvPolynomial.coeff (Finsupp.single 3 (d 3)) g)) =
              ⟨algebraMap S0 S (Polynomial.C (MvPolynomial.coeff (Finsupp.single 3 (d 3)) g)), 0, 0⟩ := by
            simp [phiR0]
          have hw : phiR0 (MvPolynomial.X 3) = ⟨algebraMap S0 S Polynomial.X, 0, 0⟩ := by
            simp [phiR0]
          have hpow : (⟨algebraMap S0 S Polynomial.X, 0, 0⟩ : Bconc) ^ (d 3) =
              ⟨algebraMap S0 S (Polynomial.X ^ (d 3)), 0, 0⟩ := by
            induction d 3 with
            | zero => ext <;> simp
            | succ k ih => rw [pow_succ, pow_succ, ih, map_mul]; ext <;> simp
          rw [hC, hw, hpow]
          ext <;> simp [evalW, evalW0, map_pow]
        · have hle2 : Finsupp.single (2 : Fin 4) 1 ≤ d := by
            intro j; simp only [Finsupp.single_apply]; split_ifs with hj
            · subst hj; omega
            · exact Nat.zero_le _
          have hmul : MvPolynomial.monomial d (MvPolynomial.coeff d g) =
              z0 * MvPolynomial.monomial (d - Finsupp.single 2 1) (MvPolynomial.coeff d g) := by
            rw [z0, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le hle2]
          rw [hmul, map_mul, map_mul]
          have hz1 : phiR0 z0 = 0 := by ext <;> simp [phiR0, z0]
          have hz2 : evalW z0 = 0 := by simp [evalW, evalW0, z0]
          rw [hz1, hz2, zero_mul, zero_mul, map_zero]; rfl
      rw [Finset.sum_congr rfl hterm]
      clear hterm hg
      induction g.support using Finset.cons_induction with
      | empty => ext <;> simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih]
        ext <;> simp
    have hrem0 : phiR0 (f - (part00 f + part10 f * x0 + part01 f * y0)) = 0 := by
      have : toR (f - (part00 f + part10 f * x0 + part01 f * y0)) ∈ J :=
        J0_le_comap_J (Ideal.mem_map_of_mem toR (hquad_le hrem))
      have hker := phiR_ker_J this
      rw [RingHom.mem_ker, phiR, IsLocalization.lift_eq] at hker
      exact hker
    have hpart_phi : phiR0 f = phiR0 (part00 f) + phiR0 (part10 f) * ⟨0, 1, 0⟩ +
        phiR0 (part01 f) * ⟨0, 0, 1⟩ := by
      have hf_eq : f = (f - (part00 f + part10 f * x0 + part01 f * y0)) +
          (part00 f + part10 f * x0 + part01 f * y0) := by ring
      conv_lhs => rw [hf_eq]
      rw [map_add, hrem0, zero_add, map_add, map_add, map_mul, map_mul]
      have hx : phiR0 x0 = ⟨0, 1, 0⟩ := by simp [phiR0, x0]
      have hy : phiR0 y0 = ⟨0, 0, 1⟩ := by simp [phiR0, y0]
      rw [hx, hy]
    have h00_supp : ∀ d ∈ (part00 f).support, d 0 = 0 ∧ d 1 = 0 := by
      intro d hd; apply Classical.byContradiction; intro hc
      exact (MvPolynomial.mem_support_iff.mp hd) (by rw [coeff_part00, if_neg hc])
    have h10_supp : ∀ d ∈ (part10 f).support, d 0 = 0 ∧ d 1 = 0 := by
      intro d hd; apply Classical.byContradiction; intro hc
      exact (MvPolynomial.mem_support_iff.mp hd) (by rw [coeff_part10, if_neg hc])
    have h01_supp : ∀ d ∈ (part01 f).support, d 0 = 0 ∧ d 1 = 0 := by
      intro d hd; apply Classical.byContradiction; intro hc
      exact (MvPolynomial.mem_support_iff.mp hd) (by rw [coeff_part01, if_neg hc])
    rw [hzw_phi _ h00_supp, hzw_phi _ h10_supp, hzw_phi _ h01_supp, h0] at hpart_phi
    have hS_inj : Function.Injective (algebraMap S0 S) :=
      IsLocalization.injective (M := mw.primeCompl) S (le_nonZeroDivisors_of_noZeroDivisors (by
        intro hmem; exact hmem (RingHom.mem_ker.mpr (map_zero _))))
    have h00_eval : evalW (part00 f) = 0 := by
      apply hS_inj
      have ha_eq := congr_arg Bconc.a hpart_phi
      simp only [Bconc.zero_a, Bconc.add_a, Bconc.mul_a, mul_zero, add_zero] at ha_eq
      rw [map_zero]; exact ha_eq.symm
    have h10_eval : evalW (part10 f) = 0 := by
      apply hS_inj
      have hb_eq := congr_arg Bconc.b hpart_phi
      simp only [Bconc.zero_b, Bconc.add_b, Bconc.mul_b, mul_one, mul_zero, zero_mul,
        zero_add, add_zero] at hb_eq
      rw [map_zero]; exact hb_eq.symm
    have h01_eval : MvPolynomial.constantCoeff (part01 f) = 0 := by
      have hc_eq := congr_arg Bconc.c hpart_phi
      simp only [Bconc.zero_c, Bconc.add_c, Bconc.mul_c, mul_zero, zero_mul, mul_one,
        zero_add, add_zero] at hc_eq
      rw [IsLocalization.lift_eq] at hc_eq
      have hev : (Polynomial.evalRingHom 0) (evalW (part01 f)) =
          MvPolynomial.constantCoeff (part01 f) := by
        rw [← evalS_phiR0_a, phiR0_a, IsLocalization.lift_eq]; rfl
      rw [hev] at hc_eq
      exact hc_eq.symm
    have hdvd_z0 : ∀ g : R0, (∀ d ∈ g.support, d 0 = 0 ∧ d 1 = 0) → evalW g = 0 →
        g ∈ Ideal.span ({z0} : Set R0) := dvd_z0_of_evalW0_eq_zero
    have h01_mem : part01 f * y0 ∈ J0 ⊔ Ideal.span ({z0} : Set R0) := by
      rw [MvPolynomial.as_sum (part01 f), Finset.sum_mul]
      apply Ideal.sum_mem
      intro d hd
      have hd01 := h01_supp d hd
      have hd_ne0 : d ≠ 0 := by
        intro h0; subst h0
        exact (MvPolynomial.mem_support_iff.mp hd)
          (by rw [← MvPolynomial.constantCoeff_eq]; exact h01_eval)
      have h23 : d 2 ≠ 0 ∨ d 3 ≠ 0 := by
        apply Classical.byContradiction; intro h; push_neg at h; apply hd_ne0
        ext j; fin_cases j <;> simp [hd01.1, hd01.2, h.1, h.2]
      rcases h23 with h2 | h3
      · have hle2 : Finsupp.single (2 : Fin 4) 1 ≤ d := by
          intro j; simp only [Finsupp.single_apply]; split_ifs with hj
          · subst hj; omega
          · exact Nat.zero_le _
        rw [show MvPolynomial.monomial d (MvPolynomial.coeff d (part01 f)) * y0 =
            z0 * (MvPolynomial.monomial (d - Finsupp.single 2 1) (MvPolynomial.coeff d (part01 f)) * y0) by
          rw [← mul_assoc, z0, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
              add_tsub_cancel_of_le hle2]]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.subset_span rfl))
      · have hle3 : Finsupp.single (3 : Fin 4) 1 ≤ d := by
          intro j; simp only [Finsupp.single_apply]; split_ifs with hj
          · subst hj; omega
          · exact Nat.zero_le _
        have hwy : w0 * y0 ∈ J0 ⊔ Ideal.span ({z0} : Set R0) := by
          rw [show w0 * y0 = -(z0 * x0 - w0 * y0) + z0 * x0 by ring]
          have hzxy : z0 * x0 - w0 * y0 ∈ J0 := by
            rw [J0]
            exact Ideal.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
          exact Ideal.add_mem _
            (Submodule.neg_mem _ (Ideal.mem_sup_left hzxy))
            (Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        rw [show MvPolynomial.monomial d (MvPolynomial.coeff d (part01 f)) * y0 =
            MvPolynomial.monomial (d - Finsupp.single 3 1) (MvPolynomial.coeff d (part01 f)) * (w0 * y0) by
          rw [← mul_assoc, mul_comm _ w0, w0, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
              add_tsub_cancel_of_le hle3]]
        exact Ideal.mul_mem_left _ _ hwy
    have hf_mem : f ∈ J0 ⊔ Ideal.span ({z0} : Set R0) := by
      rw [show f = (f - (part00 f + part10 f * x0 + part01 f * y0)) +
          part00 f + part10 f * x0 + part01 f * y0 by ring]
      refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) h01_mem
      · exact Ideal.mem_sup_left (hquad_le hrem)
      · exact Ideal.mem_sup_right (hdvd_z0 _ h00_supp h00_eval)
      · exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (hdvd_z0 _ h10_supp h10_eval))
    rw [Submodule.mem_sup] at hf_mem
    obtain ⟨j0, hj0, z1, hz1, rfl⟩ := hf_mem
    rw [Ideal.mem_span_singleton] at hz1
    obtain ⟨q, rfl⟩ := hz1
    rw [IsLocalization.mk'_eq_mul_mk'_one, RingHom.map_add, RingHom.map_mul,
        RingHom.map_add, RingHom.map_mul]
    have hj0_zero : Ideal.Quotient.mk J (toR j0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (J0_le_comap_J (Ideal.mem_map_of_mem toR hj0))
    rw [hj0_zero, zero_add, Ideal.mem_span_singleton]
    refine ⟨Ideal.Quotient.mk J (toR q) * Ideal.Quotient.mk J (IsLocalization.mk' R 1 s), ?_⟩
    simp only [zA, RingHom.map_mul]; ring
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact phiA_zA

/-! ### Step 5: Transfer to `A' = Localization.AtPrime (maximalIdeal A)` -/

private noncomputable def selfEquivLocAtMax {T : Type} [CommRing T] [IsLocalRing T] :
    T ≃+* Localization.AtPrime (maximalIdeal T) :=
  (IsLocalization.atUnits T (maximalIdeal T).primeCompl
    (S := Localization.AtPrime (maximalIdeal T)) (fun x hx => by
      change IsUnit x
      apply Classical.byContradiction; intro hnu
      exact hx ((IsLocalRing.mem_maximalIdeal x).mpr hnu))).toRingEquiv

private noncomputable def instSelfDMA {T : Type} [CommRing T] : DistribMulAction T T :=
  inferInstance

noncomputable instance A_distribMulAction : DistribMulAction A A :=
  @instSelfDMA A (Ideal.Quotient.commRing J)

private noncomputable def instSelfModule {T : Type} [CommRing T] : Module T T :=
  inferInstance

noncomputable instance A_module : Module A A :=
  @instSelfModule A (Ideal.Quotient.commRing J)

abbrev A' : Type := Localization.AtPrime (maximalIdeal A)

noncomputable def eA : A ≃+* A' := @selfEquivLocAtMax A (Ideal.Quotient.commRing J) A_isLocalRing

noncomputable abbrev z' : A' := eA zA

private lemma z'_regular : ∀ a : A', z' * a = 0 → a = 0 := by
  intro a ha
  apply eA.symm.injective
  rw [map_zero]
  apply zA_regular
  have := congr_arg eA.symm ha
  simpa [z'] using this

noncomputable def phiA' : A' →+* Bconc := phiA.comp eA.symm.toRingHom

noncomputable instance instAlgebraA'Bconc : Algebra A' Bconc := phiA'.toAlgebra

private lemma phiA'_surj : Function.Surjective phiA' :=
  phiA_surjective.comp eA.symm.surjective

private lemma phiA'_ker : RingHom.ker phiA' = Ideal.span {z'} := by
  ext x
  simp only [RingHom.mem_ker, phiA', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, Ideal.mem_span_singleton]
  constructor
  · intro hx
    have hmem : eA.symm x ∈ Ideal.span {zA} := by
      rw [← phiA_ker_eq_span_zA, RingHom.mem_ker]; exact hx
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨eA c, ?_⟩
    have := congr_arg eA hc
    simpa [z'] using this
  · rintro ⟨c, rfl⟩
    rw [map_mul]
    have hz : phiA (eA.symm z') = 0 := by
      change phiA (eA.symm (eA zA)) = 0
      rw [RingEquiv.symm_apply_apply]; exact phiA_zA
    rw [RingHom.map_mul phiA, hz, zero_mul]

noncomputable def evalB : Bconc →+* ℚ where
  toFun u := evalS u.a
  map_one' := map_one evalS
  map_mul' u v := map_mul evalS u.a v.a
  map_zero' := map_zero evalS
  map_add' u v := map_add evalS u.a v.a

private lemma evalB_surj : Function.Surjective evalB := by
  intro q
  refine ⟨⟨algebraMap S0 S (Polynomial.C q), 0, 0⟩, ?_⟩
  change evalS (algebraMap S0 S (Polynomial.C q)) = q
  rw [IsLocalization.lift_eq]; simp

private lemma ker_evalB_phiA' : RingHom.ker (evalB.comp phiA') = maximalIdeal A' := by
  apply Ideal.IsMaximal.eq_of_le
  · exact RingHom.ker_isMaximal_of_surjective _ (evalB_surj.comp phiA'_surj)
  · exact (IsLocalRing.maximalIdeal.isMaximal A').ne_top
  · intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 : IsUnit ((evalB.comp phiA') x) := hu.map _
    rw [RingHom.mem_ker.mp hx] at h1
    exact not_isUnit_zero h1

noncomputable def resEquivQ : ResidueField A' ≃+* ℚ :=
  (Ideal.quotEquivOfEq ker_evalB_phiA'.symm).trans
    (RingHom.quotientKerEquivOfSurjective (evalB_surj.comp phiA'_surj))

private lemma resEquivQ_residue (a : A') :
    resEquivQ (IsLocalRing.residue A' a) = evalB (phiA' a) := rfl

noncomputable def piB : Bconc →ₗ[A'] ResidueField A' where
  toFun u := resEquivQ.symm (evalB u)
  map_add' u v := by rw [map_add, map_add]
  map_smul' r u := by
    simp only [Algebra.smul_def, map_mul, RingHom.id_apply]
    apply resEquivQ.injective
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    change evalB (phiA' r) * evalB u = resEquivQ (IsLocalRing.residue A' r) * evalB u
    rw [resEquivQ_residue]

private lemma piB_surj : Function.Surjective piB := by
  intro x
  obtain ⟨u, hu⟩ := evalB_surj (resEquivQ x)
  exact ⟨u, by change resEquivQ.symm (evalB u) = x; rw [hu, RingEquiv.symm_apply_apply]⟩

noncomputable abbrev mB : Submodule A' Bconc := LinearMap.ker piB

private lemma mem_mB_iff (u : Bconc) : u ∈ mB ↔ evalS u.a = 0 := by
  simp only [mB, LinearMap.mem_ker, piB, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro h
    have := congr_arg resEquivQ h
    simpa [evalB] using this
  · intro h
    apply resEquivQ.injective
    simpa [evalB] using h

noncomputable def iotaY : ResidueField A' →ₗ[A'] mB where
  toFun x := ⟨⟨0, 0, resEquivQ x⟩, by rw [mem_mB_iff]; exact map_zero evalS⟩
  map_add' x y := by
    apply Subtype.ext; ext
    · simp
    · simp
    · simp
  map_smul' r x := by
    apply Subtype.ext; ext
    · simp [Algebra.smul_def]
    · simp [Algebra.smul_def]
    · simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def, Bconc.mul_c, map_zero,
        mul_zero, add_zero]
      change resEquivQ (IsLocalRing.residue A' r * x) = evalS (phiA' r).a * resEquivQ x
      rw [map_mul, resEquivQ_residue]; rfl

noncomputable def projY : mB →ₗ[A'] ResidueField A' where
  toFun u := resEquivQ.symm u.1.c
  map_add' u v := by
    change resEquivQ.symm (u.1.c + v.1.c) = resEquivQ.symm u.1.c + resEquivQ.symm v.1.c
    rw [map_add]
  map_smul' r u := by
    have hu0 : evalS u.1.a = 0 := (mem_mB_iff u.1).mp u.2
    apply resEquivQ.injective
    simp only [RingHom.id_apply, RingEquiv.apply_symm_apply]
    change evalS (phiA' r).a * u.1.c + (phiA' r).c * evalS u.1.a =
        resEquivQ (IsLocalRing.residue A' r * resEquivQ.symm u.1.c)
    rw [hu0, mul_zero, add_zero, map_mul, resEquivQ_residue, RingEquiv.apply_symm_apply]; rfl

private lemma projY_comp_iotaY : projY.comp iotaY = LinearMap.id := by
  ext x
  change resEquivQ.symm (resEquivQ x) = x
  exact RingEquiv.symm_apply_apply resEquivQ x

noncomputable def psiB : mB →ₗ[A'] Bconc := mB.subtype.comp (iotaY.comp projY)

private lemma psiB_apply (u : mB) : psiB u = ⟨0, 0, u.1.c⟩ := by
  change (⟨0, 0, resEquivQ (resEquivQ.symm u.1.c)⟩ : Bconc) = ⟨0, 0, u.1.c⟩
  rw [RingEquiv.apply_symm_apply]

private lemma psiB_not_extend : ∀ φ : Bconc →ₗ[A'] Bconc, φ.comp mB.subtype ≠ psiB := by
  intro φ hφ
  let u1 : Bconc := φ 1
  have hφ_mul : ∀ u : Bconc, φ u = u * u1 := by
    intro u
    obtain ⟨r, rfl⟩ := phiA'_surj u
    have hsmul : phiA' r = r • (1 : Bconc) := by
      change phiA' r = phiA' r * 1; rw [mul_one]
    rw [hsmul, map_smul, ← hsmul]
    rfl
  let uw : Bconc := ⟨algebraMap S0 S Polynomial.X, 0, 0⟩
  have huw_mem : uw ∈ mB := by
    rw [mem_mB_iff, IsLocalization.lift_eq]; simp
  have h1 := LinearMap.congr_fun hφ ⟨uw, huw_mem⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, psiB_apply, hφ_mul] at h1
  have h1a : algebraMap S0 S Polynomial.X * u1.a = 0 := congr_arg Bconc.a h1
  have hX_ne : algebraMap S0 S Polynomial.X ≠ 0 := by
    intro h0
    have hS_inj : Function.Injective (algebraMap S0 S) :=
      IsLocalization.injective (M := mw.primeCompl) S (le_nonZeroDivisors_of_noZeroDivisors (by
        intro hmem; exact hmem (RingHom.mem_ker.mpr (map_zero _))))
    exact Polynomial.X_ne_zero (hS_inj (by rw [map_zero]; exact h0))
  have hu1_a : u1.a = 0 := (mul_eq_zero.mp h1a).resolve_left hX_ne
  let uy : Bconc := ⟨0, 0, 1⟩
  have huy_mem : uy ∈ mB := by rw [mem_mB_iff]; exact map_zero evalS
  have h2 := LinearMap.congr_fun hφ ⟨uy, huy_mem⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, psiB_apply, hφ_mul] at h2
  have h2c : evalS (0 : S) * u1.c + 1 * evalS u1.a = 1 := congr_arg Bconc.c h2
  rw [hu1_a, map_zero] at h2c
  norm_num at h2c

/-! ### Step 6: Two short exact sequences in `ModuleCat A'` and `Ext^i(k, A') ≠ 0` for `i ≥ 2` -/

open Abelian

private lemma mul_r_smul_ext {T : Type} [CommRing T] (z : T)
    {M N : ModuleCat.{0} T} (hM : ∀ m : M, z • m = 0)
    {n : ℕ} (α : Ext.{0} M N n) :
    α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul T N z))) (add_zero n) = 0 := by
  have hnat : (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul T M z))).comp α (zero_add n) =
      α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul T N z))) (add_zero n) := by
    letI := HasDerivedCategory.standard (ModuleCat.{0} T)
    apply Ext.homEquiv.injective
    simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
    let η : 𝟭 (ModuleCat.{0} T) ⟶ 𝟭 (ModuleCat.{0} T) :=
      { app := fun X => ModuleCat.ofHom (LinearMap.lsmul T X z)
        naturality := fun X Y f => by ext x; simp }
    let ηK : 𝟭 (CochainComplex (ModuleCat.{0} T) ℤ) ⟶ 𝟭 (CochainComplex (ModuleCat.{0} T) ℤ) :=
      { app := fun K => { f := fun i => η.app (K.X i), comm' := fun i j _ => (η.naturality _).symm }
        naturality := fun K L f => by
          apply HomologicalComplex.hom_ext
          intro i
          exact η.naturality (f.f i) }
    let ηD : 𝟭 (DerivedCategory (ModuleCat.{0} T)) ⟶ 𝟭 (DerivedCategory (ModuleCat.{0} T)) :=
      Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
        DerivedCategory.Q DerivedCategory.Q (𝟭 _) (𝟭 _)
        (CategoryTheory.whiskerRight ηK DerivedCategory.Q)
    have hηD_app : ∀ K : CochainComplex (ModuleCat.{0} T) ℤ,
        ηD.app (DerivedCategory.Q.obj K) = DerivedCategory.Q.map (ηK.app K) := fun K => by
      simp [ηD]
    have hη_single : ∀ X : ModuleCat.{0} T,
        (DerivedCategory.singleFunctor (ModuleCat.{0} T) 0).map (η.app X) =
        ηD.app ((DerivedCategory.singleFunctor (ModuleCat.{0} T) 0).obj X) := by
      intro X
      change DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} T) 0).map (η.app X)) =
        ηD.app (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} T) 0).obj X))
      rw [hηD_app]
      congr 1
      apply HomologicalComplex.hom_ext
      intro i
      by_cases hi : i = 0
      · subst hi
        change ((HomologicalComplex.single (ModuleCat.{0} T) (ComplexShape.up ℤ) 0).map (η.app X)).f 0 =
          η.app (((HomologicalComplex.single (ModuleCat.{0} T) (ComplexShape.up ℤ) 0).obj X).X 0)
        rw [HomologicalComplex.single_map_f_self]
        dsimp only [Functor.id_obj]
        have hnat0 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom ≫ η.app X =
            η.app (((HomologicalComplex.single (ModuleCat.{0} T) (ComplexShape.up ℤ) 0).obj X).X 0) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom :=
          η.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom
        rw [← Category.assoc, hnat0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X i hi).eq_of_src _ _
    have hη_shift : ∀ (X : ModuleCat.{0} T) (m : ℤ),
        ((DerivedCategory.singleFunctor (ModuleCat.{0} T) 0).map (η.app X))⟦m⟧' =
        ηD.app (((DerivedCategory.singleFunctor (ModuleCat.{0} T) 0).obj X)⟦m⟧) := by
      intro X m
      rw [hη_single]
      let K : CochainComplex (ModuleCat.{0} T) ℤ :=
        (CochainComplex.singleFunctor (ModuleCat.{0} T) 0).obj X
      change (ηD.app (DerivedCategory.Q.obj K))⟦m⟧' = ηD.app ((DerivedCategory.Q.obj K)⟦m⟧)
      have hshift_eq : (ηK.app K)⟦m⟧' = ηK.app (K⟦m⟧) := by
        apply HomologicalComplex.hom_ext; intro i; rfl
      rw [← cancel_epi ((DerivedCategory.Q.commShiftIso m).hom.app K)]
      calc (DerivedCategory.Q.commShiftIso m).hom.app K ≫ (ηD.app (DerivedCategory.Q.obj K))⟦m⟧'
          = (DerivedCategory.Q.commShiftIso m).hom.app K ≫ (DerivedCategory.Q.map (ηK.app K))⟦m⟧' := by
            rw [hηD_app K]
        _ = DerivedCategory.Q.map ((ηK.app K)⟦m⟧') ≫ (DerivedCategory.Q.commShiftIso m).hom.app K :=
            ((DerivedCategory.Q.commShiftIso m).hom.naturality (ηK.app K)).symm
        _ = DerivedCategory.Q.map (ηK.app (K⟦m⟧)) ≫ (DerivedCategory.Q.commShiftIso m).hom.app K := by
            rw [hshift_eq]
        _ = ηD.app (DerivedCategory.Q.obj (K⟦m⟧)) ≫ (DerivedCategory.Q.commShiftIso m).hom.app K := by
            rw [← hηD_app (K⟦m⟧)]
        _ = (DerivedCategory.Q.commShiftIso m).hom.app K ≫ ηD.app ((DerivedCategory.Q.obj K)⟦m⟧) :=
            (ηD.naturality ((DerivedCategory.Q.commShiftIso m).hom.app K)).symm
    change (DerivedCategory.singleFunctor _ 0).map (η.app M) ≫ α.hom =
        α.hom ≫ ((DerivedCategory.singleFunctor _ 0).map (η.app N))⟦(n : ℤ)⟧'
    rw [hη_single M, hη_shift N (n : ℤ)]
    exact (ηD.naturality α.hom).symm
  rw [← hnat]
  have h0 : ModuleCat.ofHom (LinearMap.lsmul T M z) = 0 := by
    ext m; exact hM m
  rw [h0, Ext.mk₀_zero, Ext.zero_comp]

private lemma ext_not_subsingleton_ge_two_of_ring
    {T B : Type} [CommRing T] [IsLocalRing T] [CommRing B] [Algebra T B]
    (z : T) (hz_reg : ∀ a : T, z * a = 0 → a = 0)
    (hsurj : Function.Surjective (algebraMap T B))
    (hker : RingHom.ker (algebraMap T B) = Ideal.span {z})
    (pi : B →ₗ[T] ResidueField T) (hpi_surj : Function.Surjective pi)
    (iota : ResidueField T →ₗ[T] LinearMap.ker pi)
    (proj : LinearMap.ker pi →ₗ[T] ResidueField T)
    (hcomp : proj.comp iota = LinearMap.id)
    (hnot_ext : ∀ φ : B →ₗ[T] B, φ.comp (LinearMap.ker pi).subtype ≠
      (LinearMap.ker pi).subtype.comp (iota.comp proj)) :
    ∀ i : ℕ, 2 ≤ i → ¬ Subsingleton (Ext.{0} (of.{0} T (ResidueField T)) (of.{0} T T) i) := by
  let mB0 : Submodule T B := LinearMap.ker pi
  let psi0 : mB0 →ₗ[T] B := mB0.subtype.comp (iota.comp proj)
  let M_A : ModuleCat.{0} T := of.{0} T T
  let M_B : ModuleCat.{0} T := of.{0} T B
  let M_mB : ModuleCat.{0} T := of.{0} T mB0
  let M_k : ModuleCat.{0} T := of.{0} T (ResidueField T)
  haveI hProjA : Projective M_A := ModuleCat.projective_of_free (Basis.singleton Unit T)
  have hz_map0 : algebraMap T B z = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
  let f1 : M_A ⟶ M_A := ModuleCat.ofHom (LinearMap.lsmul T T z)
  let g1 : M_A ⟶ M_B := ModuleCat.ofHom (Algebra.linearMap T B)
  have hfg1 : f1 ≫ g1 = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
    change algebraMap T B (z * a) = 0
    rw [map_mul, hz_map0, zero_mul]
  let S1 : ShortComplex (ModuleCat.{0} T) := ShortComplex.mk f1 g1 hfg1
  have hS1 : S1.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      ext a
      simp only [S1, f1, g1, LinearMap.mem_range, LinearMap.mem_ker, ModuleCat.hom_ofHom,
        LinearMap.lsmul_apply, smul_eq_mul, Algebra.linearMap_apply]
      have hker_a := SetLike.ext_iff.mp hker a
      simpa [RingHom.mem_ker, Ideal.mem_span_singleton, eq_comm] using hker_a.symm
    · rw [ModuleCat.mono_iff_injective]
      intro a b hab
      have h0 : z * (a - b) = 0 := by
        have : z * a = z * b := hab
        linear_combination this
      exact sub_eq_zero.mp (hz_reg (a - b) h0)
    · rw [ModuleCat.epi_iff_surjective]
      exact hsurj
  let f2 : M_mB ⟶ M_B := ModuleCat.ofHom mB0.subtype
  let g2 : M_B ⟶ M_k := ModuleCat.ofHom pi
  have hfg2 : f2 ≫ g2 = 0 := by
    ext ⟨u, hu⟩; exact hu
  let S2 : ShortComplex (ModuleCat.{0} T) := ShortComplex.mk f2 g2 hfg2
  have hS2 : S2.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      ext u
      simp only [S2, f2, g2, mB0, ModuleCat.hom_ofHom, LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨y, hy⟩, hyeq⟩
        change y = u at hyeq
        rw [← hyeq]; exact hy
      · intro hu; exact ⟨⟨u, hu⟩, rfl⟩
    · rw [ModuleCat.mono_iff_injective]
      exact Subtype.val_injective
    · rw [ModuleCat.epi_iff_surjective]
      exact hpi_surj
  have hExtB_zero : ∀ i : ℕ, 2 ≤ i → ∀ α : Ext.{0} M_B M_A i, α = 0 := by
    intro i hi α
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
    have h1 : (Ext.mk₀ S1.g).comp α (zero_add (k + 2)) = 0 :=
      Ext.eq_zero_of_projective _
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hS1 M_A α h1 (n₀ := k + 1) (by omega)
    have hβ0 : β = 0 := Ext.eq_zero_of_projective _
    rw [← hβ, hβ0, Ext.comp_zero]
  have hz_kills_B : ∀ u : M_B, z • u = 0 := by
    intro u; rw [Algebra.smul_def, hz_map0, zero_mul]
  have hz_kills_mB : ∀ u : M_mB, z • u = 0 := by
    intro u; ext; exact hz_kills_B u.1
  have hHom_zero : ∀ (M : ModuleCat.{0} T), (∀ m : M, z • m = 0) → ∀ φ : M ⟶ M_A, φ = 0 := by
    intro M hM φ
    ext m
    apply hz_reg
    have : z • φ m = φ (z • m) := (map_smul φ.hom z m).symm
    rw [hM m, map_zero] at this
    exact this
  have hδ_inj : ∀ (M : ModuleCat.{0} T), (∀ m : M, z • m = 0) →
      ∀ φ : M ⟶ M_B, (Ext.mk₀ φ).comp hS1.extClass (zero_add 1) = 0 → φ = 0 := by
    intro M hM φ h0
    obtain ⟨ψ, hψ⟩ := Ext.covariant_sequence_exact₃ hS1 (X := M) (Ext.mk₀ φ) (zero_add 1) h0
    have hψ0 : ψ = 0 := by
      rw [← Ext.mk₀_homEquiv₀_apply ψ, hHom_zero M hM (Ext.homEquiv₀ ψ), Ext.mk₀_zero]
    rw [hψ0, Ext.zero_comp] at hψ
    exact (Ext.mk₀_bijective M M_B).1 (by simpa using hψ.symm)
  have hδB_surj : ∀ e : Ext.{0} M_B M_A 1, ∃ φ : M_B ⟶ M_B,
      (Ext.mk₀ φ).comp hS1.extClass (zero_add 1) = e := by
    intro e
    have he0 : e.comp (Ext.mk₀ S1.f) (add_zero 1) = 0 :=
      mul_r_smul_ext z hz_kills_B e
    obtain ⟨α, hα⟩ := Ext.covariant_sequence_exact₁ hS1 (X := M_B) e he0 (n₀ := 0) rfl
    refine ⟨Ext.homEquiv₀ α, ?_⟩
    simpa [Ext.mk₀_homEquiv₀_apply] using hα
  have hExt2 : ¬ Subsingleton (Ext.{0} M_k M_A 2) := by
    intro hsub
    let e_psi : Ext.{0} M_mB M_A 1 := (Ext.mk₀ (ModuleCat.ofHom psi0)).comp hS1.extClass (zero_add 1)
    have h0 : hS2.extClass.comp e_psi (show 1 + 1 = 2 by rfl) = 0 := Subsingleton.elim _ _
    obtain ⟨eB, heB⟩ := Ext.contravariant_sequence_exact₁ hS2 M_A e_psi (show 1 + 1 = 2 by rfl) h0
    obtain ⟨φ, hφ⟩ := hδB_surj eB
    have heq : (Ext.mk₀ (S2.f ≫ φ - ModuleCat.ofHom psi0)).comp hS1.extClass (zero_add 1) = 0 := by
      rw [sub_eq_add_neg, Ext.mk₀_add, Ext.add_comp]
      have hneg : Ext.mk₀ (-ModuleCat.ofHom psi0) = -Ext.mk₀ (ModuleCat.ofHom psi0) := by
        have := Ext.mk₀_add (ModuleCat.ofHom psi0) (-ModuleCat.ofHom psi0)
        rw [add_neg_cancel, Ext.mk₀_zero] at this
        exact eq_neg_of_add_eq_zero_right this.symm
      rw [hneg, Ext.neg_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc (h₁₂ := zero_add 0)
          (h₂₃ := zero_add 1) (h := zero_add 1), hφ, heB]
      simp [e_psi]
    have hdiff0 := hδ_inj M_mB hz_kills_mB _ heq
    have hcomp_eq : S2.f ≫ φ = ModuleCat.ofHom psi0 := sub_eq_zero.mp hdiff0
    have hlin_eq : φ.hom.comp mB0.subtype = psi0 := by
      ext u
      have := congr_arg (fun f : M_mB ⟶ M_B => f u) hcomp_eq
      exact this
    exact hnot_ext φ.hom hlin_eq
  intro i hi
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = d + 2 := ⟨i - 2, by omega⟩
  clear hi
  induction d with
  | zero => exact hExt2
  | succ d ih =>
    intro hsub
    apply ih
    refine ⟨fun x y => ?_⟩
    let α : Ext.{0} M_mB M_A (d + 2) := (Ext.mk₀ (ModuleCat.ofHom proj)).comp (x - y) (zero_add _)
    have h0 : hS2.extClass.comp α (show 1 + (d + 2) = d + 1 + 2 by omega) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ hS2 M_A α
      (show 1 + (d + 2) = d + 1 + 2 by omega) h0
    have hβ0 : β = 0 := hExtB_zero (d + 2) (by omega) β
    rw [hβ0, Ext.comp_zero] at hβ
    have hxy : (Ext.mk₀ (ModuleCat.ofHom iota)).comp α (zero_add _) = 0 := by
      rw [← hβ, Ext.comp_zero]
    simp only [α, Ext.mk₀_comp_mk₀_assoc] at hxy
    have hcomp_id : ModuleCat.ofHom iota ≫ ModuleCat.ofHom proj = 𝟙 M_k := by
      ext v
      exact LinearMap.congr_fun hcomp v
    rw [hcomp_id, Ext.mk₀_id_comp] at hxy
    exact sub_eq_zero.mp hxy

private lemma ext_not_subsingleton_ge_two :
    ∀ i : ℕ, 2 ≤ i → ¬ Subsingleton (Ext.{0} (of.{0} A' (ResidueField A')) (of.{0} A' A') i) :=
  ext_not_subsingleton_ge_two_of_ring (T := A') (B := Bconc)
    z' z'_regular phiA'_surj phiA'_ker piB piB_surj iotaY projY projY_comp_iotaY psiB_not_extend

end FATE_X_74_Counterexample

/-- Formal disproof of `IsRegularLocalRing.gorensteinAtRegularSequence` (FATE-X_74). -/
theorem not_gorensteinAtRegularSequence :
    ¬ (∀ {R : Type} [CommRing R] [IsRegularLocalRing R] {rs : List R}
        (_ : RingTheory.Sequence.IsRegular R rs) (y : R) (_ : y ∉ Ideal.ofList rs),
        IsGorensteinRing (R ⧸ (Ideal.ofList rs / Ideal.span {y}))) := by
  intro h
  have hGor : IsGorensteinRing FATE_X_74_Counterexample.A :=
    h (R := FATE_X_74_Counterexample.R) FATE_X_74_Counterexample.rs_isRegular
      FATE_X_74_Counterexample.y_el FATE_X_74_Counterexample.y_el_not_mem_rs
  have hLoc : IsGorensteinLocalRing FATE_X_74_Counterexample.A' :=
    hGor.localization_maximal_isGorensteinLocalRing (maximalIdeal FATE_X_74_Counterexample.A)
      (IsLocalRing.maximalIdeal.isMaximal _)
  obtain ⟨n, hn⟩ := hLoc.injDim_le_infity
  exact FATE_X_74_Counterexample.ext_not_subsingleton_ge_two (max n 2) (le_max_right n 2)
    (hn (max n 2) (le_max_left n 2))

#print axioms not_gorensteinAtRegularSequence
