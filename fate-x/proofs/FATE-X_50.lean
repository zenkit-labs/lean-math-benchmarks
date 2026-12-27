import Mathlib

private lemma finsupp_degree_add {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  simp [Finsupp.degree_eq_weight_one, map_add]

private lemma homogeneousComponent_mul_isHomogeneous {σ K : Type*} [CommSemiring K]
    {f g : MvPolynomial σ K} {d n : ℕ} (hg : g.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent n (f * g) =
      if d ≤ n then MvPolynomial.homogeneousComponent (n - d) f * g else 0 := by
  classical
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with he hdn hdn
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro ab hab
    have hadd : ab.1 + ab.2 = e := Finset.mem_antidiagonal.mp hab
    have hdeg : ab.1.degree + ab.2.degree = n := by
      rw [← finsupp_degree_add, hadd, he]
    by_cases hgb : g.coeff ab.2 = 0
    · simp [hgb]
    · have hb : ab.2.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hg hgb
      have ha : ab.1.degree = n - d := by omega
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos ha]
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro ab hab
    have hadd : ab.1 + ab.2 = e := Finset.mem_antidiagonal.mp hab
    have hdeg : ab.1.degree + ab.2.degree = n := by
      rw [← finsupp_degree_add, hadd, he]
    by_cases hgb : g.coeff ab.2 = 0
    · simp [hgb]
    · have hb : ab.2.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hg hgb
      omega
  · symm
    have hhom : (MvPolynomial.homogeneousComponent (n - d) f * g).IsHomogeneous n := by
      have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous (n - d) f).mul hg
      rwa [Nat.sub_add_cancel hdn] at h1
    exact hhom.coeff_eq_zero he
  · simp

private lemma homogeneousComponent_monomial_mul {σ K : Type*} [CommSemiring K]
    (d : σ →₀ ℕ) (c : K) (p : MvPolynomial σ K) (n : ℕ) :
    MvPolynomial.homogeneousComponent n (MvPolynomial.monomial d c * p) =
      if d.degree ≤ n then MvPolynomial.monomial d c * MvPolynomial.homogeneousComponent (n - d.degree) p
      else 0 := by
  rw [mul_comm (MvPolynomial.monomial d c) p]
  have hhom : (MvPolynomial.monomial d c).IsHomogeneous d.degree :=
    MvPolynomial.isHomogeneous_monomial c rfl
  rw [homogeneousComponent_mul_isHomogeneous hhom]
  split_ifs <;> ring

private lemma finset_prod_pow_mem_ideal_pow {R : Type*} [CommRing R] {r : ℕ}
    (m : Ideal R) {x : Fin r → R} (hx : ∀ i, x i ∈ m) (d : Fin r →₀ ℕ) :
    (∏ i : Fin r, x i ^ d i) ∈ m ^ d.degree := by
  have hdeg : d.degree = ∑ i : Fin r, d i := by
    rw [Finsupp.degree]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.not_mem_support_iff.mp hi)
  rw [hdeg]
  have hgen : ∀ s : Finset (Fin r), (∏ i ∈ s, x i ^ d i) ∈ m ^ (∑ i ∈ s, d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx i) (d i)) ih
  exact hgen Finset.univ

private lemma eval_mem_ideal_pow_of_isHomogeneous {R : Type*} [CommRing R] {r : ℕ}
    (m : Ideal R) {x : Fin r → R} (hx : ∀ i, x i ∈ m)
    {F : MvPolynomial (Fin r) R} {n : ℕ} (hF : F.IsHomogeneous n) :
    MvPolynomial.eval x F ∈ m ^ n := by
  rw [MvPolynomial.eval_eq']
  apply Ideal.sum_mem
  intro d hd
  have hdeg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (MvPolynomial.mem_support_iff.mp hd)
  have hmon : (∏ i : Fin r, x i ^ d i) ∈ m ^ n := hdeg ▸ finset_prod_pow_mem_ideal_pow m hx d
  exact Ideal.mul_mem_left _ _ hmon

private lemma eval_sub_mem_ideal_pow_succ {R : Type*} [CommRing R] {r : ℕ}
    (m : Ideal R) {x : Fin r → R} (hx : ∀ i, x i ∈ m)
    {F G : MvPolynomial (Fin r) R} {n : ℕ}
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n)
    (hmap : MvPolynomial.map (Ideal.Quotient.mk m) F = MvPolynomial.map (Ideal.Quotient.mk m) G) :
    MvPolynomial.eval x F - MvPolynomial.eval x G ∈ m ^ (n + 1) := by
  rw [← map_sub (MvPolynomial.eval x)]
  have hsub : (F - G).IsHomogeneous n := by
    rw [sub_eq_add_neg]
    exact hF.add hG.neg
  rw [MvPolynomial.eval_eq']
  apply Ideal.sum_mem
  intro d hd
  have hdeg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hsub (MvPolynomial.mem_support_iff.mp hd)
  have hmon : (∏ i : Fin r, x i ^ d i) ∈ m ^ n := hdeg ▸ finset_prod_pow_mem_ideal_pow m hx d
  have hcoeff : (F - G).coeff d ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.coeff_sub, map_sub]
    have h1 := congr_arg (fun p => p.coeff d) hmap
    simp only [MvPolynomial.coeff_map] at h1
    exact sub_eq_zero.mpr h1
  rw [pow_succ']
  exact Ideal.mul_mem_mul hcoeff hmon

private lemma mem_span_range_iff_exists_sum {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (v : ι → R) (b : R) :
    b ∈ Ideal.span (Set.range v) ↔ ∃ c : ι → R, ∑ i : ι, c i * v i = b := by
  rw [Ideal.span, Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i, ?_⟩
    rw [← hc, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rfl
  · rintro ⟨c, hc⟩
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simpa [smul_eq_mul] using hc

private lemma exists_homogeneous_eval_eq {R : Type*} [CommRing R] {r : ℕ}
    (m : Ideal R) {x : Fin r → R} (hspan : Ideal.span (Set.range x) = m)
    (n : ℕ) {z : R} (hz : z ∈ m ^ n) :
    ∃ F : MvPolynomial (Fin r) R, F.IsHomogeneous n ∧ MvPolynomial.eval x F = z := by
  induction n generalizing z with
  | zero =>
    refine ⟨MvPolynomial.C z, MvPolynomial.isHomogeneous_C _ z, by simp⟩
  | succ n ih =>
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      obtain ⟨F, hF_hom, hF_eval⟩ := ih ha
      rw [← hspan, mem_span_range_iff_exists_sum] at hb
      obtain ⟨c, rfl⟩ := hb
      let G : MvPolynomial (Fin r) R := ∑ i : Fin r, MvPolynomial.C (c i) * MvPolynomial.X i
      have hG_hom : G.IsHomogeneous 1 := by
        apply MvPolynomial.IsHomogeneous.sum
        intro i _
        simpa using (MvPolynomial.isHomogeneous_C (Fin r) (c i)).mul (MvPolynomial.isHomogeneous_X R i)
      have hG_eval : MvPolynomial.eval x G = ∑ i : Fin r, c i * x i := by
        simp [G, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine ⟨F * G, hF_hom.mul hG_hom, ?_⟩
      rw [map_mul, hF_eval, hG_eval]
    · intro a b ⟨F, hF_hom, hF_eval⟩ ⟨G, hG_hom, hG_eval⟩
      exact ⟨F + G, hF_hom.add hG_hom, by rw [map_add, hF_eval, hG_eval]⟩

/--
Let \((A, \mathfrak{m}, K)\) be a complete local ring containing a field,
and suppose that \(\mathfrak{m}\) is finitely generated over \(A\). Then \(A\) is Noetherian.
-/
theorem isNoetherianRing_of_isLocalRing_of_field_inj_of_adicComplete_of_maximalIdeal_finite
    (R : Type) [CommRing R] [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (k : Type) [Field k] [Algebra k R] [NoZeroSMulDivisors k R]
    (hfg : (IsLocalRing.maximalIdeal R).FG) : IsNoetherianRing R := by
  classical
  let m : Ideal R := IsLocalRing.maximalIdeal R
  haveI : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  let K : Type := R ⧸ m
  letI : Field K := Ideal.Quotient.field m
  let q : R →+* K := Ideal.Quotient.mk m
  obtain ⟨S, hS⟩ := hfg
  let r : ℕ := S.card
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let x : Fin r → R := fun i => (e i).1
  have hrange : Set.range x = (S : Set R) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp [x]⟩
  have hspan : Ideal.span (Set.range x) = m := by rw [hrange, hS]
  have hx : ∀ i : Fin r, x i ∈ m := fun i => by
    rw [← hspan]; exact Ideal.subset_span ⟨i, rfl⟩
  let lift : K → R := fun c => if c = 0 then 0 else Quotient.out c
  have hlift_zero : lift 0 = 0 := by simp [lift]
  have hq_lift : ∀ c : K, q (lift c) = c := by
    intro c
    by_cases hc : c = 0
    · simp [lift, hc]
    · simp only [lift, hc, ↓reduceIte]
      exact Quotient.out_eq c
  let liftPoly : MvPolynomial (Fin r) K → MvPolynomial (Fin r) R :=
    fun p => ∑ d ∈ p.support, MvPolynomial.monomial d (lift (p.coeff d))
  have hliftPoly_coeff : ∀ p d, (liftPoly p).coeff d = lift (p.coeff d) := by
    intro p d
    simp only [liftPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ p.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hd h
    · have h0 : p.coeff d = 0 := MvPolynomial.not_mem_support_iff.mp hd
      rw [h0, hlift_zero]
      apply Finset.sum_eq_zero
      intro b hb
      have hne : b ≠ d := fun h => hd (h ▸ hb)
      simp [hne]
  have hmap_liftPoly : ∀ p, MvPolynomial.map q (liftPoly p) = p := by
    intro p
    ext d
    rw [MvPolynomial.coeff_map, hliftPoly_coeff, hq_lift]
  have hliftPoly_hom : ∀ {p n}, p.IsHomogeneous n → (liftPoly p).IsHomogeneous n := by
    intro p n hp d hd
    rw [hliftPoly_coeff] at hd
    have hpd : p.coeff d ≠ 0 := by
      intro h0; rw [h0, hlift_zero] at hd; exact hd rfl
    exact hp hpd
  let evalLift : MvPolynomial (Fin r) K → R := fun p => MvPolynomial.eval x (liftPoly p)
  have hevalLift_zero : evalLift 0 = 0 := by
    simp [evalLift, liftPoly]
  have hevalLift_mem : ∀ {p n}, p.IsHomogeneous n → evalLift p ∈ m ^ n := by
    intro p n hp
    exact eval_mem_ideal_pow_of_isHomogeneous m hx (hliftPoly_hom hp)
  have hevalLift_add : ∀ {p₁ p₂ n}, p₁.IsHomogeneous n → p₂.IsHomogeneous n →
      evalLift (p₁ + p₂) - (evalLift p₁ + evalLift p₂) ∈ m ^ (n + 1) := by
    intro p₁ p₂ n h1 h2
    have hF : (liftPoly (p₁ + p₂)).IsHomogeneous n := hliftPoly_hom (h1.add h2)
    have hG : (liftPoly p₁ + liftPoly p₂).IsHomogeneous n := (hliftPoly_hom h1).add (hliftPoly_hom h2)
    have hmap : MvPolynomial.map q (liftPoly (p₁ + p₂)) = MvPolynomial.map q (liftPoly p₁ + liftPoly p₂) := by
      rw [map_add, hmap_liftPoly, hmap_liftPoly, hmap_liftPoly]
    simpa [evalLift, map_add] using eval_sub_mem_ideal_pow_succ m hx hF hG hmap
  have hevalLift_mul : ∀ {p₁ p₂ n₁ n₂}, p₁.IsHomogeneous n₁ → p₂.IsHomogeneous n₂ →
      evalLift (p₁ * p₂) - evalLift p₁ * evalLift p₂ ∈ m ^ (n₁ + n₂ + 1) := by
    intro p₁ p₂ n₁ n₂ h1 h2
    have hF : (liftPoly (p₁ * p₂)).IsHomogeneous (n₁ + n₂) := hliftPoly_hom (h1.mul h2)
    have hG : (liftPoly p₁ * liftPoly p₂).IsHomogeneous (n₁ + n₂) := (hliftPoly_hom h1).mul (hliftPoly_hom h2)
    have hmap : MvPolynomial.map q (liftPoly (p₁ * p₂)) = MvPolynomial.map q (liftPoly p₁ * liftPoly p₂) := by
      rw [map_mul, hmap_liftPoly, hmap_liftPoly, hmap_liftPoly]
    simpa [evalLift, map_mul] using eval_sub_mem_ideal_pow_succ m hx hF hG hmap
  -- Now prove every ideal J of R is finitely generated
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let Lcarrier : Set (MvPolynomial (Fin r) K) :=
    { p | ∀ n : ℕ, ∃ j ∈ J ⊓ m ^ n, evalLift (MvPolynomial.homogeneousComponent n p) - j ∈ m ^ (n + 1) }
  have hL_zero : (0 : MvPolynomial (Fin r) K) ∈ Lcarrier := by
    intro n
    refine ⟨0, ⟨J.zero_mem, (m ^ n).zero_mem⟩, ?_⟩
    simp [hevalLift_zero]
  have hL_add : ∀ {p₁ p₂}, p₁ ∈ Lcarrier → p₂ ∈ Lcarrier → p₁ + p₂ ∈ Lcarrier := by
    intro p₁ p₂ h1 h2 n
    obtain ⟨j₁, ⟨hj₁J, hj₁m⟩, hdiff₁⟩ := h1 n
    obtain ⟨j₂, ⟨hj₂J, hj₂m⟩, hdiff₂⟩ := h2 n
    refine ⟨j₁ + j₂, ⟨J.add_mem hj₁J hj₂J, (m ^ n).add_mem hj₁m hj₂m⟩, ?_⟩
    rw [map_add]
    have hadd := hevalLift_add (MvPolynomial.homogeneousComponent_isHomogeneous n p₁)
      (MvPolynomial.homogeneousComponent_isHomogeneous n p₂)
    have hrew : evalLift (MvPolynomial.homogeneousComponent n p₁ + MvPolynomial.homogeneousComponent n p₂) - (j₁ + j₂) =
        (evalLift (MvPolynomial.homogeneousComponent n p₁ + MvPolynomial.homogeneousComponent n p₂) -
          (evalLift (MvPolynomial.homogeneousComponent n p₁) + evalLift (MvPolynomial.homogeneousComponent n p₂))) +
        (evalLift (MvPolynomial.homogeneousComponent n p₁) - j₁) +
        (evalLift (MvPolynomial.homogeneousComponent n p₂) - j₂) := by ring
    rw [hrew]
    exact (m ^ (n + 1)).add_mem ((m ^ (n + 1)).add_mem hadd hdiff₁) hdiff₂
  have hL_mul : ∀ (s : MvPolynomial (Fin r) K) {p}, p ∈ Lcarrier → s * p ∈ Lcarrier := by
    intro s p hp
    induction s using MvPolynomial.induction_on' with
    | h1 d c =>
      intro n
      rw [homogeneousComponent_monomial_mul]
      split_ifs with hdn
      · obtain ⟨j, ⟨hjJ, hjm⟩, hdiff⟩ := hp (n - d.degree)
        let a := evalLift (MvPolynomial.monomial d c)
        have ha_mem : a ∈ m ^ d.degree :=
          hevalLift_mem (MvPolynomial.isHomogeneous_monomial c rfl)
        refine ⟨a * j, ⟨J.mul_mem_left a hjJ, ?_⟩, ?_⟩
        · have h1 := Ideal.mul_mem_mul ha_mem hjm
          rwa [← pow_add, Nat.add_sub_of_le hdn] at h1
        · have hmul := hevalLift_mul (MvPolynomial.isHomogeneous_monomial (d := d) c rfl)
            (MvPolynomial.homogeneousComponent_isHomogeneous (n - d.degree) p)
          rw [Nat.add_sub_of_le hdn] at hmul
          have h2 : a * (evalLift (MvPolynomial.homogeneousComponent (n - d.degree) p) - j) ∈ m ^ (n + 1) := by
            have h2' := Ideal.mul_mem_mul ha_mem hdiff
            rw [← pow_add] at h2'
            have hexp : d.degree + (n - d.degree + 1) = n + 1 := by omega
            rwa [hexp] at h2'
          have hrew : evalLift (MvPolynomial.monomial d c * MvPolynomial.homogeneousComponent (n - d.degree) p) - a * j =
              (evalLift (MvPolynomial.monomial d c * MvPolynomial.homogeneousComponent (n - d.degree) p) -
                a * evalLift (MvPolynomial.homogeneousComponent (n - d.degree) p)) +
              a * (evalLift (MvPolynomial.homogeneousComponent (n - d.degree) p) - j) := by ring
          rw [hrew]
          exact (m ^ (n + 1)).add_mem hmul h2
      · refine ⟨0, ⟨J.zero_mem, (m ^ n).zero_mem⟩, ?_⟩
        simp [hevalLift_zero]
    | h2 s₁ s₂ ih₁ ih₂ =>
      rw [add_mul]
      exact hL_add ih₁ ih₂
  let L : Ideal (MvPolynomial (Fin r) K) :=
    { carrier := Lcarrier
      add_mem' := hL_add
      zero_mem' := hL_zero
      smul_mem' := fun s _ hp => hL_mul s hp }
  haveI : IsNoetherianRing (MvPolynomial (Fin r) K) := MvPolynomial.isNoetherianRing_fin
  have hL_fg : L.FG := IsNoetherian.noetherian L
  obtain ⟨T, hT⟩ := hL_fg
  -- Collect homogeneous components of generators in T
  let G : Finset (MvPolynomial (Fin r) K × ℕ) :=
    T.biUnion (fun f => (Finset.range (f.totalDegree + 1)).image (fun d => (MvPolynomial.homogeneousComponent d f, d)))
  have hG_hom : ∀ gd ∈ G, gd.1.IsHomogeneous gd.2 := by
    intro gd hgd
    rcases Finset.mem_biUnion.mp hgd with ⟨f, _, hf⟩
    rcases Finset.mem_image.mp hf with ⟨d, _, rfl⟩
    exact MvPolynomial.homogeneousComponent_isHomogeneous d f
  have hG_memL : ∀ gd ∈ G, gd.1 ∈ L := by
    intro gd hgd
    rcases Finset.mem_biUnion.mp hgd with ⟨f, hfT, hf⟩
    rcases Finset.mem_image.mp hf with ⟨d, _, rfl⟩
    have hfL : f ∈ L := by rw [← hT]; exact Ideal.subset_span hfT
    intro n
    by_cases hnd : n = d
    · subst hnd
      have hcomp : MvPolynomial.homogeneousComponent n (MvPolynomial.homogeneousComponent n f) =
          MvPolynomial.homogeneousComponent n f := by
        rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous n f)]
        simp
      rw [hcomp]
      exact hfL n
    · have hcomp : MvPolynomial.homogeneousComponent n (MvPolynomial.homogeneousComponent d f) = 0 := by
        ext e
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
        split_ifs with he
        · exact (MvPolynomial.homogeneousComponent_isHomogeneous d f).coeff_eq_zero (he.symm ▸ hnd)
        · rfl
      rw [hcomp]
      exact ⟨0, ⟨J.zero_mem, (m ^ n).zero_mem⟩, by simp [hevalLift_zero]⟩
  have hspan_G : Ideal.span (Set.range (fun i : G => i.1.1)) = L := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hG_memL i.1 i.2
    · rw [← hT, Ideal.span_le]
      intro f hfT
      have hsum : ∑ d ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent d f = f :=
        MvPolynomial.sum_homogeneousComponent f
      rw [← hsum]
      apply Ideal.sum_mem
      intro d hd
      have hmemG : (MvPolynomial.homogeneousComponent d f, d) ∈ G :=
        Finset.mem_biUnion.mpr ⟨f, hfT, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
      exact Ideal.subset_span ⟨⟨(MvPolynomial.homogeneousComponent d f, d), hmemG⟩, rfl⟩
  -- For each i : G, choose y i ∈ J ⊓ m ^ i.1.2 approximating evalLift i.1.1
  have hy_ex : ∀ i : G, ∃ y ∈ J ⊓ m ^ i.1.2, evalLift i.1.1 - y ∈ m ^ (i.1.2 + 1) := by
    intro i
    have hmem : i.1.1 ∈ L := hG_memL i.1 i.2
    have hcomp : MvPolynomial.homogeneousComponent i.1.2 i.1.1 = i.1.1 := by
      rw [MvPolynomial.homogeneousComponent_of_mem (hG_hom i.1 i.2)]
      simp
    have h1 := hmem i.1.2
    rwa [hcomp] at h1
  choose y hy_mem hy_approx using hy_ex
  -- Show J = Ideal.span (Set.range y)
  have hJ_eq : J = Ideal.span (Set.range y) := by
    apply le_antisymm
    · intro z hzJ
      -- Recursive step lemma: given r_n ∈ J ⊓ m^n, find δ : G → R
      have hstep : ∀ (n : ℕ) (rn : R), rn ∈ J → rn ∈ m ^ n →
          ∃ δ : G → R, (∀ i : G, δ i ∈ m ^ (n - i.1.2)) ∧ rn - ∑ i : G, δ i * y i ∈ m ^ (n + 1) := by
        intro n rn hrnJ hrnm
        obtain ⟨F, hF_hom, hF_eval⟩ := exists_homogeneous_eval_eq m hspan n hrnm
        let p : MvPolynomial (Fin r) K := MvPolynomial.map q F
        have hp_hom : p.IsHomogeneous n := hF_hom.map q
        have hp_approx : evalLift p - rn ∈ m ^ (n + 1) := by
          rw [← hF_eval]
          exact eval_sub_mem_ideal_pow_succ m hx (hliftPoly_hom hp_hom) hF_hom (hmap_liftPoly p)
        have hp_memL : p ∈ L := by
          intro d
          by_cases hdn : d = n
          · subst hdn
            rw [MvPolynomial.homogeneousComponent_of_mem hp_hom]
            simp only [↓reduceIte]
            exact ⟨rn, ⟨hrnJ, hrnm⟩, hp_approx⟩
          · have hcomp : MvPolynomial.homogeneousComponent d p = 0 := by
              ext e
              rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
              split_ifs with he
              · exact hp_hom.coeff_eq_zero (he.symm ▸ hdn)
              · rfl
            rw [hcomp]
            exact ⟨0, ⟨J.zero_mem, (m ^ d).zero_mem⟩, by simp [hevalLift_zero]⟩
        rw [← hspan_G, mem_span_range_iff_exists_sum] at hp_memL
        obtain ⟨h, hh⟩ := hp_memL
        have hp_eq : p = ∑ i : G, if i.1.2 ≤ n then
            MvPolynomial.homogeneousComponent (n - i.1.2) (h i) * i.1.1 else 0 := by
          have hp_self : MvPolynomial.homogeneousComponent n p = p := by
            rw [MvPolynomial.homogeneousComponent_of_mem hp_hom]; simp
          calc p = MvPolynomial.homogeneousComponent n p := hp_self.symm
            _ = MvPolynomial.homogeneousComponent n (∑ i : G, h i * i.1.1) := by rw [← hh]
            _ = ∑ i : G, MvPolynomial.homogeneousComponent n (h i * i.1.1) := by rw [map_sum]
            _ = ∑ i : G, if i.1.2 ≤ n then MvPolynomial.homogeneousComponent (n - i.1.2) (h i) * i.1.1 else 0 := by
              apply Finset.sum_congr rfl
              intro i _
              exact homogeneousComponent_mul_isHomogeneous (hG_hom i.1 i.2)
        let δ : G → R := fun i =>
          if i.1.2 ≤ n then evalLift (MvPolynomial.homogeneousComponent (n - i.1.2) (h i)) else 0
        refine ⟨δ, ?_, ?_⟩
        · intro i
          dsimp only [δ]
          split_ifs
          · exact hevalLift_mem (MvPolynomial.homogeneousComponent_isHomogeneous (n - i.1.2) (h i))
          · exact (m ^ (n - i.1.2)).zero_mem
        · -- Compare rn with evalLift p, evalLift p with ∑ δ i * evalLift i.1.1, and ∑ δ i * (evalLift i.1.1 - y i)
          let Gpoly : MvPolynomial (Fin r) R := ∑ i : G,
            if i.1.2 ≤ n then liftPoly (MvPolynomial.homogeneousComponent (n - i.1.2) (h i)) * liftPoly i.1.1 else 0
          have hGpoly_hom : Gpoly.IsHomogeneous n := by
            apply MvPolynomial.IsHomogeneous.sum
            intro i _
            split_ifs with hle
            · have h1 := (hliftPoly_hom (MvPolynomial.homogeneousComponent_isHomogeneous (n - i.1.2) (h i))).mul
                (hliftPoly_hom (hG_hom i.1 i.2))
              rwa [Nat.sub_add_cancel hle] at h1
            · exact MvPolynomial.isHomogeneous_zero _ _ n
          have hGpoly_map : MvPolynomial.map q Gpoly = p := by
            rw [hp_eq, map_sum]
            apply Finset.sum_congr rfl
            intro i _
            split_ifs
            · rw [map_mul, hmap_liftPoly, hmap_liftPoly]
            · rw [map_zero]
          have hGpoly_eval : MvPolynomial.eval x Gpoly = ∑ i : G, δ i * evalLift i.1.1 := by
            simp only [Gpoly, map_sum]
            apply Finset.sum_congr rfl
            intro i _
            dsimp only [δ]
            split_ifs
            · rw [map_mul]
            · simp
          have hdiff1 : evalLift p - ∑ i : G, δ i * evalLift i.1.1 ∈ m ^ (n + 1) := by
            rw [← hGpoly_eval]
            exact eval_sub_mem_ideal_pow_succ m hx (hliftPoly_hom hp_hom) hGpoly_hom
              ((hmap_liftPoly p).trans hGpoly_map.symm)
          have hdiff2 : ∑ i : G, δ i * (evalLift i.1.1 - y i) ∈ m ^ (n + 1) := by
            apply Ideal.sum_mem
            intro i _
            dsimp only [δ]
            split_ifs with hle
            · have h1 : evalLift (MvPolynomial.homogeneousComponent (n - i.1.2) (h i)) ∈ m ^ (n - i.1.2) :=
                hevalLift_mem (MvPolynomial.homogeneousComponent_isHomogeneous (n - i.1.2) (h i))
              have h2 := Ideal.mul_mem_mul h1 (hy_approx i)
              rw [← pow_add] at h2
              have hexp : n - i.1.2 + (i.1.2 + 1) = n + 1 := by omega
              rwa [hexp] at h2
            · simp
          have hrew : rn - ∑ i : G, δ i * y i =
              -(evalLift p - rn) + (evalLift p - ∑ i : G, δ i * evalLift i.1.1) +
              ∑ i : G, δ i * (evalLift i.1.1 - y i) := by
            have hsum_sub : ∑ i : G, δ i * (evalLift i.1.1 - y i) =
                (∑ i : G, δ i * evalLift i.1.1) - (∑ i : G, δ i * y i) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _; ring
            rw [hsum_sub]
            ring
          rw [hrew]
          exact (m ^ (n + 1)).add_mem ((m ^ (n + 1)).add_mem ((m ^ (n + 1)).neg_mem hp_approx) hdiff1) hdiff2
      -- Build sequence a : ℕ → (G → R) by recursion
      let stepδ : (n : ℕ) → (a : G → R) → (z - ∑ i : G, a i * y i ∈ m ^ n) →
          { δ : G → R // (∀ i : G, δ i ∈ m ^ (n - i.1.2)) ∧
            (z - ∑ i : G, a i * y i) - ∑ i : G, δ i * y i ∈ m ^ (n + 1) } :=
        fun n a ha =>
          have hrnJ : z - ∑ i : G, a i * y i ∈ J :=
            J.sub_mem hzJ (Ideal.sum_mem J fun i _ => J.mul_mem_left _ (hy_mem i).1)
          ⟨Classical.choose (hstep n (z - ∑ i : G, a i * y i) hrnJ ha),
           Classical.choose_spec (hstep n (z - ∑ i : G, a i * y i) hrnJ ha)⟩
      let seq : ∀ n : ℕ, { a : G → R // z - ∑ i : G, a i * y i ∈ m ^ n } :=
        Nat.rec
          ⟨fun _ => 0, by simp⟩
          (fun n prev =>
            let d := stepδ n prev.1 prev.2
            ⟨fun i => prev.1 i + d.1 i, by
              have hrew : z - ∑ i : G, (prev.1 i + d.1 i) * y i =
                  (z - ∑ i : G, prev.1 i * y i) - ∑ i : G, d.1 i * y i := by
                have : ∑ i : G, (prev.1 i + d.1 i) * y i =
                    (∑ i : G, prev.1 i * y i) + ∑ i : G, d.1 i * y i := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro i _; ring
                rw [this]; ring
              rw [hrew]
              exact d.2.2⟩)
      have hseq_step : ∀ (n : ℕ) (i : G), (seq (n + 1)).1 i - (seq n).1 i ∈ m ^ (n - i.1.2) := by
        intro n i
        change (seq n).1 i + (stepδ n (seq n).1 (seq n).2).1 i - (seq n).1 i ∈ m ^ (n - i.1.2)
        rw [add_sub_cancel_left]
        exact (stepδ n (seq n).1 (seq n).2).2.1 i
      let D : ℕ := Finset.univ.sup (fun i : G => i.1.2)
      have hD_le : ∀ i : G, i.1.2 ≤ D := fun i => Finset.le_sup (f := fun i : G => i.1.2) (Finset.mem_univ i)
      -- Use completeness of R for each coordinate i : G
      have hc_ex : ∀ i : G, ∃ c : R, ∀ n : ℕ, (seq (n + D)).1 i - c ∈ m ^ n := by
        intro i
        let f : ℕ → R := fun n => (seq (n + D)).1 i
        have hcauchy : ∀ {k l : ℕ}, k ≤ l → f k ≡ f l [SMOD (m ^ k • (⊤ : Submodule R R))] := by
          intro k l hkl
          rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
          induction l, hkl using Nat.le_induction with
          | base => simp
          | succ l hkl ih =>
            have h1 : f l - f (l + 1) ∈ m ^ k := by
              have hstep_l : f (l + 1) - f l ∈ m ^ (l + D - i.1.2) := by
                have hrew : l + 1 + D = l + D + 1 := by omega
                dsimp only [f]
                rw [hrew]
                exact hseq_step (l + D) i
              have hDi : i.1.2 ≤ D := hD_le i
              have hle : k ≤ l + D - i.1.2 := by omega
              have hmem : f (l + 1) - f l ∈ m ^ k := Ideal.pow_le_pow_right hle hstep_l
              simpa using (m ^ k).neg_mem hmem
            have hrew : f k - f (l + 1) = (f k - f l) + (f l - f (l + 1)) := by ring
            rw [hrew]
            exact (m ^ k).add_mem ih h1
        obtain ⟨c, hc⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete m R) hcauchy
        refine ⟨c, fun n => ?_⟩
        have hn := hc n
        rwa [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hn
      choose c hc using hc_ex
      -- Show z = ∑ i : G, c i * y i using Hausdorffness
      have hzeq : z - ∑ i : G, c i * y i = 0 := by
        apply IsHausdorff.haus (inferInstance : IsHausdorff m R)
        intro n
        rw [smul_eq_mul, Ideal.mul_top, SModEq.zero]
        have h1 : z - ∑ i : G, (seq (n + D)).1 i * y i ∈ m ^ n :=
          Ideal.pow_le_pow_right (Nat.le_add_right n D) (seq (n + D)).2
        have h2 : ∑ i : G, ((seq (n + D)).1 i - c i) * y i ∈ m ^ n := by
          apply Ideal.sum_mem
          intro i _
          exact Ideal.mul_mem_right (y i) (m ^ n) (hc i n)
        have hrew : z - ∑ i : G, c i * y i =
            (z - ∑ i : G, (seq (n + D)).1 i * y i) + ∑ i : G, ((seq (n + D)).1 i - c i) * y i := by
          have : ∑ i : G, ((seq (n + D)).1 i - c i) * y i =
              (∑ i : G, (seq (n + D)).1 i * y i) - ∑ i : G, c i * y i := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
          rw [this]; ring
        rw [hrew]
        exact (m ^ n).add_mem h1 h2
      have hz_sum : z = ∑ i : G, c i * y i := sub_eq_zero.mp hzeq
      rw [hz_sum]
      exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hy_mem i).1
  rw [hJ_eq]
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
