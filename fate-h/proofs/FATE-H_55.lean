import Mathlib

open IntermediateField

private lemma two_ne_zero_of_not_charP {K : Type} [Field K] (hK : ¬ CharP K 2) : (2 : K) ≠ 0 := by
  intro h2
  apply hK
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    have hmod : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    have hcast : ((n % 2 : ℕ) : K) = 0 := by
      have := congrArg (Nat.cast (R := K)) hmod
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add] at this
      rw [← this, hn]
    have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    interval_cases h : n % 2
    · exact Nat.dvd_of_mod_eq_zero h
    · simp at hcast
  · rintro ⟨k, rfl⟩
    simp [h2]

private lemma kleinFour_to_exists {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (h2K : (2 : K) ≠ 0) (hV : IsKleinFour (L ≃ₐ[K] L)) :
    ∃ a b : Kˣ, ∃ x y : L, x ^ 2 = algebraMap K L a.1 ∧ y ^ 2 = algebraMap K L b.1 ∧
    K⟮x, y⟯ = ⊤ ∧ ¬IsSquare a ∧ ¬IsSquare b ∧ ¬IsSquare (a / b) := by
  classical
  have h2L : (2 : L) ≠ 0 := by
    intro h2
    apply h2K
    apply (algebraMap K L).injective
    rw [map_ofNat, map_zero]
    exact h2
  have hneg_ne : ∀ z : L, z ≠ 0 → -z ≠ z := by
    intro z hz heq
    apply hz
    have h2z : (2 : L) * z = 0 := by
      calc (2 : L) * z = z + z := two_mul z
        _ = z + -z := by rw [heq]
        _ = 0 := add_neg_cancel z
    exact (mul_eq_zero.mp h2z).resolve_left h2L
  haveI : IsKleinFour (L ≃ₐ[K] L) := hV
  haveI : Finite (L ≃ₐ[K] L) := inferInstance
  haveI : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  haveI : Algebra.IsIntegral K L := ⟨IsGalois.integral K⟩
  haveI : FiniteDimensional K L := by
    haveI : T2Space (L ≃ₐ[K] L) := krullTopology_t2
    have hopen : IsOpen ((⊤ : IntermediateField K L).fixingSubgroup.carrier) :=
      isOpen_discrete _
    have hfinTop : FiniteDimensional K (⊤ : IntermediateField K L) :=
      (InfiniteGalois.isOpen_iff_finite (⊤ : IntermediateField K L)).mp hopen
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv
  have hcardG : Fintype.card (L ≃ₐ[K] L) = 4 := IsKleinFour.card_four'
  have hself : ∀ g : L ≃ₐ[K] L, g * g = 1 := IsKleinFour.mul_self
  have hcomm : ∀ g h : L ≃ₐ[K] L, g * h = h * g := by
    intro g h
    calc g * h = g * h * 1 := (mul_one _).symm
      _ = g * h * (h * g * (h * g)) := by rw [hself (h * g)]
      _ = g * (h * h) * g * (h * g) := by group
      _ = g * 1 * g * (h * g) := by rw [hself h]
      _ = (g * g) * (h * g) := by group
      _ = h * g := by rw [hself g, one_mul]
  obtain ⟨σ, hσ1⟩ : ∃ σ : L ≃ₐ[K] L, σ ≠ 1 := by
    have hgt : 1 < Fintype.card (L ≃ₐ[K] L) := by omega
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hgt
    by_cases ha : a = 1
    · exact ⟨b, by rwa [← ha, ne_comm]⟩
    · exact ⟨a, ha⟩
  obtain ⟨τ, hτ1, hτσ⟩ : ∃ τ : L ≃ₐ[K] L, τ ≠ 1 ∧ τ ≠ σ := by
    have hcard2 : ({1, σ} : Finset (L ≃ₐ[K] L)).card ≤ 2 :=
      (Finset.card_insert_le 1 {σ}).trans (by simp)
    have hne : (Finset.univ \ ({1, σ} : Finset (L ≃ₐ[K] L))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (L ≃ₐ[K] L)) ⊆ {1, σ} :=
        Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hcardG] at hle
      omega
    obtain ⟨τ, hτmem⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hτmem
    exact ⟨τ, hτmem.2.1, hτmem.2.2⟩
  have huniv : ({σ * τ, σ, τ, (1 : L ≃ₐ[K] L)} : Finset (L ≃ₐ[K] L)) = Finset.univ :=
    IsKleinFour.eq_finset_univ hσ1 hτ1 hτσ.symm
  have hforallG : ∀ g : L ≃ₐ[K] L, g = σ * τ ∨ g = σ ∨ g = τ ∨ g = 1 := by
    intro g
    have hg : g ∈ ({σ * τ, σ, τ, (1 : L ≃ₐ[K] L)} : Finset (L ≃ₐ[K] L)) := by
      rw [huniv]; exact Finset.mem_univ g
    simpa [Finset.mem_insert, Finset.mem_singleton] using hg
  let H₁ : Subgroup (L ≃ₐ[K] L) :=
    { carrier := {1, σ}
      mul_mem' := by
        intro g₁ g₂ h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · simp
        · simp [h2]
        · simp [h1]
        · simp [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2, hself σ]
      one_mem' := by simp
      inv_mem' := by
        intro g hg
        rcases hg with rfl | hg
        · simp
        · simp [hg, IsKleinFour.inv_eq_self] }
  let H₂ : Subgroup (L ≃ₐ[K] L) :=
    { carrier := {1, τ}
      mul_mem' := by
        intro g₁ g₂ h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · simp
        · simp [h2]
        · simp [h1]
        · simp [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2, hself τ]
      one_mem' := by simp
      inv_mem' := by
        intro g hg
        rcases hg with rfl | hg
        · simp
        · simp [hg, IsKleinFour.inv_eq_self] }
  have hτ_not_H₁ : τ ∉ H₁ := by
    change τ ∉ ({1, σ} : Set (L ≃ₐ[K] L))
    simp [hτ1, hτσ]
  have hσ_not_H₂ : σ ∉ H₂ := by
    change σ ∉ ({1, τ} : Set (L ≃ₐ[K] L))
    simp [hσ1, hτσ.symm]
  obtain ⟨u, huE₁, hτu⟩ : ∃ u ∈ fixedField H₁, τ u ≠ u := by
    by_contra! hall
    apply hτ_not_H₁
    rw [← IntermediateField.fixingSubgroup_fixedField H₁]
    exact (_root_.mem_fixingSubgroup_iff (L ≃ₐ[K] L)).mpr hall
  obtain ⟨v, hvE₂, hσv⟩ : ∃ v ∈ fixedField H₂, σ v ≠ v := by
    by_contra! hall
    apply hσ_not_H₂
    rw [← IntermediateField.fixingSubgroup_fixedField H₂]
    exact (_root_.mem_fixingSubgroup_iff (L ≃ₐ[K] L)).mpr hall
  have hσu : σ u = u := (mem_fixedField_iff H₁ u).mp huE₁ σ (by change σ ∈ ({1, σ} : Set _); simp)
  have hτv : τ v = v := (mem_fixedField_iff H₂ v).mp hvE₂ τ (by change τ ∈ ({1, τ} : Set _); simp)
  let x : L := u - τ u
  let y : L := v - σ v
  have hx0 : x ≠ 0 := sub_ne_zero.mpr hτu.symm
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hσv.symm
  have hσx : σ x = x := by
    dsimp only [x]
    rw [map_sub, hσu]
    have : σ (τ u) = τ u := by
      calc σ (τ u) = (σ * τ) u := rfl
        _ = (τ * σ) u := by rw [hcomm]
        _ = τ (σ u) := rfl
        _ = τ u := by rw [hσu]
    rw [this]
  have hτx : τ x = -x := by
    dsimp only [x]
    rw [map_sub]
    have : τ (τ u) = u := by
      calc τ (τ u) = (τ * τ) u := rfl
        _ = (1 : L ≃ₐ[K] L) u := by rw [hself τ]
        _ = u := rfl
    rw [this, neg_sub]
  have hτy : τ y = y := by
    dsimp only [y]
    rw [map_sub, hτv]
    have : τ (σ v) = σ v := by
      calc τ (σ v) = (τ * σ) v := rfl
        _ = (σ * τ) v := by rw [hcomm]
        _ = σ (τ v) := rfl
        _ = σ v := by rw [hτv]
    rw [this]
  have hσy : σ y = -y := by
    dsimp only [y]
    rw [map_sub]
    have : σ (σ v) = v := by
      calc σ (σ v) = (σ * σ) v := rfl
        _ = (1 : L ≃ₐ[K] L) v := by rw [hself σ]
        _ = v := rfl
    rw [this, neg_sub]
  have hx2_bot : x ^ 2 ∈ (⊥ : IntermediateField K L) := by
    rw [← InfiniteGalois.fixedField_bot, mem_fixedField_iff]
    intro g _
    rcases hforallG g with rfl | rfl | rfl | rfl
    · change σ (τ (x ^ 2)) = x ^ 2
      rw [map_pow, map_pow, hτx, map_neg, hσx, neg_sq]
    · rw [map_pow, hσx]
    · rw [map_pow, hτx, neg_sq]
    · simp
  have hy2_bot : y ^ 2 ∈ (⊥ : IntermediateField K L) := by
    rw [← InfiniteGalois.fixedField_bot, mem_fixedField_iff]
    intro g _
    rcases hforallG g with rfl | rfl | rfl | rfl
    · change σ (τ (y ^ 2)) = y ^ 2
      rw [map_pow, map_pow, hτy, hσy, neg_sq]
    · rw [map_pow, hσy, neg_sq]
    · rw [map_pow, hτy]
    · simp
  obtain ⟨a0, ha0⟩ := IntermediateField.mem_bot.mp hx2_bot
  obtain ⟨b0, hb0⟩ := IntermediateField.mem_bot.mp hy2_bot
  have ha0_ne : a0 ≠ 0 := by
    intro h0
    apply pow_ne_zero 2 hx0
    rw [← ha0, h0, map_zero]
  have hb0_ne : b0 ≠ 0 := by
    intro h0
    apply pow_ne_zero 2 hy0
    rw [← hb0, h0, map_zero]
  let a : Kˣ := Units.mk0 a0 ha0_ne
  let b : Kˣ := Units.mk0 b0 hb0_ne
  refine ⟨a, b, x, y, ha0.symm, hb0.symm, ?_, ?_, ?_, ?_⟩
  · rw [← IsGalois.fixedField_fixingSubgroup K⟮x, y⟯]
    have hfix : K⟮x, y⟯.fixingSubgroup = ⊥ := by
      ext g
      simp only [Subgroup.mem_bot]
      constructor
      · intro hg
        have hgx : g x = x := (_root_.mem_fixingSubgroup_iff (L ≃ₐ[K] L)).mp hg x
          (subset_adjoin K {x, y} (by simp))
        have hgy : g y = y := (_root_.mem_fixingSubgroup_iff (L ≃ₐ[K] L)).mp hg y
          (subset_adjoin K {x, y} (by simp))
        rcases hforallG g with rfl | rfl | rfl | rfl
        · exfalso
          have : (σ * τ) x = -x := by
            change σ (τ x) = -x
            rw [hτx, map_neg, hσx]
          exact hneg_ne x hx0 (this.symm.trans hgx)
        · exfalso
          exact hneg_ne y hy0 (hσy.symm.trans hgy)
        · exfalso
          exact hneg_ne x hx0 (hτx.symm.trans hgx)
        · rfl
      · rintro rfl
        exact Subgroup.one_mem _
    rw [hfix]
    ext z
    simp [mem_fixedField_iff]
  · rintro ⟨c, hc⟩
    have hsq : x ^ 2 = (algebraMap K L c.1) ^ 2 := by
      rw [← ha0, ← map_pow, sq]
      exact congrArg (algebraMap K L) (congrArg Units.val hc)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hxc | hxc
    · have hτx' : τ x = x := by rw [hxc, AlgEquiv.commutes]
      exact hneg_ne x hx0 (hτx.symm.trans hτx')
    · have hτx' : τ x = x := by rw [hxc, map_neg, AlgEquiv.commutes]
      exact hneg_ne x hx0 (hτx.symm.trans hτx')
  · rintro ⟨c, hc⟩
    have hsq : y ^ 2 = (algebraMap K L c.1) ^ 2 := by
      rw [← hb0, ← map_pow, sq]
      exact congrArg (algebraMap K L) (congrArg Units.val hc)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hyc | hyc
    · have hσy' : σ y = y := by rw [hyc, AlgEquiv.commutes]
      exact hneg_ne y hy0 (hσy.symm.trans hσy')
    · have hσy' : σ y = y := by rw [hyc, map_neg, AlgEquiv.commutes]
      exact hneg_ne y hy0 (hσy.symm.trans hσy')
  · rintro ⟨c, hc⟩
    have habc : a0 = b0 * (c.1 * c.1) := by
      have hval : a0 / b0 = c.1 * c.1 := by
        have := congrArg Units.val hc
        simpa [a, b, Units.val_div_eq_div_val, Units.val_mul] using this
      calc a0 = (a0 / b0) * b0 := (div_mul_cancel₀ a0 hb0_ne).symm
        _ = (c.1 * c.1) * b0 := by rw [hval]
        _ = b0 * (c.1 * c.1) := mul_comm _ _
    have hsq : x ^ 2 = (algebraMap K L c.1 * y) ^ 2 := by
      rw [mul_pow, ← ha0, ← hb0, habc, map_mul, map_mul]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hxy | hxy
    · have hσx' : σ x = -x := by
        rw [hxy, map_mul, AlgEquiv.commutes, hσy, mul_neg]
      exact hneg_ne x hx0 (hσx'.symm.trans hσx)
    · have hσx' : σ x = -x := by
        rw [hxy, map_neg, map_mul, AlgEquiv.commutes, hσy, mul_neg, neg_neg]
      exact hneg_ne x hx0 (hσx'.symm.trans hσx)

private lemma finrank_adjoin_sq {F E : Type} [Field F] [Field E] [Algebra F E]
    {z : E} {c : F} (hz2 : z ^ 2 = algebraMap F E c) (hz_not : z ∉ (⊥ : IntermediateField F E)) :
    Module.finrank F F⟮z⟯ = 2 := by
  have hz_int : IsIntegral F z := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C c, Polynomial.monic_X_pow_sub_C c (by norm_num), ?_⟩
    simp [hz2]
  rw [IntermediateField.adjoin.finrank hz_int]
  have hdvd : minpoly F z ∣ Polynomial.X ^ 2 - Polynomial.C c :=
    minpoly.dvd F z (by simp [hz2])
  have hne0 : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial F) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C c (by norm_num)).ne_zero
  have hle : (minpoly F z).natDegree ≤ 2 := by
    calc (minpoly F z).natDegree ≤ (Polynomial.X ^ 2 - Polynomial.C c).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd hne0
      _ = 2 := Polynomial.natDegree_X_pow_sub_C
  have hpos : 0 < (minpoly F z).natDegree := minpoly.natDegree_pos hz_int
  have hne1 : (minpoly F z).natDegree ≠ 1 := by
    intro h1
    have hfin1 : Module.finrank F F⟮z⟯ = 1 := by
      rw [IntermediateField.adjoin.finrank hz_int, h1]
    have hbot : F⟮z⟯ = ⊥ := (IntermediateField.finrank_eq_one_iff).mp hfin1
    apply hz_not
    rw [← hbot]
    exact mem_adjoin_simple_self F z
  omega

private lemma mem_adjoin_simple_sq {K L : Type} [Field K] [Field L] [Algebra K L]
    {a : Kˣ} {x : L} (hx2 : x ^ 2 = algebraMap K L a.1) (hna : ¬IsSquare a)
    {z : L} (hz : z ∈ K⟮x⟯) :
    ∃ u v : K, z = algebraMap K L u + algebraMap K L v * x := by
  have hS_ne : ∀ u v : K, algebraMap K L u + algebraMap K L v * x ≠ 0 →
      u ^ 2 - v ^ 2 * a.1 ≠ 0 := by
    intro u v huv hd
    by_cases hv : v = 0
    · subst hv
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, sq_eq_zero_iff] at hd
      subst hd
      simp at huv
    · apply hna
      have hu2 : u ^ 2 = v ^ 2 * a.1 := sub_eq_zero.mp hd
      have hsq : (u / v) * (u / v) = a.1 := by
        rw [← sq, div_pow, hu2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hv)]
      have huv0 : u / v ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hsq
        exact a.ne_zero hsq.symm
      exact ⟨Units.mk0 (u / v) huv0, Units.ext hsq.symm⟩
  let S : IntermediateField K L :=
    { carrier := {w | ∃ u v : K, w = algebraMap K L u + algebraMap K L v * x}
      add_mem' := by
        rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
        exact ⟨u₁ + u₂, v₁ + v₂, by simp [map_add]; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
        refine ⟨u₁ * u₂ + v₁ * v₂ * a.1, u₁ * v₂ + v₁ * u₂, ?_⟩
        have hcalc : (algebraMap K L u₁ + algebraMap K L v₁ * x) *
            (algebraMap K L u₂ + algebraMap K L v₂ * x) =
            algebraMap K L u₁ * algebraMap K L u₂ +
            algebraMap K L v₁ * algebraMap K L v₂ * x ^ 2 +
            (algebraMap K L u₁ * algebraMap K L v₂ +
            algebraMap K L v₁ * algebraMap K L u₂) * x := by ring
        rw [hcalc, hx2]
        simp only [map_add, map_mul]
      one_mem' := ⟨1, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨u, v, rfl⟩
        by_cases h0 : algebraMap K L u + algebraMap K L v * x = 0
        · rw [h0, inv_zero]
          exact ⟨0, 0, by simp⟩
        · have hd : u ^ 2 - v ^ 2 * a.1 ≠ 0 := hS_ne u v h0
          set d := u ^ 2 - v ^ 2 * a.1
          refine ⟨u / d, -v / d, ?_⟩
          symm
          apply eq_inv_of_mul_eq_one_right
          have hcalc : (algebraMap K L u + algebraMap K L v * x) *
              (algebraMap K L (u / d) + algebraMap K L (-v / d) * x) =
              algebraMap K L u * algebraMap K L (u / d) +
              algebraMap K L v * algebraMap K L (-v / d) * x ^ 2 +
              (algebraMap K L u * algebraMap K L (-v / d) +
                algebraMap K L v * algebraMap K L (u / d)) * x := by ring
          rw [hcalc, hx2, ← map_mul, ← map_mul, ← map_mul, ← map_add,
            ← map_mul, ← map_mul, ← map_add]
          have h1 : u * (u / d) + v * (-v / d) * a.1 = 1 := by
            rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, ← add_div]
            rw [div_eq_one_iff_eq hd]
            dsimp only [d]; ring
          have h2 : u * (-v / d) + v * (u / d) = 0 := by
            rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
            have hnum : u * -v + v * u = 0 := by ring
            rw [hnum, zero_div]
          rw [h1, h2, map_one, map_zero, zero_mul, add_zero]
      algebraMap_mem' := fun c => ⟨c, 0, by simp⟩ }
  have hle : K⟮x⟯ ≤ S := adjoin_simple_le_iff.mpr ⟨0, 1, by simp⟩
  exact hle hz

private lemma exists_to_kleinFour {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (h2K : (2 : K) ≠ 0)
    (h : ∃ a b : Kˣ, ∃ x y : L, x ^ 2 = algebraMap K L a.1 ∧ y ^ 2 = algebraMap K L b.1 ∧
      K⟮x, y⟯ = ⊤ ∧ ¬IsSquare a ∧ ¬IsSquare b ∧ ¬IsSquare (a / b)) :
    IsKleinFour (L ≃ₐ[K] L) := by
  classical
  rcases h with ⟨a, b, x, y, hx2, hy2, htop, hna, hnb, hnab⟩
  have hx_int : IsIntegral K x :=
    ⟨Polynomial.X ^ 2 - Polynomial.C a.1, Polynomial.monic_X_pow_sub_C a.1 (by norm_num),
      by simp [hx2]⟩
  have hy_int : IsIntegral K y :=
    ⟨Polynomial.X ^ 2 - Polynomial.C b.1, Polynomial.monic_X_pow_sub_C b.1 (by norm_num),
      by simp [hy2]⟩
  haveI hfinTop : FiniteDimensional K K⟮x, y⟯ :=
    IntermediateField.finiteDimensional_adjoin (S := ({x, y} : Set L)) (by
      intro z hz
      rcases hz with hz | hz
      · rw [hz]; exact hx_int
      · rw [hz]; exact hy_int)
  haveI : FiniteDimensional K L := by
    rw [htop] at hfinTop
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv
  have hx_not_K : x ∉ (⊥ : IntermediateField K L) := by
    intro hmem
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    have hc2 : c * c = a.1 := by
      apply (algebraMap K L).injective
      rw [map_mul, hc, ← sq, hx2]
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc2
      exact a.ne_zero hc2.symm
    exact hna ⟨Units.mk0 c hc0, Units.ext hc2.symm⟩
  have hfinx : Module.finrank K K⟮x⟯ = 2 := finrank_adjoin_sq hx2 hx_not_K
  have hy_not_Kx : y ∉ K⟮x⟯ := by
    intro hyKx
    obtain ⟨u, v, huv⟩ := mem_adjoin_simple_sq hx2 hna hyKx
    have hsq : algebraMap K L b.1 =
        algebraMap K L (u ^ 2 + v ^ 2 * a.1) + algebraMap K L (2 * u * v) * x := by
      rw [← hy2, huv]
      have hcalc : (algebraMap K L u + algebraMap K L v * x) ^ 2 =
          algebraMap K L u ^ 2 + algebraMap K L v ^ 2 * x ^ 2 +
          (2 * algebraMap K L u * algebraMap K L v) * x := by ring
      rw [hcalc, hx2]
      simp only [map_add, map_mul, map_pow, map_ofNat]
    have h2uv : 2 * u * v = 0 := by
      by_contra hne
      apply hx_not_K
      refine IntermediateField.mem_bot.mpr ⟨(b.1 - (u ^ 2 + v ^ 2 * a.1)) / (2 * u * v), ?_⟩
      have hneL : algebraMap K L (2 * u * v) ≠ 0 := by
        intro h0
        exact hne ((algebraMap K L).injective (by simpa using h0))
      rw [map_div₀, map_sub]
      apply (div_eq_iff hneL).mpr
      rw [hsq]
      ring
    have huv0 : u = 0 ∨ v = 0 := by
      have h1 : (2 : K) * (u * v) = 0 := by rw [← mul_assoc]; exact h2uv
      exact mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2K)
    rcases huv0 with rfl | rfl
    · have hba : b.1 = v ^ 2 * a.1 := by
        apply (algebraMap K L).injective
        simpa using hsq
      have hv0 : v ≠ 0 := by
        intro h0
        rw [h0] at hba
        simp at hba
      apply hnab
      have hsq' : v⁻¹ * v⁻¹ = a.1 / b.1 := by
        rw [hba, ← sq, inv_pow, mul_comm (v ^ 2) a.1, div_mul_eq_div_div, div_self a.ne_zero,
          one_div]
      refine ⟨Units.mk0 v⁻¹ (inv_ne_zero hv0), ?_⟩
      ext
      simpa [Units.val_div_eq_div_val, Units.val_mul] using hsq'.symm
    · have hbu : b.1 = u ^ 2 := by
        apply (algebraMap K L).injective
        simpa using hsq
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0] at hbu
        simp at hbu
      apply hnb
      refine ⟨Units.mk0 u hu0, ?_⟩
      ext
      simpa [sq] using hbu
  have hy_not_botE : y ∉ (⊥ : IntermediateField K⟮x⟯ L) := by
    intro hmem
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    exact hy_not_Kx (hc ▸ c.2)
  have hy2E : y ^ 2 = algebraMap K⟮x⟯ L (algebraMap K K⟮x⟯ b.1) := by
    rw [← IsScalarTower.algebraMap_apply K K⟮x⟯ L, hy2]
  have hfinEy : Module.finrank K⟮x⟯ (K⟮x⟯)⟮y⟯ = 2 :=
    finrank_adjoin_sq hy2E hy_not_botE
  have hEy_top : (K⟮x⟯)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ K⟮x, y⟯ := by rw [htop]; trivial
    have hle : K⟮x, y⟯ ≤ ((K⟮x⟯)⟮y⟯).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with hw | hw
      · rw [hw]
        exact ((K⟮x⟯)⟮y⟯).algebraMap_mem ⟨x, mem_adjoin_simple_self K x⟩
      · rw [hw]
        exact mem_adjoin_simple_self K⟮x⟯ y
    exact hle hz
  have hfinEL : Module.finrank K⟮x⟯ L = 2 := by
    rw [← hfinEy, hEy_top]
    exact LinearEquiv.finrank_eq
      (IntermediateField.topEquiv (F := K⟮x⟯) (E := L)).symm.toLinearEquiv
  have hfinKL : Module.finrank K L = 4 := by
    rw [← Module.finrank_mul_finrank K K⟮x⟯ L, hfinx, hfinEL]
  have hcard : Nat.card (L ≃ₐ[K] L) = 4 := by
    rw [Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L, hfinKL]
  have hpow2 : ∀ g : L ≃ₐ[K] L, g ^ 2 = 1 := by
    intro g
    have hgx : (g ^ 2) x = x := by
      have hsq : (g x) ^ 2 = x ^ 2 := by rw [← map_pow, hx2, AlgEquiv.commutes]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
      · change g (g x) = x; rw [h1, h1]
      · change g (g x) = x; rw [h1, map_neg, h1, neg_neg]
    have hgy : (g ^ 2) y = y := by
      have hsq : (g y) ^ 2 = y ^ 2 := by rw [← map_pow, hy2, AlgEquiv.commutes]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
      · change g (g y) = y; rw [h1, h1]
      · change g (g y) = y; rw [h1, map_neg, h1, neg_neg]
    let F : IntermediateField K L :=
      { carrier := {z : L | (g ^ 2) z = z}
        add_mem' := fun {u v} hu hv => by
          change (g ^ 2) u = u at hu
          change (g ^ 2) v = v at hv
          change (g ^ 2) (u + v) = u + v
          rw [map_add, hu, hv]
        zero_mem' := map_zero _
        mul_mem' := fun {u v} hu hv => by
          change (g ^ 2) u = u at hu
          change (g ^ 2) v = v at hv
          change (g ^ 2) (u * v) = u * v
          rw [map_mul, hu, hv]
        one_mem' := map_one _
        inv_mem' := fun {u} hu => by
          change (g ^ 2) u = u at hu
          change (g ^ 2) u⁻¹ = u⁻¹
          rw [map_inv₀, hu]
        algebraMap_mem' := fun c => (g ^ 2).commutes c }
    have hle : K⟮x, y⟯ ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with hz | hz
      · rw [hz]; exact hgx
      · rw [hz]; exact hgy
    ext z
    exact hle (by rw [htop]; trivial)
  refine ⟨hcard, ?_⟩
  have hdvd : Monoid.exponent (L ≃ₐ[K] L) ∣ 2 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hpow2
  have hne1 : Monoid.exponent (L ≃ₐ[K] L) ≠ 1 := by
    intro h1
    have hall1 : ∀ g : L ≃ₐ[K] L, g = 1 := fun g => by
      simpa [h1] using Monoid.pow_exponent_eq_one g
    have hsub : Subsingleton (L ≃ₐ[K] L) := ⟨fun a b => by rw [hall1 a, hall1 b]⟩
    have hle1 : Nat.card (L ≃ₐ[K] L) ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd h1 hne1
  · exact h2

/--
Let $K$ be a field with $\operatorname{char}(K) \neq 2$. Consider a Galois extension $L/K$.
Show that $\operatorname{Gal}(L/K) \cong (\mathbb{Z}/2\mathbb{Z})^2$ if and only if
the extensions $L/K$ has the form $L = K(\sqrt{a}, \sqrt{b})$ for $a, b \in K^\times$ such that
$a$, $b$, and $a/b$ are nonsquares in $K^\times$.
-/
theorem exists_pow_two_eq_algebraMap_and_adjoin_eq_top {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (hK : ¬ CharP K 2) : IsKleinFour (L ≃ₐ[K] L) ↔
    ∃ a b : Kˣ, ∃ x y : L, x ^ 2 = algebraMap K L a.1 ∧ y ^ 2 = algebraMap K L b.1 ∧
    K⟮x, y⟯ = ⊤ ∧ ¬IsSquare a ∧ ¬IsSquare b ∧ ¬IsSquare (a / b) :=
  ⟨kleinFour_to_exists (two_ne_zero_of_not_charP hK),
   exists_to_kleinFour (two_ne_zero_of_not_charP hK)⟩
