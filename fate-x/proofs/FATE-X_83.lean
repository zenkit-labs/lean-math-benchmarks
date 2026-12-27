import Mathlib

open IsLocalRing

/-- A commutative local noetherian ring $R$ is regular if $\dim m/m^2 = \dim R$. -/
class IsRegularLocalRing (R : Type) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R where
  reg : Module.finrank (ResidueField R) (CotangentSpace R) = ringKrullDim R

/-! ### Part 1: Krull's Principal Ideal Theorem & Altitude Theorem -/

private lemma krull_principal_ideal_local {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (x : R) (hmin : maximalIdeal R ∈ (Ideal.span {x}).minimalPrimes)
    (Q : Ideal R) [Q.IsPrime] (hQ : Q < maximalIdeal R) :
    Q ∈ minimalPrimes R := by
  let S := R ⧸ Ideal.span {x}
  let mk : R →+* S := Ideal.Quotient.mk (Ideal.span {x})
  have hS_dim0 : Ring.KrullDimLE 0 S := by
    rw [Ring.krullDimLE_zero_iff]
    intro q hq
    have hcomap_prime : (q.comap mk).IsPrime := Ideal.IsPrime.comap mk
    have hle_max : q.comap mk ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hcomap_prime.ne_top
    have hx_le : Ideal.span {x} ≤ q.comap mk := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change mk x ∈ q
      have : mk x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
      rw [this]
      exact q.zero_mem
    have heq_max : q.comap mk = maximalIdeal R :=
      le_antisymm hle_max (hmin.2 ⟨hcomap_prime, hx_le⟩ hle_max)
    have hmax_comap : (q.comap mk).IsMaximal := heq_max ▸ maximalIdeal.isMaximal R
    refine ⟨hq.ne_top, fun J hJ => ?_⟩
    have hlt_comap : q.comap mk < J.comap mk := by
      refine lt_of_le_of_ne (Ideal.comap_mono hJ.le) fun heq => hJ.ne ?_
      have h1 := Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective q
      have h2 := Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective J
      rw [← h1, ← h2, heq]
    have htop : J.comap mk = ⊤ := hmax_comap.out.2 (J.comap mk) hlt_comap
    have h2 := Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective J
    rw [← h2, htop]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem mk Submodule.mem_top) isUnit_one
  have hS_art : IsArtinianRing S :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, hS_dim0⟩
  let L := Localization.AtPrime Q
  let fQ : R →+* L := algebraMap R L
  let mQ : Ideal L := IsLocalRing.maximalIdeal L
  let symPow : ℕ → Ideal R := fun n => (mQ ^ n).comap fQ
  have hsym_anti : Antitone symPow := by
    intro a b hab
    exact Ideal.comap_mono (Ideal.pow_le_pow_right hab)
  have hmap_anti : Antitone (fun n => (symPow n).map mk) :=
    fun _ _ hab => Ideal.map_mono (hsym_anti hab)
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := S) (M := S)
    ⟨fun n => OrderDual.toDual ((symPow n).map mk), fun _ _ h => hmap_anti h⟩
  have hstab : (symPow n).map mk = (symPow (n + 1)).map mk :=
    OrderDual.ofDual_inj.mp (hn (n + 1) (Nat.le_succ n))
  have hsup_eq : symPow n ⊔ Ideal.span {x} = symPow (n + 1) ⊔ Ideal.span {x} := by
    have hker : Ideal.comap mk ⊥ = Ideal.span {x} := Ideal.mk_ker
    have h1 : symPow n ⊔ Ideal.span {x} = ((symPow n).map mk).comap mk := by
      rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective, hker]
    have h2 : symPow (n + 1) ⊔ Ideal.span {x} = ((symPow (n + 1)).map mk).comap mk := by
      rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective, hker]
    calc symPow n ⊔ Ideal.span {x}
        = ((symPow n).map mk).comap mk := h1
      _ = ((symPow (n + 1)).map mk).comap mk := by rw [hstab]
      _ = symPow (n + 1) ⊔ Ideal.span {x} := h2.symm
  have hx_not_Q : x ∉ Q := by
    intro hxQ
    have hx_le : Ideal.span {x} ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxQ)
    have hge : maximalIdeal R ≤ Q := hmin.2 ⟨‹Q.IsPrime›, hx_le⟩ hQ.le
    exact not_le_of_gt hQ hge
  have hx_unit : IsUnit (fQ x) := IsLocalization.map_units L (⟨x, hx_not_Q⟩ : Q.primeCompl)
  have hle_smul : symPow n ≤ symPow (n + 1) ⊔ Ideal.span {x} • symPow n := by
    intro a ha
    have ha' : a ∈ symPow (n + 1) ⊔ Ideal.span {x} := by
      rw [← hsup_eq]
      exact Ideal.mem_sup_left ha
    rw [Submodule.mem_sup] at ha'
    rcases ha' with ⟨b, hb, c, hc, rfl⟩
    rw [Ideal.mem_span_singleton] at hc
    rcases hc with ⟨r, rfl⟩
    have hxr : x * r ∈ symPow n := by
      have : b + x * r - b = x * r := by ring
      rw [← this]
      exact (symPow n).sub_mem ha (hsym_anti (Nat.le_succ n) hb)
    have hr : r ∈ symPow n := by
      change fQ r ∈ mQ ^ n
      have hfxr : fQ x * fQ r ∈ mQ ^ n := by
        rw [← map_mul]; exact hxr
      rcases hx_unit.exists_left_inv with ⟨u, hu⟩
      have : fQ r = u * (fQ x * fQ r) := by rw [← mul_assoc, hu, one_mul]
      rw [this]
      exact (mQ ^ n).mul_mem_left u hfxr
    refine Submodule.mem_sup.mpr ⟨b, hb, x * r, ?_, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) hr
  have hle_next : symPow n ≤ symPow (n + 1) := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) _ hle_smul
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hmin.1.2 (Ideal.subset_span (Set.mem_singleton x))))
  have hmQ_le : mQ ^ n ≤ mQ ^ (n + 1) := by
    have h1 : (symPow n).map fQ = mQ ^ n := IsLocalization.map_comap Q.primeCompl L (mQ ^ n)
    have h2 : (symPow (n + 1)).map fQ = mQ ^ (n + 1) :=
      IsLocalization.map_comap Q.primeCompl L (mQ ^ (n + 1))
    rw [← h1, ← h2]
    exact Ideal.map_mono hle_next
  have hmQ_bot : mQ ^ n = ⊥ := by
    haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing Q.primeCompl L inferInstance
    rw [eq_bot_iff]
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge
    rw [bot_sup_eq, smul_eq_mul, ← pow_succ']
    exact hmQ_le
  have hnil : nilradical L = mQ := by
    apply le_antisymm
    · exact nilradical_le_prime mQ
    · intro y hy
      exact ⟨n, by
        have : y ^ n ∈ mQ ^ n := Ideal.pow_mem_pow hy n
        rw [hmQ_bot] at this
        exact this⟩
  haveI : (nilradical L).IsMaximal := hnil ▸ maximalIdeal.isMaximal L
  haveI : Ring.KrullDimLE 0 L := Ring.KrullDimLE.of_isMaximal_nilradical L
  have hdimL : ringKrullDim L = 0 :=
    (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := L)).mp inferInstance
  have hQ_ht : Q.primeHeight = 0 := by
    have h := IsLocalization.AtPrime.ringKrullDim_eq_height Q L
    rw [hdimL, Ideal.height_eq_primeHeight] at h
    exact WithBot.coe_inj.mp h.symm
  exact Ideal.primeHeight_eq_zero_iff.mp hQ_ht

private lemma krull_principal_ideal {R : Type*} [CommRing R] [IsNoetherianRing R]
    (x : R) (P : Ideal R) (hP : P ∈ (Ideal.span {x}).minimalPrimes) :
    @Ideal.primeHeight R _ P hP.1.1 ≤ 1 := by
  haveI : P.IsPrime := hP.1.1
  let L := Localization.AtPrime P
  let fP : R →+* L := algebraMap R L
  have hminL : maximalIdeal L ∈ (Ideal.span {fP x}).minimalPrimes := by
    have hmap_span : (Ideal.span {x}).map fP = Ideal.span {fP x} := by
      rw [Ideal.map_span, Set.image_singleton]
    have hcomap_max : (maximalIdeal L).comap fP = P :=
      IsLocalization.AtPrime.comap_maximalIdeal L P
    refine ⟨⟨maximalIdeal.isMaximal L |>.isPrime, ?_⟩, ?_⟩
    · rw [← hmap_span, Ideal.map_le_iff_le_comap, hcomap_max]
      exact hP.1.2
    · intro q ⟨hq_prime, hq_le⟩ hq_max
      haveI := hq_prime
      have hcomap_prime : (q.comap fP).IsPrime := Ideal.IsPrime.comap fP
      have hcomap_ge : Ideal.span {x} ≤ q.comap fP := by
        rw [← Ideal.map_le_iff_le_comap, hmap_span]; exact hq_le
      have hcomap_le : q.comap fP ≤ P := (Ideal.comap_mono hq_max).trans hcomap_max.le
      have hcomap_eq : q.comap fP = P :=
        le_antisymm hcomap_le (hP.2 ⟨hcomap_prime, hcomap_ge⟩ hcomap_le)
      have hmap_eq : (q.comap fP).map fP = q := IsLocalization.map_comap P.primeCompl L q
      have hP_map : P.map fP = maximalIdeal L :=
        (congrArg (Ideal.map fP) hcomap_max.symm).trans
          (IsLocalization.map_comap P.primeCompl L (maximalIdeal L))
      rw [← hmap_eq, hcomap_eq, hP_map]
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  have hdimL : ringKrullDim L ≤ 1 := by
    have h1 : Order.krullDim (PrimeSpectrum L) ≤ 1 := by
      rw [Order.krullDim_le_one_iff]
      intro q
      by_cases hq : q = IsLocalRing.closedPoint L
      · right
        rw [hq]
        exact fun y _ => IsLocalRing.le_maximalIdeal y.isPrime.ne_top
      · left
        have hlt : q.asIdeal < maximalIdeal L :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal q.isPrime.ne_top)
            (fun heq => hq (PrimeSpectrum.ext heq))
        haveI : q.asIdeal.IsPrime := q.isPrime
        have hminq : q.asIdeal ∈ minimalPrimes L :=
          krull_principal_ideal_local (fP x) hminL q.asIdeal hlt
        intro y hy
        exact hminq.2 ⟨y.isPrime, bot_le⟩ hy
    exact h1
  have hht := IsLocalization.AtPrime.ringKrullDim_eq_height P L
  rw [Ideal.height_eq_primeHeight] at hht
  rw [← WithBot.coe_le_coe, ← hht]
  exact hdimL

private lemma krull_altitude_theorem (n : ℕ) :
    ∀ {R : Type*} [CommRing R] [IsNoetherianRing R] (s : Finset R) (_ : s.card ≤ n) (P : Ideal R)
    (hP : P ∈ (Ideal.span (s : Set R)).minimalPrimes),
    @Ideal.primeHeight R _ P hP.1.1 ≤ n := by
  induction n with
  | zero =>
    intro R _ _ s hs P hP
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    subst hs0
    simp only [Finset.coe_empty, Ideal.span_empty] at hP
    haveI : P.IsPrime := hP.1.1
    rw [Nat.cast_zero]
    exact le_of_eq (Ideal.primeHeight_eq_zero_iff.mpr hP)
  | succ n ih =>
    intro R _ _ s hs P hP
    haveI : P.IsPrime := hP.1.1
    let L := Localization.AtPrime P
    let fP : R →+* L := algebraMap R L
    have hht := IsLocalization.AtPrime.ringKrullDim_eq_height P L
    rw [Ideal.height_eq_primeHeight, ← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim] at hht
    have hht' : P.primeHeight = (maximalIdeal L).primeHeight := WithBot.coe_inj.mp hht.symm
    rw [hht']
    -- Now work in the local ring L with maximal ideal mL minimal over span (s.image fP)
    classical
    let sL : Finset L := s.image fP
    have hsL_card : sL.card ≤ n + 1 := Finset.card_image_le.trans hs
    have hmap_span : (Ideal.span (s : Set R)).map fP = Ideal.span (sL : Set L) := by
      rw [Ideal.map_span, Finset.coe_image]
    have hminL : maximalIdeal L ∈ (Ideal.span (sL : Set L)).minimalPrimes := by
      have hcomap_max : (maximalIdeal L).comap fP = P :=
        IsLocalization.AtPrime.comap_maximalIdeal L P
      refine ⟨⟨(maximalIdeal.isMaximal L).isPrime, ?_⟩, ?_⟩
      · rw [← hmap_span, Ideal.map_le_iff_le_comap, hcomap_max]
        exact hP.1.2
      · intro q ⟨hq_prime, hq_le⟩ hq_max
        haveI := hq_prime
        have hcomap_prime : (q.comap fP).IsPrime := Ideal.IsPrime.comap fP
        have hcomap_ge : Ideal.span (s : Set R) ≤ q.comap fP := by
          rw [← Ideal.map_le_iff_le_comap, hmap_span]; exact hq_le
        have hcomap_le : q.comap fP ≤ P := (Ideal.comap_mono hq_max).trans hcomap_max.le
        have hcomap_eq : q.comap fP = P :=
          le_antisymm hcomap_le (hP.2 ⟨hcomap_prime, hcomap_ge⟩ hcomap_le)
        have hmap_eq : (q.comap fP).map fP = q := IsLocalization.map_comap P.primeCompl L q
        have hP_map : P.map fP = maximalIdeal L :=
          (congrArg (Ideal.map fP) hcomap_max.symm).trans
            (IsLocalization.map_comap P.primeCompl L (maximalIdeal L))
        rw [← hmap_eq, hcomap_eq, hP_map]
    -- Show (maximalIdeal L).primeHeight ≤ n + 1 by showing every prime Q < maximalIdeal L has primeHeight ≤ n
    rw [Ideal.primeHeight, Order.height_le_coe_iff]
    intro Q hQlt
    have hQlt' : Q.asIdeal < maximalIdeal L := hQlt
    haveI : Q.asIdeal.IsPrime := Q.isPrime
    -- Pick maximal prime Q' with Q.asIdeal ≤ Q' < maximalIdeal L
    haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
    let cand : Set (Ideal L) := { q : Ideal L | Q.asIdeal ≤ q ∧ q < maximalIdeal L ∧ q.IsPrime }
    obtain ⟨(Q' : Ideal L), ⟨hQQ', hQ'lt, hQ'prime⟩, hQ'max⟩ :=
      set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian L L) cand
        ⟨Q.asIdeal, le_refl _, hQlt', Q.isPrime⟩
    haveI : Q'.IsPrime := hQ'prime
    -- Some generator x ∈ sL is not in Q'
    have hnot_le : ¬ Ideal.span (sL : Set L) ≤ Q' := fun hle =>
      not_le_of_gt hQ'lt (hminL.2 ⟨hQ'prime, hle⟩ hQ'lt.le)
    have hex_x : ∃ x ∈ sL, x ∉ Q' := by
      by_contra h
      apply hnot_le
      rw [Ideal.span_le]
      intro y hy
      by_contra hyQ'
      exact h ⟨y, hy, hyQ'⟩
    obtain ⟨x, hx_mem, hx_not_Q'⟩ := hex_x
    let t := sL.erase x
    have ht_card : t.card ≤ n := by
      have h1 : t.card + 1 = sL.card := Finset.card_erase_add_one hx_mem
      omega
    -- Every prime containing Q' ⊔ Ideal.span {x} must equal maximalIdeal L
    have hrad : maximalIdeal L ≤ (Q' ⊔ Ideal.span {x}).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun q ⟨hq_ge, hq_prime⟩ => ?_
      have hq_le_max : q ≤ maximalIdeal L := IsLocalRing.le_maximalIdeal hq_prime.ne_top
      by_contra hnot
      have hq_lt : q < maximalIdeal L := lt_of_le_of_ne hq_le_max (fun heq => hnot heq.ge)
      have hQ'_le_q : Q' ≤ q := le_sup_left.trans hq_ge
      have hQ'_eq_q : Q' = q := by
        rcases eq_or_lt_of_le hQ'_le_q with heq | hlt
        · exact heq
        · exact (hQ'max q ⟨hQQ'.trans hQ'_le_q, hq_lt, hq_prime⟩ hlt).elim
      have hx_in_q : x ∈ q := hq_ge (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton x)))
      rw [← hQ'_eq_q] at hx_in_q
      exact hx_not_Q' hx_in_q
    -- For each y ∈ t, y^k = q_y + r_y * x with q_y ∈ Q'
    have hex : ∀ y ∈ t, ∃ (k : ℕ) (q : L) (r : L), q ∈ Q' ∧ y ^ k = q + r * x := by
      intro y hy
      have hy_max : y ∈ maximalIdeal L :=
        hminL.1.2 (Ideal.subset_span (Finset.mem_of_mem_erase hy))
      obtain ⟨k, hk⟩ := hrad hy_max
      rw [Submodule.mem_sup] at hk
      rcases hk with ⟨q, hq, c, hc, hsum⟩
      rw [Ideal.mem_span_singleton] at hc
      rcases hc with ⟨r, rfl⟩
      exact ⟨k, q, r, hq, by rw [← hsum, mul_comm]⟩
    let qOf : L → L := fun y => if hy : y ∈ t then (hex y hy).choose_spec.choose else 0
    let t' : Finset L := t.image qOf
    have ht'_card : t'.card ≤ n := Finset.card_image_le.trans ht_card
    let J : Ideal L := Ideal.span (t' : Set L)
    have hJ_le_Q' : J ≤ Q' := by
      rw [Ideal.span_le]
      intro z hz
      simp only [t', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      rcases hz with ⟨y, hy, rfl⟩
      simp only [qOf, dif_pos hy]
      exact (hex y hy).choose_spec.choose_spec.choose_spec.1
    -- Pass to R_bar = L ⧸ J
    let mkJ : L →+* L ⧸ J := Ideal.Quotient.mk J
    let mBar : Ideal (L ⧸ J) := (maximalIdeal L).map mkJ
    let QBar : Ideal (L ⧸ J) := Q'.map mkJ
    have hkerJ : Ideal.comap mkJ ⊥ = J := Ideal.mk_ker
    have hmBar_comap : mBar.comap mkJ = maximalIdeal L := by
      rw [Ideal.comap_map_of_surjective mkJ Ideal.Quotient.mk_surjective, hkerJ]
      exact sup_eq_left.mpr (hJ_le_Q'.trans hQ'lt.le)
    have hQBar_comap : QBar.comap mkJ = Q' := by
      rw [Ideal.comap_map_of_surjective mkJ Ideal.Quotient.mk_surjective, hkerJ]
      exact sup_eq_left.mpr hJ_le_Q'
    have hmBar_prime : mBar.IsPrime := by
      refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
      rw [Ideal.mk_ker]; exact hJ_le_Q'.trans hQ'lt.le
    have hQBar_prime : QBar.IsPrime := by
      refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
      rw [Ideal.mk_ker]; exact hJ_le_Q'
    have hQBar_lt : QBar < mBar := by
      refine lt_of_le_of_ne (Ideal.map_mono hQ'lt.le) fun heq => hQ'lt.ne ?_
      rw [← hQBar_comap, ← hmBar_comap, heq]
    have hmBar_min : mBar ∈ (Ideal.span {mkJ x}).minimalPrimes := by
      refine ⟨⟨hmBar_prime, ?_⟩, ?_⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_map_of_mem mkJ (hminL.1.2 (Ideal.subset_span hx_mem))
      · intro q ⟨hq_prime, hq_le⟩ hq_le_m
        haveI := hq_prime
        have hqc_prime : (q.comap mkJ).IsPrime := Ideal.IsPrime.comap mkJ
        have hqc_le_m : q.comap mkJ ≤ maximalIdeal L := by
          rw [← hmBar_comap]; exact Ideal.comap_mono hq_le_m
        have hsL_le : Ideal.span (sL : Set L) ≤ q.comap mkJ := by
          rw [Ideal.span_le]
          intro y hy
          by_cases hyx : y = x
          · subst hyx
            exact hq_le (Ideal.subset_span (Set.mem_singleton (mkJ y)))
          · have hyt : y ∈ t := Finset.mem_erase.mpr ⟨hyx, hy⟩
            have hspec := (hex y hyt).choose_spec.choose_spec.choose_spec
            set k := (hex y hyt).choose
            set qy := (hex y hyt).choose_spec.choose
            set ry := (hex y hyt).choose_spec.choose_spec.choose
            have hqy_mem : qy ∈ J := by
              apply Ideal.subset_span
              simp only [t', Finset.coe_image, Set.mem_image, Finset.mem_coe]
              exact ⟨y, hyt, by simp [qOf, dif_pos hyt, qy]⟩
            have hyk_mem : mkJ (y ^ k) ∈ q := by
              rw [hspec.2, map_add, map_mul,
                Ideal.Quotient.eq_zero_iff_mem.mpr hqy_mem, zero_add]
              exact q.mul_mem_left _ (hq_le (Ideal.subset_span (Set.mem_singleton (mkJ x))))
            have hyk_mem' : y ^ k ∈ q.comap mkJ := hyk_mem
            exact hqc_prime.mem_of_pow_mem k hyk_mem'
        have hqc_eq : q.comap mkJ = maximalIdeal L :=
          le_antisymm hqc_le_m (hminL.2 ⟨hqc_prime, hsL_le⟩ hqc_le_m)
        have hmap_q : (q.comap mkJ).map mkJ = q :=
          Ideal.map_comap_of_surjective mkJ Ideal.Quotient.mk_surjective q
        rw [← hmap_q, hqc_eq]
    have hmBar_ht : @Ideal.primeHeight (L ⧸ J) _ mBar hmBar_prime ≤ 1 :=
      krull_principal_ideal (mkJ x) mBar hmBar_min
    haveI : mBar.IsPrime := hmBar_prime
    haveI : QBar.IsPrime := hQBar_prime
    have hQBar_ht0 : QBar.primeHeight = 0 := by
      have h1 : QBar.primeHeight + 1 ≤ mBar.primeHeight :=
        Ideal.primeHeight_add_one_le_of_lt hQBar_lt
      have h2 : QBar.primeHeight + 1 ≤ 1 := h1.trans hmBar_ht
      cases h : QBar.primeHeight with
      | top => rw [h] at h2; simp at h2
      | coe c =>
        rw [h] at h2
        have hc : c + 1 ≤ 1 := by exact_mod_cast h2
        have hc0 : c = 0 := by omega
        subst hc0; rfl
    have hQBar_min : QBar ∈ minimalPrimes (L ⧸ J) := Ideal.primeHeight_eq_zero_iff.mp hQBar_ht0
    have hQ'_min_J : Q' ∈ J.minimalPrimes := by
      refine ⟨⟨hQ'prime, hJ_le_Q'⟩, ?_⟩
      intro p ⟨hp_prime, hJ_le_p⟩ hp_le_Q'
      haveI : p.IsPrime := hp_prime
      have hpBar_prime : (p.map mkJ).IsPrime := by
        refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
        rw [Ideal.mk_ker]; exact hJ_le_p
      have hpBar_le : p.map mkJ ≤ QBar := Ideal.map_mono hp_le_Q'
      have hge : QBar ≤ p.map mkJ := hQBar_min.2 ⟨hpBar_prime, bot_le⟩ hpBar_le
      have hpBar_comap : (p.map mkJ).comap mkJ = p := by
        rw [Ideal.comap_map_of_surjective mkJ Ideal.Quotient.mk_surjective, hkerJ]
        exact sup_eq_left.mpr hJ_le_p
      rw [← hQBar_comap, ← hpBar_comap]
      exact Ideal.comap_mono hge
    have hQ'_ht : Q'.primeHeight ≤ n := ih t' ht'_card Q' hQ'_min_J
    have hQ_ht : Q.asIdeal.primeHeight ≤ n := (Ideal.primeHeight_mono hQQ').trans hQ'_ht
    exact lt_of_le_of_lt hQ_ht (by exact_mod_cast Nat.lt_succ_self n)

private lemma ringKrullDim_le_finrank_cotangentSpace {R : Type} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim R ≤ Module.finrank (ResidueField R) (CotangentSpace R) := by
  classical
  let d := Module.finrank (ResidueField R) (CotangentSpace R)
  let b := Module.finBasis (ResidueField R) (CotangentSpace R)
  have hsurj := (maximalIdeal R).toCotangent_surjective
  let lift : Fin d → maximalIdeal R := fun i => (hsurj (b i)).choose
  have hlift : ∀ i, (maximalIdeal R).toCotangent (lift i) = b i :=
    fun i => (hsurj (b i)).choose_spec
  have hspan_cot : Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' Set.range lift) = ⊤ := by
    have himg : (maximalIdeal R).toCotangent '' Set.range lift = Set.range b := by
      ext x
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hlift i).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨lift i, ⟨i, rfl⟩, hlift i⟩
    rw [himg]
    exact b.span_eq
  have hspan_sub : Submodule.span R (Set.range lift) = ⊤ :=
    (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mp hspan_cot
  let s : Finset R := Finset.univ.image (fun i : Fin d => (lift i : R))
  have hs_card : s.card ≤ d := by
    calc s.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := Fintype.card_fin d
  have hs_span : Ideal.span (s : Set R) = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      rcases hx with ⟨i, rfl⟩
      exact (lift i).2
    · intro x hx
      have hmem : (⟨x, hx⟩ : maximalIdeal R) ∈ Submodule.span R (Set.range lift) := by
        rw [hspan_sub]; trivial
      have hmap : Submodule.map (maximalIdeal R).subtype (Submodule.span R (Set.range lift)) =
          Ideal.span (s : Set R) := by
        rw [Submodule.map_span]
        congr 1
        ext y
        simp [s]
      rw [← hmap]
      exact ⟨⟨x, hx⟩, hmem, rfl⟩
  have hmin : maximalIdeal R ∈ (Ideal.span (s : Set R)).minimalPrimes := by
    rw [hs_span]
    haveI : (maximalIdeal R).IsPrime := (maximalIdeal.isMaximal R).isPrime
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hht := krull_altitude_theorem d s hs_card (maximalIdeal R) hmin
  rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr hht

/-! ### Part 2: Cotangent Space Subadditivity -/

private lemma cotangent_finrank_le {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing B] [IsNoetherianRing B]
    {f : A →+* B} (hfl : IsLocalHom f)
    [IsLocalRing (B ⧸ (maximalIdeal A).map f)] [IsNoetherianRing (B ⧸ (maximalIdeal A).map f)] :
    Module.finrank (ResidueField B) (CotangentSpace B) ≤
      Module.finrank (ResidueField A) (CotangentSpace A) +
      Module.finrank (ResidueField (B ⧸ (maximalIdeal A).map f))
        (CotangentSpace (B ⧸ (maximalIdeal A).map f)) := by
  classical
  let I : Ideal B := (maximalIdeal A).map f
  let mkI : B →+* B ⧸ I := Ideal.Quotient.mk I
  let r := Module.finrank (ResidueField A) (CotangentSpace A)
  let s := Module.finrank (ResidueField (B ⧸ I)) (CotangentSpace (B ⧸ I))
  -- Generators of maximalIdeal A
  let bA := Module.finBasis (ResidueField A) (CotangentSpace A)
  let liftA : Fin r → maximalIdeal A := fun i => ((maximalIdeal A).toCotangent_surjective (bA i)).choose
  have hliftA : ∀ i, (maximalIdeal A).toCotangent (liftA i) = bA i :=
    fun i => ((maximalIdeal A).toCotangent_surjective (bA i)).choose_spec
  have hspanA : Ideal.span (Set.range (fun i => (liftA i : A))) = maximalIdeal A := by
    have hcot : Submodule.span (ResidueField A) ((maximalIdeal A).toCotangent '' Set.range liftA) = ⊤ := by
      have himg : (maximalIdeal A).toCotangent '' Set.range liftA = Set.range bA := by
        ext x; simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hliftA i).symm⟩
        · rintro ⟨i, rfl⟩; exact ⟨liftA i, ⟨i, rfl⟩, hliftA i⟩
      rw [himg]; exact bA.span_eq
    have hsub := (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mp hcot
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact (liftA i).2
    · intro x hx
      have hmem : (⟨x, hx⟩ : maximalIdeal A) ∈ Submodule.span A (Set.range liftA) := by
        rw [hsub]; trivial
      have hmap : Submodule.map (maximalIdeal A).subtype (Submodule.span A (Set.range liftA)) =
          Ideal.span (Set.range (fun i => (liftA i : A))) := by
        rw [Submodule.map_span]; congr 1; ext y; simp
      rw [← hmap]; exact ⟨⟨x, hx⟩, hmem, rfl⟩
  -- Generators of maximalIdeal (B ⧸ I)
  let bQ := Module.finBasis (ResidueField (B ⧸ I)) (CotangentSpace (B ⧸ I))
  let liftQ : Fin s → maximalIdeal (B ⧸ I) :=
    fun j => ((maximalIdeal (B ⧸ I)).toCotangent_surjective (bQ j)).choose
  have hliftQ : ∀ j, (maximalIdeal (B ⧸ I)).toCotangent (liftQ j) = bQ j :=
    fun j => ((maximalIdeal (B ⧸ I)).toCotangent_surjective (bQ j)).choose_spec
  have hspanQ : Ideal.span (Set.range (fun j => (liftQ j : B ⧸ I))) = maximalIdeal (B ⧸ I) := by
    have hcot : Submodule.span (ResidueField (B ⧸ I))
        ((maximalIdeal (B ⧸ I)).toCotangent '' Set.range liftQ) = ⊤ := by
      have himg : (maximalIdeal (B ⧸ I)).toCotangent '' Set.range liftQ = Set.range bQ := by
        ext x; simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, (hliftQ j).symm⟩
        · rintro ⟨j, rfl⟩; exact ⟨liftQ j, ⟨j, rfl⟩, hliftQ j⟩
      rw [himg]; exact bQ.span_eq
    have hsub := (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mp hcot
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact (liftQ j).2
    · intro x hx
      have hmem : (⟨x, hx⟩ : maximalIdeal (B ⧸ I)) ∈ Submodule.span (B ⧸ I) (Set.range liftQ) := by
        rw [hsub]; trivial
      have hmap : Submodule.map (maximalIdeal (B ⧸ I)).subtype
          (Submodule.span (B ⧸ I) (Set.range liftQ)) =
          Ideal.span (Set.range (fun j => (liftQ j : B ⧸ I))) := by
        rw [Submodule.map_span]; congr 1; ext y; simp
      rw [← hmap]; exact ⟨⟨x, hx⟩, hmem, rfl⟩
  let liftB : Fin s → B := fun j => (Ideal.Quotient.mk_surjective (liftQ j : B ⧸ I)).choose
  have hliftB : ∀ j, mkI (liftB j) = (liftQ j : B ⧸ I) :=
    fun j => (Ideal.Quotient.mk_surjective (liftQ j : B ⧸ I)).choose_spec
  have hI_le_mB : I ≤ maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have huA : IsUnit a := hfl.map_nonunit a hu
    exact ((mem_maximalIdeal a).mp ha) huA
  have hfa_mem : ∀ i, f (liftA i : A) ∈ maximalIdeal B :=
    fun i => hI_le_mB (Ideal.mem_map_of_mem f (liftA i).2)
  have hliftB_mem : ∀ j, liftB j ∈ maximalIdeal B := by
    intro j
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have huQ : IsUnit (mkI (liftB j)) := hu.map mkI
    rw [hliftB j] at huQ
    exact ((mem_maximalIdeal (liftQ j : B ⧸ I)).mp (liftQ j).2) huQ
  let gen : Fin r ⊕ Fin s → maximalIdeal B :=
    Sum.elim (fun i => ⟨f (liftA i : A), hfa_mem i⟩) (fun j => ⟨liftB j, hliftB_mem j⟩)
  -- Show gen spans maximalIdeal B as an ideal, hence spans CotangentSpace B
  have hspanB : Ideal.span (Set.range (fun k => (gen k : B))) = maximalIdeal B := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩; exact (gen k).2
    · intro x hx
      have hmkx : mkI x ∈ maximalIdeal (B ⧸ I) := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        rcases hu.exists_right_inv with ⟨ybar, hybar⟩
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
        have h1 : x * y - 1 ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hybar, sub_self]
        have h1m : (1 : B) ∈ maximalIdeal B := by
          have : (1 : B) = x * y - (x * y - 1) := by ring
          rw [this]
          exact (maximalIdeal B).sub_mem ((maximalIdeal B).mul_mem_right y hx) (hI_le_mB h1)
        exact (maximalIdeal.isMaximal B).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      rw [← hspanQ] at hmkx
      have hmap_spanB : (Ideal.span (Set.range liftB)).map mkI =
          Ideal.span (Set.range (fun j => (liftQ j : B ⧸ I))) := by
        rw [Ideal.map_span]
        congr 1; ext y; simp [hliftB]
      rw [← hmap_spanB] at hmkx
      have hcomap_x : x ∈ (Ideal.span (Set.range liftB)) ⊔ I := by
        have hker : Ideal.comap mkI ⊥ = I := Ideal.mk_ker
        have h := Ideal.comap_map_of_surjective mkI Ideal.Quotient.mk_surjective
          (Ideal.span (Set.range liftB))
        rw [hker] at h
        rw [← h]
        exact hmkx
      have hI_eq : I = Ideal.span (Set.range (fun i => f (liftA i : A))) := by
        have h1 : (maximalIdeal A).map f = (Ideal.span (Set.range (fun i => (liftA i : A)))).map f :=
          congrArg (Ideal.map f) hspanA.symm
        rw [Ideal.map_span] at h1
        change (maximalIdeal A).map f = _
        rw [h1]
        congr 1; ext y; simp
      rw [hI_eq] at hcomap_x
      have hle_sup : Ideal.span (Set.range liftB) ⊔
          Ideal.span (Set.range (fun i => f (liftA i : A))) ≤
          Ideal.span (Set.range (fun k => (gen k : B))) := by
        refine sup_le (Ideal.span_mono ?_) (Ideal.span_mono ?_)
        · rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩
        · rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
      exact hle_sup hcomap_x
  -- Hence toCotangent ∘ gen spans CotangentSpace B over ResidueField B
  have hspan_cotB : Submodule.span (ResidueField B)
      (Set.range (fun k => (maximalIdeal B).toCotangent (gen k))) = ⊤ := by
    have hsub_top : Submodule.span B (Set.range gen) = ⊤ := by
      rw [eq_top_iff]
      intro ⟨x, hx⟩ _
      have hx' : x ∈ Ideal.span (Set.range (fun k => (gen k : B))) := by rwa [hspanB]
      have hmap : Submodule.map (maximalIdeal B).subtype (Submodule.span B (Set.range gen)) =
          Ideal.span (Set.range (fun k => (gen k : B))) := by
        rw [Submodule.map_span]
        congr 1
        ext y
        simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype, exists_exists_eq_and]
      rw [← hmap] at hx'
      rcases hx' with ⟨y, hy, hyx⟩
      have : y = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← this]
    have h := (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mpr hsub_top
    rwa [← Set.range_comp] at h
  have hle : Module.finrank (ResidueField B) (CotangentSpace B) ≤ Fintype.card (Fin r ⊕ Fin s) := by
    have h1 := finrank_span_le_card (R := ResidueField B)
      (Set.range (fun k => (maximalIdeal B).toCotangent (gen k)))
    rw [hspan_cotB, finrank_top] at h1
    exact h1.trans (by
      have := Set.toFinset_card (Set.range (fun k => (maximalIdeal B).toCotangent (gen k)))
      simpa [Fintype.card_sum] using Finset.card_image_le (f := fun k => (maximalIdeal B).toCotangent (gen k))
        (s := Finset.univ))
  simpa [Fintype.card_sum, Fintype.card_fin] using hle

/-! ### Part 3: Going-Down Dimension Lower Bound -/

private lemma lift_ltSeries_of_hasGoingDown {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.HasGoingDown A B] :
    ∀ (n : ℕ) (p : LTSeries (PrimeSpectrum A)) (_ : p.length = n) (Q : PrimeSpectrum B),
      PrimeSpectrum.comap (algebraMap A B) Q = p.last →
      ∃ p' : LTSeries (PrimeSpectrum B), p'.length = n ∧ p'.last = Q := by
  intro n
  induction n with
  | zero =>
    intro p hp Q _
    refine ⟨RelSeries.singleton _ Q, ?_, rfl⟩
    simp
  | succ n ih =>
    intro p hp Q hQ
    let p0 : LTSeries (PrimeSpectrum A) := p.eraseLast
    have hp0_len : p0.length = n := by
      simp [p0, hp]
    have hlt_A : p0.last < p.last := by
      have h1 : p0.last = p ⟨n, by omega⟩ := by
        simp [p0, RelSeries.eraseLast, RelSeries.last, hp]
      have h2 : p.last = p ⟨n + 1, by omega⟩ := by
        change p (Fin.last p.length) = p ⟨n + 1, by omega⟩
        congr 1; ext; simp [hp]
      rw [h1, h2]
      exact p.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    haveI : Q.asIdeal.IsPrime := Q.isPrime
    haveI : p.last.asIdeal.IsPrime := p.last.isPrime
    haveI : p0.last.asIdeal.IsPrime := p0.last.isPrime
    haveI : Q.asIdeal.LiesOver p.last.asIdeal := ⟨by
      have := congrArg PrimeSpectrum.asIdeal hQ
      exact this.symm⟩
    obtain ⟨Q0, hQ0_lt, hQ0_prime, hQ0_over⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt (R := A) (S := B)
        (p := p0.last.asIdeal) (q := p.last.asIdeal) Q.asIdeal hlt_A
    let Q0' : PrimeSpectrum B := ⟨Q0, hQ0_prime⟩
    have hQ0'_comap : PrimeSpectrum.comap (algebraMap A B) Q0' = p0.last :=
      PrimeSpectrum.ext hQ0_over.over.symm
    obtain ⟨p0', hp0'_len, hp0'_last⟩ := ih p0 hp0_len Q0' hQ0'_comap
    have hlt_B : p0'.last < Q := by rw [hp0'_last]; exact hQ0_lt
    refine ⟨p0'.snoc Q hlt_B, ?_, ?_⟩
    · simp [hp0'_len]
    · simp

private lemma krullDim_add_le {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] {f : A →+* B} (hff : f.Flat)
    [IsLocalRing (B ⧸ (maximalIdeal A).map f)] :
    ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map f) ≤ ringKrullDim B := by
  letI : Algebra A B := f.toAlgebra
  haveI : Module.Flat A B := hff
  haveI : Algebra.HasGoingDown A B := Algebra.HasGoingDown.of_flat
  let I : Ideal B := (maximalIdeal A).map f
  let mkI : B →+* B ⧸ I := Ideal.Quotient.mk I
  -- ringKrullDim R = ⨆ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞)
  have hsup : ∀ (p : LTSeries (PrimeSpectrum A)) (q : LTSeries (PrimeSpectrum (B ⧸ I))),
      (p.length : WithBot ℕ∞) + (q.length : WithBot ℕ∞) ≤ ringKrullDim B := by
    intro p q
    have hcomap_strict : StrictMono (PrimeSpectrum.comap mkI) := by
      intro x y hxy
      have hle : x.asIdeal.comap mkI ≤ y.asIdeal.comap mkI := Ideal.comap_mono hxy.le
      refine lt_of_le_of_ne hle fun heq => hxy.ne ?_
      apply PrimeSpectrum.ext
      have hx := Ideal.map_comap_of_surjective mkI Ideal.Quotient.mk_surjective x.asIdeal
      have hy := Ideal.map_comap_of_surjective mkI Ideal.Quotient.mk_surjective y.asIdeal
      have heq' : x.asIdeal.comap mkI = y.asIdeal.comap mkI := congrArg PrimeSpectrum.asIdeal heq
      rw [← hx, ← hy, heq']
    let qB : LTSeries (PrimeSpectrum B) := q.map (PrimeSpectrum.comap mkI) hcomap_strict
    have hqB_len : qB.length = q.length := rfl
    have hI_le : I ≤ qB.head.asIdeal := by
      change (maximalIdeal A).map f ≤ q.head.asIdeal.comap mkI
      intro b hb
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hb]
      exact q.head.asIdeal.zero_mem
    have hcomap_head : PrimeSpectrum.comap f qB.head = IsLocalRing.closedPoint A := by
      apply PrimeSpectrum.ext
      have hge : maximalIdeal A ≤ qB.head.asIdeal.comap f := Ideal.map_le_iff_le_comap.mp hI_le
      exact ((maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.comap f).ne_top hge).symm
    have hp_le : p.last.asIdeal ≤ maximalIdeal A :=
      IsLocalRing.le_maximalIdeal p.last.isPrime.ne_top
    haveI : qB.head.asIdeal.IsPrime := qB.head.isPrime
    haveI : (maximalIdeal A).IsPrime := (maximalIdeal.isMaximal A).isPrime
    haveI : p.last.asIdeal.IsPrime := p.last.isPrime
    haveI : qB.head.asIdeal.LiesOver (maximalIdeal A) := ⟨by
      have := congrArg PrimeSpectrum.asIdeal hcomap_head
      exact this.symm⟩
    obtain ⟨Q0, hQ0_le, hQ0_prime, hQ0_over⟩ :=
      Ideal.exists_ideal_le_liesOver_of_le (R := A) (S := B)
        (p := p.last.asIdeal) (q := maximalIdeal A) qB.head.asIdeal hp_le
    let Q0' : PrimeSpectrum B := ⟨Q0, hQ0_prime⟩
    have hQ0'_comap : PrimeSpectrum.comap (algebraMap A B) Q0' = p.last :=
      PrimeSpectrum.ext hQ0_over.over.symm
    obtain ⟨pB, hpB_len, hpB_last⟩ := lift_ltSeries_of_hasGoingDown p.length p rfl Q0' hQ0'_comap
    by_cases hEq : Q0' = qB.head
    · let rB := pB.smash qB (by rw [hpB_last, hEq])
      have hrB_len : rB.length = p.length + q.length := by
        simp [rB, hpB_len, hqB_len]
      have hle : (rB.length : WithBot ℕ∞) ≤ ringKrullDim B :=
        le_iSup (fun r : LTSeries (PrimeSpectrum B) => (r.length : WithBot ℕ∞)) rB
      rw [hrB_len] at hle
      simpa [Nat.cast_add] using hle
    · have hlt : pB.last < qB.head := by
        rw [hpB_last]
        exact lt_of_le_of_ne hQ0_le hEq
      let rB := pB.append qB hlt
      have hrB_len : rB.length = p.length + q.length + 1 := by
        simp [rB, hpB_len, hqB_len]
      have hle : (rB.length : WithBot ℕ∞) ≤ ringKrullDim B :=
        le_iSup (fun r : LTSeries (PrimeSpectrum B) => (r.length : WithBot ℕ∞)) rB
      rw [hrB_len] at hle
      refine le_trans ?_ hle
      norm_cast
      omega
  cases hB : ringKrullDim B with
  | bot =>
    have h0 := hsup (RelSeries.singleton _ (IsLocalRing.closedPoint A))
      (RelSeries.singleton _ (IsLocalRing.closedPoint (B ⧸ I)))
    rw [hB] at h0
    simp at h0
  | coe d =>
    cases d with
    | top => exact le_top
    | coe k =>
      have hleA : ∀ p : LTSeries (PrimeSpectrum A), p.length ≤ k := by
        intro p
        have h0 := hsup p (RelSeries.singleton _ (IsLocalRing.closedPoint (B ⧸ I)))
        rw [hB] at h0
        simp only [RelSeries.singleton_length, Nat.cast_zero, add_zero] at h0
        exact_mod_cast h0
      have hleQ : ∀ q : LTSeries (PrimeSpectrum (B ⧸ I)), q.length ≤ k := by
        intro q
        have h0 := hsup (RelSeries.singleton _ (IsLocalRing.closedPoint A)) q
        rw [hB] at h0
        simp only [RelSeries.singleton_length, Nat.cast_zero, zero_add] at h0
        exact_mod_cast h0
      classical
      have hneA : ∃ p : LTSeries (PrimeSpectrum A), p.length ≤ k :=
        ⟨RelSeries.singleton _ (IsLocalRing.closedPoint A), Nat.zero_le k⟩
      have hneQ : ∃ q : LTSeries (PrimeSpectrum (B ⧸ I)), q.length ≤ k :=
        ⟨RelSeries.singleton _ (IsLocalRing.closedPoint (B ⧸ I)), Nat.zero_le k⟩
      let mA := Nat.findGreatest (fun n => ∃ p : LTSeries (PrimeSpectrum A), p.length = n) k
      have hmA_spec : ∃ p : LTSeries (PrimeSpectrum A), p.length = mA :=
        Nat.findGreatest_spec (P := fun n => ∃ p : LTSeries (PrimeSpectrum A), p.length = n)
          (Nat.zero_le k) ⟨RelSeries.singleton _ (IsLocalRing.closedPoint A), rfl⟩
      obtain ⟨p0, hp0⟩ := hmA_spec
      have hdimA_le : ringKrullDim A ≤ mA := by
        rw [ringKrullDim, Order.krullDim]
        refine iSup_le fun p => ?_
        have hle_mA : p.length ≤ mA :=
          Nat.le_findGreatest (hleA p) ⟨p, rfl⟩
        exact_mod_cast hle_mA
      let mQ := Nat.findGreatest (fun n => ∃ q : LTSeries (PrimeSpectrum (B ⧸ I)), q.length = n) k
      have hmQ_spec : ∃ q : LTSeries (PrimeSpectrum (B ⧸ I)), q.length = mQ :=
        Nat.findGreatest_spec (P := fun n => ∃ q : LTSeries (PrimeSpectrum (B ⧸ I)), q.length = n)
          (Nat.zero_le k) ⟨RelSeries.singleton _ (IsLocalRing.closedPoint (B ⧸ I)), rfl⟩
      obtain ⟨q0, hq0⟩ := hmQ_spec
      have hdimQ_le : ringKrullDim (B ⧸ I) ≤ mQ := by
        rw [ringKrullDim, Order.krullDim]
        refine iSup_le fun q => ?_
        have hle_mQ : q.length ≤ mQ :=
          Nat.le_findGreatest (hleQ q) ⟨q, rfl⟩
        exact_mod_cast hle_mQ
      have hadd_le : (mA : WithBot ℕ∞) + (mQ : WithBot ℕ∞) ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
        rw [← hp0, ← hq0, ← hB]
        exact hsup p0 q0
      exact (add_le_add hdimA_le hdimQ_le).trans hadd_le

/--
Let \( f \colon A \to B \) be a flat local homomorphism of Noetherian rings,
having maximal ideals \( \mathfrak{M}_A \) and \( \mathfrak{M}_B \) respectively.
Prove that if \( A \) and \( B/\mathfrak{M}_A B \) are regular, then \( B \) is regular.
-/
theorem IsRegularLocalRing.flat_local_of_regular {A B : Type} [CommRing A] [CommRing B]
    [IsRegularLocalRing A] [IsNoetherianRing B] [IsLocalRing B] {f : A →+* B} (hfl : IsLocalHom f)
    (hff : f.Flat) [IsRegularLocalRing (B ⧸ (maximalIdeal A).map f)] : IsRegularLocalRing B := by
  refine { reg := ?_ }
  have h1 : ringKrullDim B ≤ Module.finrank (ResidueField B) (CotangentSpace B) :=
    ringKrullDim_le_finrank_cotangentSpace
  have h2 : Module.finrank (ResidueField B) (CotangentSpace B) ≤
      Module.finrank (ResidueField A) (CotangentSpace A) +
      Module.finrank (ResidueField (B ⧸ (maximalIdeal A).map f))
        (CotangentSpace (B ⧸ (maximalIdeal A).map f)) :=
    cotangent_finrank_le hfl
  have h3 : ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map f) ≤ ringKrullDim B :=
    krullDim_add_le hff
  have hregA : (Module.finrank (ResidueField A) (CotangentSpace A) : WithBot ℕ∞) = ringKrullDim A :=
    IsRegularLocalRing.reg
  have hregQ : (Module.finrank (ResidueField (B ⧸ (maximalIdeal A).map f))
      (CotangentSpace (B ⧸ (maximalIdeal A).map f)) : WithBot ℕ∞) =
      ringKrullDim (B ⧸ (maximalIdeal A).map f) :=
    IsRegularLocalRing.reg
  have h2' : (Module.finrank (ResidueField B) (CotangentSpace B) : WithBot ℕ∞) ≤
      ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map f) := by
    rw [← hregA, ← hregQ]
    norm_cast
  exact le_antisymm (h2'.trans h3) h1
