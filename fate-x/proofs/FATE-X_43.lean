import Mathlib

open IsLocalRing

/-- A commutative local noetherian ring $R$ is regular if $\dim m/m^2 = \dim R$. -/
class IsRegularLocalRing (R : Type) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R where
  reg : Module.finrank (ResidueField R) (CotangentSpace R) = ringKrullDim R

namespace KunzProof

open TensorProduct

/-! ### Module 1: Krull's Altitude Theorem, Artinian Quotients, and System of Parameters -/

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
    rw [Ideal.primeHeight, Order.height_le_coe_iff]
    intro Q hQlt
    have hQlt' : Q.asIdeal < maximalIdeal L := hQlt
    haveI : Q.asIdeal.IsPrime := Q.isPrime
    haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
    let cand : Set (Ideal L) := { q : Ideal L | Q.asIdeal ≤ q ∧ q < maximalIdeal L ∧ q.IsPrime }
    obtain ⟨(Q' : Ideal L), ⟨hQQ', hQ'lt, hQ'prime⟩, hQ'max⟩ :=
      set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian L L) cand
        ⟨Q.asIdeal, le_refl _, hQlt', Q.isPrime⟩
    haveI : Q'.IsPrime := hQ'prime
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

private lemma finrank_cotangentSpace_le_of_span
    (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (s : Finset A) (hspan : Ideal.span (s : Set A) = maximalIdeal A) :
    Module.finrank (ResidueField A) (CotangentSpace A) ≤ s.card := by
  classical
  let g : s → maximalIdeal A := fun a => ⟨a.1, hspan ▸ Ideal.subset_span a.2⟩
  let f : s → CotangentSpace A := fun a => (maximalIdeal A).toCotangent (g a)
  have htop : Submodule.span (ResidueField A) (Set.range f) = ⊤ := by
    have hsub : Submodule.span A (Set.range g) = ⊤ := by
      apply Submodule.map_injective_of_injective (Submodule.injective_subtype _)
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
      have himg : (maximalIdeal A).subtype '' Set.range g = (s : Set A) := by
        rw [← Set.range_comp]
        ext x
        simp only [Set.mem_range, Function.comp_apply, Submodule.coe_subtype, Finset.mem_coe]
        exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      rw [himg]
      exact hspan
    have hcot := (CotangentSpace.span_image_eq_top_iff).mpr hsub
    have himg2 : (maximalIdeal A).toCotangent '' Set.range g = Set.range f := by
      rw [← Set.range_comp]; rfl
    rw [himg2] at hcot
    exact hcot
  have hle : Module.finrank (ResidueField A) (⊤ : Submodule (ResidueField A) (CotangentSpace A)) ≤
      (Set.range f).toFinset.card := by
    rw [← htop]
    exact finrank_span_le_card (Set.range f)
  rw [finrank_top] at hle
  refine le_trans hle ?_
  calc (Set.range f).toFinset.card
      = (Finset.univ.image f).card := by
        congr 1; ext v; simp
    _ ≤ (Finset.univ : Finset s).card := Finset.card_image_le
    _ = s.card := by simp

private lemma isArtinian_of_pow_le {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] :
    ∀ (n : ℕ) (I : Ideal B), maximalIdeal B ^ n ≤ I → IsArtinian B (B ⧸ I)
  | 0, I, hI => by
    have htop : I = ⊤ := top_unique (by simpa using hI)
    subst htop
    haveI : Subsingleton (B ⧸ (⊤ : Ideal B)) :=
      ⟨fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [Submodule.Quotient.eq]
        trivial⟩
    infer_instance
  | n + 1, I, hI => by
    let J : Ideal B := I ⊔ maximalIdeal B ^ n
    have hIJ : I ≤ J := le_sup_left
    have hJ : maximalIdeal B ^ n ≤ J := le_sup_right
    haveI hArtJ : IsArtinian B (B ⧸ J) := isArtinian_of_pow_le n J hJ
    let K : Submodule B (B ⧸ I) := Submodule.map (Submodule.mkQ I) J
    let g : B ⧸ I →ₗ[B] B ⧸ J :=
      Submodule.mapQ I J LinearMap.id (by intro x hx; exact hIJ hx)
    have hker : LinearMap.ker g = K := by
      ext x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I x
      simp only [LinearMap.mem_ker, g, Submodule.mapQ_apply, LinearMap.id_coe, id_eq,
        Submodule.Quotient.mk_eq_zero, K, Submodule.mem_map, Submodule.mkQ_apply]
      constructor
      · intro hb; exact ⟨b, hb, rfl⟩
      · rintro ⟨c, hc, hcb⟩
        have hsub : c - b ∈ I := (Submodule.Quotient.eq I).mp hcb
        have hb : b = c - (c - b) := by abel
        rw [hb]
        exact J.sub_mem hc (hIJ hsub)
    have hK_ann : ∀ (r : B), r ∈ maximalIdeal B → ∀ x : K, r • x = 0 := by
      intro r hr ⟨x, hx⟩
      rcases (Submodule.mem_map.mp hx) with ⟨b, hb, rfl⟩
      apply Subtype.ext
      change r • Submodule.Quotient.mk b = (0 : B ⧸ I)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      rcases Submodule.mem_sup.mp hb with ⟨a, ha, c, hc, rfl⟩
      rw [mul_add]
      refine I.add_mem (I.mul_mem_left r ha) (hI ?_)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hr hc
    have hK_tors : Module.IsTorsionBySet B K (maximalIdeal B) := fun x ⟨r, hr⟩ => hK_ann r hr x
    letI : Module (ResidueField B) K := hK_tors.module
    haveI : IsScalarTower B (ResidueField B) K := Module.IsTorsionBySet.isScalarTower _
    haveI : IsNoetherian B K := inferInstance
    haveI : Module.Finite B K := inferInstance
    haveI : Module.Finite (ResidueField B) K := Module.Finite.of_restrictScalars_finite B _ _
    haveI hArtK_res : IsArtinian (ResidueField B) K := inferInstance
    haveI : IsArtinian B K := by
      rw [isArtinian_iff]
      let emb : Submodule B K ↪o Submodule (ResidueField B) K :=
        { toFun := fun N =>
            { carrier := N
              add_mem' := N.add_mem'
              zero_mem' := N.zero_mem'
              smul_mem' := fun r x hx => by
                obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
                change b • x ∈ N
                exact N.smul_mem b hx }
          inj' := fun N₁ N₂ h => by ext x; exact SetLike.ext_iff.mp h x
          map_rel_iff' := Iff.rfl }
      exact RelHomClass.wellFounded emb.ltEmbedding ((isArtinian_iff (ResidueField B) K).mp hArtK_res)
    exact isArtinian_of_range_eq_ker (K.subtype) g (by rw [Submodule.range_subtype, hker])

private lemma exists_nat_ringKrullDim {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) ∧
      d ≤ Module.finrank (ResidueField R) (CotangentSpace R) := by
  have hle := ringKrullDim_le_finrank_cotangentSpace (R := R)
  have hge0 : (0 : WithBot ℕ∞) ≤ ringKrullDim R := by
    let s : LTSeries (PrimeSpectrum R) := RelSeries.singleton _ (IsLocalRing.closedPoint R)
    exact le_iSup (fun p : LTSeries (PrimeSpectrum R) => (p.length : WithBot ℕ∞)) s
  cases h : ringKrullDim R with
  | bot =>
    rw [h] at hge0
    simp at hge0
  | coe e =>
    rw [h] at hle
    cases e with
    | top =>
      exfalso
      have htop : (⊤ : ℕ∞) ≤ (Module.finrank (ResidueField R) (CotangentSpace R) : ℕ∞) :=
        WithBot.coe_le_coe.mp hle
      exact ENat.coe_ne_top _ (top_unique htop)
    | coe d =>
      refine ⟨d, rfl, ?_⟩
      exact_mod_cast WithBot.coe_le_coe.mp hle

private lemma quotient_isLocalRing_of_le_maximalIdeal {R : Type} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I ≤ maximalIdeal R) : IsLocalRing (R ⧸ I) := by
  have hne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

private lemma maximalIdeal_map_quotient {R : Type} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I ≤ maximalIdeal R) :
    letI : IsLocalRing (R ⧸ I) := quotient_isLocalRing_of_le_maximalIdeal I hI
    (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
  letI : IsLocalRing (R ⧸ I) := quotient_isLocalRing_of_le_maximalIdeal I hI
  let mk : R →+* R ⧸ I := Ideal.Quotient.mk I
  apply IsLocalRing.eq_maximalIdeal
  have hne : (maximalIdeal R).map mk ≠ ⊤ := by
    intro htop
    have hcomap := congrArg (Ideal.comap mk) htop
    have hker : Ideal.comap mk ⊥ = I := Ideal.mk_ker
    rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective, hker,
      sup_eq_left.mpr hI, Ideal.comap_top] at hcomap
    exact (maximalIdeal.isMaximal R).ne_top hcomap
  exact (Ideal.map_eq_top_or_isMaximal_of_surjective mk Ideal.Quotient.mk_surjective
    (maximalIdeal.isMaximal R)).resolve_left hne

private lemma ringKrullDim_quotient_span_singleton_le {R : Type} [CommRing R]
    (y : R) (hy_min : ∀ Q ∈ minimalPrimes R, y ∉ Q) {d : ℕ}
    (hdim : ringKrullDim R ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (R ⧸ Ideal.span {y}) ≤ (d : WithBot ℕ∞) := by
  let mk : R →+* R ⧸ Ideal.span {y} := Ideal.Quotient.mk (Ideal.span {y})
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun s => ?_
  have hcomap_strict : StrictMono (PrimeSpectrum.comap mk) := by
    intro a b hab
    refine lt_of_le_of_ne (Ideal.comap_mono hab.le) fun heq => hab.ne ?_
    apply PrimeSpectrum.ext
    have h1 := Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective a.asIdeal
    have h2 := Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective b.asIdeal
    have heq' : a.asIdeal.comap mk = b.asIdeal.comap mk := congrArg PrimeSpectrum.asIdeal heq
    rw [← h1, ← h2, heq']
  let sR : LTSeries (PrimeSpectrum R) := s.map (PrimeSpectrum.comap mk) hcomap_strict
  have hy_head : y ∈ sR.head.asIdeal := by
    change mk y ∈ s.head.asIdeal
    have : mk y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton y))
    rw [this]
    exact s.head.asIdeal.zero_mem
  haveI : sR.head.asIdeal.IsPrime := sR.head.isPrime
  obtain ⟨Q, hQ_min, hQ_le⟩ :=
    Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := sR.head.asIdeal) bot_le
  have hQ_prime : Q.IsPrime := hQ_min.1.1
  have hQ_lt : (⟨Q, hQ_prime⟩ : PrimeSpectrum R) < sR.head := by
    refine lt_of_le_of_ne hQ_le fun heq => hy_min Q hQ_min ?_
    have heq' : Q = sR.head.asIdeal := congrArg PrimeSpectrum.asIdeal heq
    rwa [heq']
  let sR' : LTSeries (PrimeSpectrum R) := sR.cons ⟨Q, hQ_prime⟩ hQ_lt
  have hlen' : (sR'.length : WithBot ℕ∞) ≤ ringKrullDim R :=
    le_iSup (fun p : LTSeries (PrimeSpectrum R) => (p.length : WithBot ℕ∞)) sR'
  have hle_succ : ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
    have : sR'.length = s.length + 1 := by simp [sR', sR]
    rw [← this]
    exact hlen'.trans hdim
  have hnat : s.length + 1 ≤ d + 1 := by exact_mod_cast hle_succ
  have hnat' : s.length ≤ d := by omega
  exact_mod_cast hnat'

private lemma ofList_cons {R : Type} [CommRing R] (a : R) (l : List R) :
    Ideal.ofList (a :: l) = Ideal.span {a} ⊔ Ideal.ofList l := by
  rw [Ideal.ofList, Ideal.ofList, ← Ideal.span_union]
  congr 1
  ext r
  simp [List.mem_cons]

private lemma exists_pow_maximalIdeal_le_bot_of_forall_prime_eq {R : Type} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R]
    (huniq : ∀ P : Ideal R, P.IsPrime → P = maximalIdeal R) :
    ∃ N : ℕ, maximalIdeal R ^ N ≤ (⊥ : Ideal R) := by
  have hrad : maximalIdeal R ≤ (⊥ : Ideal R).radical := by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨_, hP⟩ => (huniq P hP).ge
  exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)

private lemma exists_m_primary_list (d : ℕ) :
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      ringKrullDim R ≤ (d : WithBot ℕ∞) →
      ∃ (ys : List R) (N : ℕ), ys.length ≤ d ∧ (∀ y ∈ ys, y ∈ maximalIdeal R) ∧
        maximalIdeal R ^ N ≤ Ideal.ofList ys := by
  induction d with
  | zero =>
    intro R _ _ _ hdim
    have huniq : ∀ P : Ideal R, P.IsPrime → P = maximalIdeal R := by
      intro P hP
      have hle : P ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hP.ne_top
      by_contra hne
      have hlt : P < maximalIdeal R := lt_of_le_of_ne hle hne
      let s : LTSeries (PrimeSpectrum R) :=
        { length := 1
          toFun := ![⟨P, hP⟩, ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩]
          step := fun i => by fin_cases i; exact hlt }
      have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim R :=
        le_iSup (fun p : LTSeries (PrimeSpectrum R) => (p.length : WithBot ℕ∞)) s
      have h10 : (1 : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := h1.trans hdim
      norm_cast at h10
    obtain ⟨N, hN⟩ := exists_pow_maximalIdeal_le_bot_of_forall_prime_eq huniq
    refine ⟨[], N, Nat.zero_le _, by simp, ?_⟩
    simpa [Ideal.ofList] using hN
  | succ d ih =>
    intro R _ _ _ hdim
    classical
    by_cases hm_min : maximalIdeal R ∈ minimalPrimes R
    · have huniq : ∀ P : Ideal R, P.IsPrime → P = maximalIdeal R := by
        intro P hP
        have hle : P ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hP.ne_top
        exact le_antisymm hle (hm_min.2 ⟨hP, bot_le⟩ hle)
      obtain ⟨N, hN⟩ := exists_pow_maximalIdeal_le_bot_of_forall_prime_eq huniq
      refine ⟨[], N, Nat.zero_le _, by simp, ?_⟩
      simpa [Ideal.ofList] using hN
    · have hfin : (minimalPrimes R).Finite :=
        Ideal.finite_minimalPrimes_of_isNoetherianRing R (⊥ : Ideal R)
      let sMin : Finset (Ideal R) := hfin.toFinset
      have hnot_sub : ¬ ((maximalIdeal R : Set R) ⊆
          (⊥ : Ideal R) ∪ (⊥ : Ideal R) ∪ ⋃ Q ∈ (↑sMin : Set (Ideal R)), (Q : Set R)) := by
        rw [Ideal.subset_union_prime' (f := fun Q : Ideal R => Q)
          (a := (⊥ : Ideal R)) (b := (⊥ : Ideal R))
          (fun Q hQ => ((hfin.mem_toFinset.mp hQ).1.1))]
        rintro (hbot | hbot | ⟨Q, hQs, hmQ⟩)
        · have hm0 : maximalIdeal R = ⊥ := le_bot_iff.mp hbot
          apply hm_min
          rw [hm0]
          haveI : (⊥ : Ideal R).IsPrime := hm0 ▸ (maximalIdeal.isMaximal R).isPrime
          exact ⟨⟨inferInstance, le_rfl⟩, fun _ _ _ => bot_le⟩
        · have hm0 : maximalIdeal R = ⊥ := le_bot_iff.mp hbot
          apply hm_min
          rw [hm0]
          haveI : (⊥ : Ideal R).IsPrime := hm0 ▸ (maximalIdeal.isMaximal R).isPrime
          exact ⟨⟨inferInstance, le_rfl⟩, fun _ _ _ => bot_le⟩
        · have hQmin : Q ∈ minimalPrimes R := hfin.mem_toFinset.mp hQs
          have hQm : Q ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hQmin.1.1.ne_top
          exact hm_min (le_antisymm hQm hmQ ▸ hQmin)
      obtain ⟨y, hym, hy_not⟩ := Set.not_subset.mp hnot_sub
      have hy_min : ∀ Q ∈ minimalPrimes R, y ∉ Q := by
        intro Q hQ hyQ
        apply hy_not
        right
        exact Set.mem_biUnion (hfin.mem_toFinset.mpr hQ) hyQ
      let I : Ideal R := Ideal.span {y}
      have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hym)
      let B := R ⧸ I
      let mk : R →+* B := Ideal.Quotient.mk I
      letI : IsLocalRing B := quotient_isLocalRing_of_le_maximalIdeal I hI_le
      haveI : IsNoetherianRing B := isNoetherianRing_of_surjective R B mk Ideal.Quotient.mk_surjective
      have hdimB : ringKrullDim B ≤ (d : WithBot ℕ∞) :=
        ringKrullDim_quotient_span_singleton_le y hy_min hdim
      obtain ⟨ysB, N, hlenB, hmemB, hpowB⟩ := ih (R := B) hdimB
      have hm_map : (maximalIdeal R).map mk = maximalIdeal B := maximalIdeal_map_quotient I hI_le
      have hlift : ∀ z ∈ maximalIdeal B, ∃ r ∈ maximalIdeal R, mk r = z := by
        intro z hz
        rw [← hm_map, Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective] at hz
        rcases hz with ⟨r, hr, rfl⟩
        have hr_m : r ∈ maximalIdeal R := by
          have : r ∈ maximalIdeal R ⊔ I := Ideal.mem_sup_left hr
          rwa [sup_eq_left.mpr hI_le] at this
        exact ⟨r, hr_m, rfl⟩
      let liftElem : B → R := fun z =>
        if hz : z ∈ maximalIdeal B then (hlift z hz).choose else 0
      let ysR : List R := ysB.map liftElem
      refine ⟨y :: ysR, N, ?_, ?_, ?_⟩
      · simp [ysR, hlenB]
      · intro r hr
        rw [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact hym
        · rw [List.mem_map] at hr
          rcases hr with ⟨z, hz, rfl⟩
          have hzm : z ∈ maximalIdeal B := hmemB z hz
          simp only [liftElem, dif_pos hzm]
          exact (hlift z hzm).choose_spec.1
      · intro a ha
        have hmk_a : mk a ∈ (maximalIdeal B) ^ N := by
          rw [← hm_map, ← Ideal.map_pow]
          exact Ideal.mem_map_of_mem mk ha
        have hmk_in : mk a ∈ Ideal.ofList ysB := hpowB hmk_a
        have hmap_ofList : (Ideal.ofList ysR).map mk = Ideal.ofList ysB := by
          have haux : ∀ (l : List B), (∀ z ∈ l, z ∈ maximalIdeal B) →
              (Ideal.ofList (l.map liftElem)).map mk = Ideal.ofList l := by
            intro l
            induction l with
            | nil =>
              intro _
              simp [Ideal.ofList]
            | cons z zs ih_l =>
              intro hl
              have hzm : z ∈ maximalIdeal B := hl z List.mem_cons_self
              have hmk_z : mk (liftElem z) = z := by
                simp only [liftElem, dif_pos hzm]
                exact (hlift z hzm).choose_spec.2
              rw [List.map_cons, ofList_cons, ofList_cons, Ideal.map_sup,
                Ideal.map_span, Set.image_singleton, hmk_z,
                ih_l (fun w hw => hl w (List.mem_cons_of_mem z hw))]
          exact haux ysB hmemB
        rw [← hmap_ofList] at hmk_in
        have hcomap : a ∈ ((Ideal.ofList ysR).map mk).comap mk := hmk_in
        have hker : Ideal.comap mk ⊥ = I := Ideal.mk_ker
        rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective, hker] at hcomap
        rw [ofList_cons, sup_comm]
        exact hcomap

/-! ### Module 2: Leaf 2 — Flat Frobenius Implies Regular (`isRegularLocalRing_of_frobenius_flat`) -/

private lemma isSimpleModule_quot_maximalIdeal (A : Type) [CommRing A] [IsLocalRing A] :
    IsSimpleModule A (A ⧸ maximalIdeal A) :=
  (isSimpleModule_iff_isCoatom (R := A) (M := A) (m := maximalIdeal A)).mpr
    (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal A))

private noncomputable def simpleModuleEquivQuotMaximalIdeal {A S : Type} [CommRing A]
    [IsLocalRing A] [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    (A ⧸ maximalIdeal A) ≃ₗ[A] S := by
  haveI : Nontrivial S := IsSimpleModule.nontrivial A S
  let x : S := (exists_ne (0 : S)).choose
  have hx : x ≠ 0 := (exists_ne (0 : S)).choose_spec
  have hmax : Ideal.IsMaximal (LinearMap.ker (LinearMap.toSpanSingleton A S x)) :=
    IsSimpleModule.ker_toSpanSingleton_isMaximal A hx
  have hker : LinearMap.ker (LinearMap.toSpanSingleton A S x) = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal hmax
  exact (Submodule.quotEquivOfEq _ _ hker).symm.trans
    (LinearMap.quotKerEquivOfSurjective _ (IsSimpleModule.toSpanSingleton_surjective A hx))

private noncomputable def tensorQuotEquiv {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) :
    (B ⊗[A] (A ⧸ I)) ≃ₗ[B] (B ⧸ I.map (algebraMap A B)) := by
  let J : Ideal B := I.map (algebraMap A B)
  let mkA : A →+* A ⧸ I := Ideal.Quotient.mk I
  let mkB : B →+* B ⧸ J := Ideal.Quotient.mk J
  let fwdBil : B →ₗ[B] (A ⧸ I →ₗ[A] B ⧸ J) :=
    { toFun := fun b =>
        Submodule.liftQ I
          { toFun := fun a => mkB (b * algebraMap A B a)
            map_add' := fun a₁ a₂ => by rw [map_add, mul_add, map_add]
            map_smul' := fun r a => by
              dsimp
              change mkB (b * algebraMap A B (r * a)) = r • mkB (b * algebraMap A B a)
              rw [Algebra.smul_def]
              have halg : algebraMap A (B ⧸ J) r = mkB (algebraMap A B r) := rfl
              rw [halg, RingHom.map_mul (algebraMap A B) r a, ← RingHom.map_mul mkB]
              congr 1
              ring }
          (fun a ha => by
            change mkB (b * algebraMap A B a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact J.mul_mem_left b (Ideal.mem_map_of_mem (algebraMap A B) ha))
      map_add' := fun b₁ b₂ => by
        apply LinearMap.ext
        intro x
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I x
        change mkB ((b₁ + b₂) * algebraMap A B a) =
          mkB (b₁ * algebraMap A B a) + mkB (b₂ * algebraMap A B a)
        rw [add_mul, map_add]
      map_smul' := fun c b => by
        apply LinearMap.ext
        intro x
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I x
        change mkB ((c * b) * algebraMap A B a) = c • mkB (b * algebraMap A B a)
        change mkB ((c * b) * algebraMap A B a) = mkB (c * (b * algebraMap A B a))
        rw [mul_assoc] }
  let fwd : B ⊗[A] (A ⧸ I) →ₗ[B] B ⧸ J := AlgebraTensorModule.lift fwdBil
  let inv0 : B →ₗ[B] B ⊗[A] (A ⧸ I) :=
    { toFun := fun b => b ⊗ₜ[A] mkA 1
      map_add' := fun b₁ b₂ => add_tmul b₁ b₂ (mkA 1)
      map_smul' := fun c b => smul_tmul' c b (mkA 1) }
  have hinv_ker : J ≤ LinearMap.ker inv0 := by
    change Ideal.map (algebraMap A B) I ≤ LinearMap.ker inv0
    rw [Ideal.map, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    change (algebraMap A B a) ⊗ₜ[A] mkA 1 = 0
    have hsmul : a • mkA 1 = 0 := by
      change mkA (a * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul, hsmul, tmul_zero]
  let inv : B ⧸ J →ₗ[B] B ⊗[A] (A ⧸ I) := Submodule.liftQ J inv0 hinv_ker
  refine LinearEquiv.ofLinear fwd inv ?_ ?_
  · apply LinearMap.ext
    intro y
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective J y
    change mkB (b * algebraMap A B 1) = mkB b
    rw [map_one, mul_one]
  · apply LinearMap.ext
    intro z
    refine TensorProduct.induction_on z (by simp) (fun b x => ?_) (fun u v hu hv => ?_)
    · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I x
      change (b * algebraMap A B a) ⊗ₜ[A] mkA 1 = b ⊗ₜ[A] mkA a
      have h1 : b * algebraMap A B a = a • b := by
        rw [Algebra.smul_def, mul_comm]
      have h2 : a • mkA 1 = mkA a := by
        change mkA (a * 1) = mkA a
        rw [mul_one]
      rw [h1, smul_tmul, h2]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply] at hu hv ⊢
      rw [map_add, map_add, hu, hv]

private lemma length_baseChange_of_flat {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B]
    {f : A →+* B} (hf : f.Flat) :
    letI : Algebra A B := f.toAlgebra
    ∀ {M : Type} [AddCommGroup M] [Module A M], IsFiniteLength A M →
      Module.length B (B ⊗[A] M) =
        Module.length A M * Module.length B (B ⊗[A] (A ⧸ maximalIdeal A)) := by
  letI : Algebra A B := f.toAlgebra
  haveI : Module.Flat A B := hf
  intro M _ _ hfin
  induction hfin with
  | @of_subsingleton M _ _ hsub =>
    haveI : Subsingleton (B ⊗[A] M) :=
      ⟨fun x y => by
        have hz : ∀ z : B ⊗[A] M, z = 0 := fun z =>
          TensorProduct.induction_on z rfl
            (fun b m => by rw [Subsingleton.elim m 0, tmul_zero])
            (fun u v hu hv => by rw [hu, hv, add_zero])
        rw [hz x, hz y]⟩
    rw [Module.length_eq_zero, Module.length_eq_zero, zero_mul]
  | @of_simple_quotient M _ _ N hsimple hfinN ih =>
    have hlenA : Module.length A M = Module.length A N + 1 := by
      rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype
        (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N),
        Module.length_eq_one A (M ⧸ N)]
    let iB : B ⊗[A] N →ₗ[B] B ⊗[A] M := N.subtype.baseChange B
    let pB : B ⊗[A] M →ₗ[B] B ⊗[A] (M ⧸ N) := N.mkQ.baseChange B
    have hiB_eq : (iB : B ⊗[A] N → B ⊗[A] M) = N.subtype.lTensor B :=
      LinearMap.baseChange_eq_ltensor N.subtype
    have hpB_eq : (pB : B ⊗[A] M → B ⊗[A] (M ⧸ N)) = N.mkQ.lTensor B :=
      LinearMap.baseChange_eq_ltensor N.mkQ
    have hiB_inj : Function.Injective iB := by
      rw [hiB_eq]
      exact Module.Flat.lTensor_preserves_injective_linearMap N.subtype N.injective_subtype
    have hpB_surj : Function.Surjective pB := by
      rw [hpB_eq]
      exact LinearMap.lTensor_surjective B (Submodule.mkQ_surjective N)
    have hexB : Function.Exact iB pB := by
      intro z
      change z ∈ LinearMap.ker pB ↔ z ∈ Set.range iB
      have h := lTensor_exact B (LinearMap.exact_subtype_mkQ N) (Submodule.mkQ_surjective N) z
      change N.mkQ.lTensor B z = 0 ↔ z ∈ Set.range (N.subtype.lTensor B) at h
      rwa [← hpB_eq, ← hiB_eq] at h
    have hlenB : Module.length B (B ⊗[A] M) =
        Module.length B (B ⊗[A] N) + Module.length B (B ⊗[A] (M ⧸ N)) :=
      Module.length_eq_add_of_exact iB pB hiB_inj hpB_surj hexB
    let eA : (A ⧸ maximalIdeal A) ≃ₗ[A] (M ⧸ N) := simpleModuleEquivQuotMaximalIdeal
    let eB : (B ⊗[A] (A ⧸ maximalIdeal A)) ≃ₗ[B] (B ⊗[A] (M ⧸ N)) :=
      LinearEquiv.ofLinear (eA.toLinearMap.baseChange B) (eA.symm.toLinearMap.baseChange B)
        (by
          rw [← LinearMap.baseChange_comp]
          have : eA.toLinearMap.comp eA.symm.toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x; exact eA.apply_symm_apply x
          rw [this, LinearMap.baseChange_id])
        (by
          rw [← LinearMap.baseChange_comp]
          have : eA.symm.toLinearMap.comp eA.toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x; exact eA.symm_apply_apply x
          rw [this, LinearMap.baseChange_id])
    rw [hlenB, ih, ← eB.length_eq, hlenA, add_mul, one_mul]

private lemma length_quotient_map_of_flat {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B]
    {f : A →+* B} (hf : f.Flat) (I : Ideal A) (hfin : IsFiniteLength A (A ⧸ I)) :
    Module.length B (B ⧸ I.map f) =
      Module.length A (A ⧸ I) * Module.length B (B ⧸ (maximalIdeal A).map f) := by
  letI : Algebra A B := f.toAlgebra
  have h := length_baseChange_of_flat hf hfin
  have eI : (B ⊗[A] (A ⧸ I)) ≃ₗ[B] (B ⧸ I.map f) := tensorQuotEquiv I
  have em : (B ⊗[A] (A ⧸ maximalIdeal A)) ≃ₗ[B] (B ⧸ (maximalIdeal A).map f) :=
    tensorQuotEquiv (maximalIdeal A)
  rw [← eI.length_eq, ← em.length_eq]
  exact h

private lemma length_quotient_sup_span_pow_le {A : Type} [CommRing A] (J : Ideal A) (y : A) :
    ∀ q : ℕ,
      Module.length A (A ⧸ (J ⊔ Ideal.span {y ^ q})) ≤
        (q : ℕ∞) * Module.length A (A ⧸ (J ⊔ Ideal.span {y}))
  | 0 => by
    have htop : J ⊔ Ideal.span {y ^ 0} = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one, sup_top_eq]
    rw [htop, Nat.cast_zero, zero_mul]
    haveI : Subsingleton (A ⧸ (⊤ : Ideal A)) :=
      ⟨fun a b => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [Submodule.Quotient.eq]
        trivial⟩
    rw [Module.length_eq_zero]
  | q + 1 => by
    let I₁ : Ideal A := J ⊔ Ideal.span {y ^ (q + 1)}
    let I₀ : Ideal A := J ⊔ Ideal.span {y ^ q}
    have hle : I₁ ≤ I₀ := by
      refine sup_le le_sup_left (le_trans (Ideal.span_le.mpr ?_) le_sup_right)
      rw [Set.singleton_subset_iff, pow_succ]
      exact Ideal.mul_mem_right y _ (Ideal.subset_span (Set.mem_singleton _))
    let g : (A ⧸ I₁) →ₗ[A] (A ⧸ I₀) := Submodule.mapQ I₁ I₀ LinearMap.id (fun _ hx => hle hx)
    have hg_surj : Function.Surjective g := by
      intro z
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I₀ z
      exact ⟨Submodule.Quotient.mk a, rfl⟩
    let K : Submodule A (A ⧸ I₁) := LinearMap.ker g
    have hlen_split : Module.length A (A ⧸ I₁) = Module.length A K + Module.length A (A ⧸ I₀) :=
      Module.length_eq_add_of_exact K.subtype g K.injective_subtype hg_surj
        (LinearMap.exact_subtype_ker_map g)
    let ψ₀ : A →ₗ[A] (A ⧸ I₁) :=
      (Submodule.mkQ I₁).comp (LinearMap.mulRight A (y ^ q))
    have hψ_ker : J ⊔ Ideal.span {y} ≤ LinearMap.ker ψ₀ := by
      rw [sup_le_iff]
      constructor
      · intro a ha
        change Submodule.Quotient.mk (a * y ^ q) = (0 : A ⧸ I₁)
        rw [Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_sup_left (J.mul_mem_right (y ^ q) ha)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change Submodule.Quotient.mk (y * y ^ q) = (0 : A ⧸ I₁)
        rw [Submodule.Quotient.mk_eq_zero, ← pow_succ']
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    let ψ₁ : (A ⧸ (J ⊔ Ideal.span {y})) →ₗ[A] (A ⧸ I₁) :=
      Submodule.liftQ (J ⊔ Ideal.span {y}) ψ₀ hψ_ker
    have hψ_mem : ∀ z, ψ₁ z ∈ K := by
      intro z
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change g (Submodule.Quotient.mk (a * y ^ q)) = 0
      change (Submodule.Quotient.mk (a * y ^ q) : A ⧸ I₀) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a, mul_comm _ _⟩)
    let ψ : (A ⧸ (J ⊔ Ideal.span {y})) →ₗ[A] K := LinearMap.codRestrict K ψ₁ hψ_mem
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨z, hz⟩
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I₁ z
      have hb : b ∈ I₀ := by
        change g (Submodule.Quotient.mk b) = 0 at hz
        exact (Submodule.Quotient.mk_eq_zero I₀).mp hz
      rcases Submodule.mem_sup.mp hb with ⟨j, hj, c, hc, rfl⟩
      rcases Ideal.mem_span_singleton.mp hc with ⟨r, rfl⟩
      refine ⟨Submodule.Quotient.mk r, ?_⟩
      apply Subtype.ext
      change (Submodule.Quotient.mk (r * y ^ q) : A ⧸ I₁) = Submodule.Quotient.mk (j + y ^ q * r)
      rw [Submodule.Quotient.eq]
      have : r * y ^ q - (j + y ^ q * r) = -j := by ring
      rw [this]
      exact I₁.neg_mem (Ideal.mem_sup_left hj)
    have hK_le : Module.length A K ≤ Module.length A (A ⧸ (J ⊔ Ideal.span {y})) :=
      Module.length_le_of_surjective ψ hψ_surj
    have hih := length_quotient_sup_span_pow_le J y q
    rw [hlen_split, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((q : ℕ∞) * _)]
    exact add_le_add hK_le hih

private lemma length_quotient_sup_ofList_pow_le {A : Type} [CommRing A] (p : ℕ) :
    ∀ (ys : List A) (J : Ideal A),
      Module.length A (A ⧸ (J ⊔ Ideal.ofList (ys.map (fun y => y ^ p)))) ≤
        ((p ^ ys.length : ℕ) : ℕ∞) * Module.length A (A ⧸ (J ⊔ Ideal.ofList ys))
  | [], J => by
    simp [Ideal.ofList]
  | y :: ys, J => by
    rw [List.map_cons, ofList_cons, ofList_cons, List.length_cons]
    have h1 : J ⊔ (Ideal.span {y ^ p} ⊔ Ideal.ofList (ys.map (fun z => z ^ p))) =
        (J ⊔ Ideal.ofList (ys.map (fun z => z ^ p))) ⊔ Ideal.span {y ^ p} := by
      ac_rfl
    have h2 : (J ⊔ Ideal.ofList (ys.map (fun z => z ^ p))) ⊔ Ideal.span {y} =
        (J ⊔ Ideal.span {y}) ⊔ Ideal.ofList (ys.map (fun z => z ^ p)) := by
      ac_rfl
    have h3 : (J ⊔ Ideal.span {y}) ⊔ Ideal.ofList ys =
        J ⊔ (Ideal.span {y} ⊔ Ideal.ofList ys) := by
      ac_rfl
    rw [h1]
    refine le_trans (length_quotient_sup_span_pow_le _ y p) ?_
    rw [h2]
    have hih := length_quotient_sup_ofList_pow_le p ys (J ⊔ Ideal.span {y})
    rw [h3] at hih
    calc (p : ℕ∞) * Module.length A (A ⧸ ((J ⊔ Ideal.span {y}) ⊔ Ideal.ofList (ys.map (fun z => z ^ p))))
        ≤ (p : ℕ∞) * (((p ^ ys.length : ℕ) : ℕ∞) *
            Module.length A (A ⧸ (J ⊔ (Ideal.span {y} ⊔ Ideal.ofList ys)))) :=
          mul_le_mul_left' hih _
      _ = ((p ^ (ys.length + 1) : ℕ) : ℕ∞) *
            Module.length A (A ⧸ (J ⊔ (Ideal.span {y} ⊔ Ideal.ofList ys))) := by
          rw [← mul_assoc, pow_succ', Nat.cast_mul]

private lemma mem_span_range_iff_exists_sum {R : Type} [CommRing R] {r : ℕ} (u : Fin r → R)
    (y : R) :
    y ∈ Ideal.span (Set.range u) ↔ ∃ c : Fin r → R, ∑ i : Fin r, c i * u i = y := by
  constructor
  · intro hy
    refine Submodule.span_induction (p := fun z _ => ∃ c : Fin r → R, ∑ i : Fin r, c i * u i = z)
      (fun _ h => ?_) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨c₁ + c₂, by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁, h₂]⟩)
      (fun s _ _ ⟨c, hc⟩ =>
        ⟨fun i => s * c i, by simp [mul_assoc, ← Finset.mul_sum, hc]⟩) hy
    rcases h with ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [Pi.single_apply]
  · rintro ⟨c, rfl⟩
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ (c i) (Ideal.subset_span ⟨i, rfl⟩)

private def IsIndep {R : Type} [CommRing R] {r : ℕ} (u : Fin r → R) : Prop :=
  ∀ a : Fin r → R, ∑ i : Fin r, a i * u i = 0 → ∀ i : Fin r, a i ∈ Ideal.span (Set.range u)

private lemma exists_indep_span_maximalIdeal (A : Type) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] :
    ∃ x : Fin (Module.finrank (ResidueField A) (CotangentSpace A)) → A,
      Ideal.span (Set.range x) = maximalIdeal A ∧ IsIndep x := by
  classical
  let r := Module.finrank (ResidueField A) (CotangentSpace A)
  let b := Module.finBasis (ResidueField A) (CotangentSpace A)
  let lift : Fin r → maximalIdeal A :=
    fun i => ((maximalIdeal A).toCotangent_surjective (b i)).choose
  have hlift : ∀ i, (maximalIdeal A).toCotangent (lift i) = b i :=
    fun i => ((maximalIdeal A).toCotangent_surjective (b i)).choose_spec
  let x : Fin r → A := fun i => (lift i : A)
  have hspan : Ideal.span (Set.range x) = maximalIdeal A := by
    have hcot : Submodule.span (ResidueField A) ((maximalIdeal A).toCotangent '' Set.range lift) = ⊤ := by
      have himg : (maximalIdeal A).toCotangent '' Set.range lift = Set.range b := by
        ext v
        simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hlift i).symm⟩
        · rintro ⟨i, rfl⟩; exact ⟨lift i, ⟨i, rfl⟩, hlift i⟩
      rw [himg]; exact b.span_eq
    have hsub := (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mp hcot
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact (lift i).2
    · intro y hy
      have hmem : (⟨y, hy⟩ : maximalIdeal A) ∈ Submodule.span A (Set.range lift) := by
        rw [hsub]; trivial
      have hmap := congrArg (Submodule.map (maximalIdeal A).subtype) hsub
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
      have himg : (maximalIdeal A).subtype '' Set.range lift = Set.range x := by
        ext z; simp [x]
      rw [himg] at hmap
      change y ∈ Submodule.span A (Set.range x)
      rw [hmap]; exact hy
  refine ⟨x, hspan, ?_⟩
  intro a ha j
  rw [hspan]
  have hsum_sub : (∑ i : Fin r, a i • lift i : maximalIdeal A) = 0 := by
    apply Subtype.ext
    simpa [x] using ha
  have hcot0 : (maximalIdeal A).toCotangent (∑ i : Fin r, a i • lift i) = 0 := by
    rw [hsum_sub, map_zero]
  rw [map_sum] at hcot0
  have hcot1 : ∑ i : Fin r, (algebraMap A (ResidueField A) (a i)) • b i = 0 := by
    simpa only [map_smul, hlift, algebraMap_smul] using hcot0
  have hrepr := congrArg (fun v => b.repr v j) hcot1
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    map_zero, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finsupp.zero_apply] at hrepr
  change IsLocalRing.residue A (a j) = 0 at hrepr
  exact Ideal.Quotient.eq_zero_iff_mem.mp hrepr

private lemma isIndep_map_of_flat {A B : Type} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.Flat) {r : ℕ} {x : Fin r → A} (hx : IsIndep x) :
    IsIndep (fun i => f (x i)) := by
  letI : Algebra A B := f.toAlgebra
  haveI : Module.Flat A B := hf
  let φ : (Fin r → A) →ₗ[A] A :=
    { toFun := fun a => ∑ i : Fin r, a i * x i
      map_add' := fun a₁ a₂ => by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  let I : Ideal A := LinearMap.range φ
  let π : (Fin r → A) →ₗ[A] I := φ.rangeRestrict
  have hπ_surj : Function.Surjective π := φ.surjective_rangeRestrict
  let K : Submodule A (Fin r → A) := LinearMap.ker π
  have hexB : Function.Exact (K.subtype.lTensor B) (π.lTensor B) :=
    lTensor_exact B (LinearMap.exact_subtype_ker_map π) hπ_surj
  have hinjI : Function.Injective (I.subtype.lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype
  intro b hb j
  let z : B ⊗[A] (Fin r → A) := ∑ i : Fin r, (b i) ⊗ₜ[A] (Pi.single i (1 : A))
  have hφz : φ.lTensor B z = 0 := by
    simp only [z, map_sum, LinearMap.lTensor_tmul]
    have hsingle : ∀ i : Fin r, φ (Pi.single i (1 : A)) = x i := fun i => by
      simp [φ, Pi.single_apply]
    simp_rw [hsingle]
    have hterm : ∀ i : Fin r, (b i) ⊗ₜ[A] (x i) = (b i * f (x i)) ⊗ₜ[A] (1 : A) := fun i => by
      have h1 : (x i : A) = (x i) • (1 : A) := by simp
      have h2 : (x i) • (b i) = b i * f (x i) := by
        change f (x i) * b i = b i * f (x i)
        rw [mul_comm]
      calc (b i) ⊗ₜ[A] (x i)
          = (b i) ⊗ₜ[A] ((x i) • (1 : A)) := by conv_lhs => rw [h1]
        _ = ((x i) • (b i)) ⊗ₜ[A] (1 : A) := (smul_tmul (x i) (b i) (1 : A)).symm
        _ = (b i * f (x i)) ⊗ₜ[A] (1 : A) := by rw [h2]
    simp_rw [hterm, ← TensorProduct.sum_tmul, hb, zero_tmul]
  have hπz : π.lTensor B z = 0 := by
    apply hinjI
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hcomp : I.subtype.comp π = φ := rfl
    rw [hcomp]
    exact hφz
  obtain ⟨y, hy⟩ := (hexB z).mp hπz
  let coordBil : B →ₗ[A] ((Fin r → A) →ₗ[A] B) :=
    { toFun := fun s =>
        { toFun := fun v => s * f (v j)
          map_add' := fun v₁ v₂ => by simp [map_add, mul_add]
          map_smul' := fun c v => by
            dsimp
            change s * f (c * v j) = f c * (s * f (v j))
            rw [map_mul]
            ring }
      map_add' := fun s₁ s₂ => by apply LinearMap.ext; intro v; simp [add_mul]
      map_smul' := fun c s => by
        apply LinearMap.ext; intro v
        dsimp
        change (f c * s) * f (v j) = f c * (s * f (v j))
        ring }
  let coord : B ⊗[A] (Fin r → A) →ₗ[A] B := TensorProduct.lift coordBil
  have hcz : coord z = b j := by
    simp only [z, map_sum]
    have hterm : ∀ i : Fin r, coord ((b i) ⊗ₜ[A] Pi.single i (1 : A)) =
        if i = j then b j else 0 := fun i => by
      change b i * f ((Pi.single i (1 : A) : Fin r → A) j) = if i = j then b j else 0
      by_cases hij : i = j
      · subst hij; simp
      · have hne : j ≠ i := fun h => hij h.symm
        simp [Pi.single_eq_of_ne hne, hij]
    simp [hterm]
  rw [← hcz, ← hy]
  refine TensorProduct.induction_on y (by rw [map_zero, map_zero]; exact Submodule.zero_mem _)
    (fun s a => ?_)
    (fun u v hu hv => by rw [map_add, map_add]; exact Submodule.add_mem _ hu hv)
  change s * f (a.1 j) ∈ Ideal.span (Set.range (fun i => f (x i)))
  have ha0 : ∑ i : Fin r, a.1 i * x i = 0 := by
    have hker : π a.1 = 0 := a.2
    exact congrArg Subtype.val hker
  have haj : a.1 j ∈ Ideal.span (Set.range x) := hx a.1 ha0 j
  have hfaj : f (a.1 j) ∈ Ideal.span (Set.range (fun i => f (x i))) := by
    have hmap : (Ideal.span (Set.range x)).map f = Ideal.span (Set.range (fun i => f (x i))) := by
      rw [Ideal.map_span]
      congr 1
      ext t
      simp
    rw [← hmap]
    exact Ideal.mem_map_of_mem f haj
  exact Ideal.mul_mem_left _ s hfaj

private lemma isIndep_decrement {A : Type} [CommRing A] {r : ℕ} (x : Fin r → A)
    (e : Fin r → ℕ) (i₀ : Fin r) (k : ℕ)
    (hind : IsIndep (fun i => x i ^ Function.update e i₀ (k + 1) i)) :
    IsIndep (fun i => x i ^ Function.update e i₀ k i) := by
  classical
  let u : Fin r → A := fun i => x i ^ Function.update e i₀ (k + 1) i
  let v : Fin r → A := fun i => x i ^ Function.update e i₀ k i
  have hui₀ : u i₀ = x i₀ * v i₀ := by
    simp [u, v, pow_succ']
  have hune : ∀ i : Fin r, i ≠ i₀ → u i = v i := fun i hi => by
    simp [u, v, Function.update_of_ne hi]
  have hspan_le : Ideal.span (Set.range u) ≤ Ideal.span (Set.range v) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = i₀
    · subst hi
      rw [hui₀]
      exact Ideal.mul_mem_left _ (x i) (Ideal.subset_span ⟨i, rfl⟩)
    · rw [hune i hi]
      exact Ideal.subset_span ⟨i, rfl⟩
  intro b hb j
  have hmul : ∑ i : Fin r, (if i = i₀ then b i₀ else x i₀ * b i) * u i = 0 := by
    have hterm : ∀ i : Fin r,
        (if i = i₀ then b i₀ else x i₀ * b i) * u i = x i₀ * (b i * v i) := fun i => by
      by_cases hi : i = i₀
      · subst hi; rw [if_pos rfl, hui₀]; ring
      · rw [if_neg hi, hune i hi]; ring
    have hb' : ∑ i : Fin r, b i * v i = 0 := hb
    simp_rw [hterm]
    rw [← Finset.mul_sum, hb', mul_zero]
  have hbi₀_u : b i₀ ∈ Ideal.span (Set.range u) := by
    have h := hind (fun i => if i = i₀ then b i₀ else x i₀ * b i) hmul i₀
    rwa [if_pos rfl] at h
  by_cases hj : j = i₀
  · subst hj
    exact hspan_le hbi₀_u
  · obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_sum u (b i₀)).mp hbi₀_u
    have hrel : ∑ i : Fin r, (if i = i₀ then c i₀ * v i₀ else b i + c i * v i₀) * u i = 0 := by
      have hsplit : ∑ i : Fin r,
          (if i = i₀ then c i₀ * v i₀ else b i + c i * v i₀) * u i =
          (∑ i : Fin r, (c i * u i) * v i₀) + ∑ i ∈ Finset.univ.erase i₀, b i * v i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte]
        have herr : ∑ i ∈ Finset.univ.erase i₀,
            (if i = i₀ then c i₀ * v i₀ else b i + c i * v i₀) * u i =
            ∑ i ∈ Finset.univ.erase i₀, ((c i * u i) * v i₀ + b i * v i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          simp only [hne, ↓reduceIte]
          change (b i + c i * v i₀) * u i = (c i * u i) * v i₀ + b i * v i
          rw [hune i hne]
          ring
        rw [herr, Finset.sum_add_distrib]
        ring
      rw [hsplit, ← Finset.sum_mul, hc]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hb
      exact hb
    have hbj_add : b j + c j * v i₀ ∈ Ideal.span (Set.range u) := by
      have h := hind (fun i => if i = i₀ then c i₀ * v i₀ else b i + c i * v i₀) hrel j
      rwa [if_neg hj] at h
    have h1 : b j + c j * v i₀ ∈ Ideal.span (Set.range v) := hspan_le hbj_add
    have h2 : c j * v i₀ ∈ Ideal.span (Set.range v) :=
      Ideal.mul_mem_left _ (c j) (Ideal.subset_span ⟨i₀, rfl⟩)
    have h3 : (b j + c j * v i₀) - c j * v i₀ ∈ Ideal.span (Set.range v) :=
      (Ideal.span (Set.range v)).sub_mem h1 h2
    simpa using h3

private lemma isIndep_update_le {A : Type} [CommRing A] {r : ℕ} (x : Fin r → A)
    (e : Fin r → ℕ) (i₀ : Fin r) :
    ∀ (m k : ℕ), k ≤ m →
      IsIndep (fun i => x i ^ Function.update e i₀ m i) →
      IsIndep (fun i => x i ^ Function.update e i₀ k i) := by
  intro m
  induction m with
  | zero =>
    intro k hk h
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact h
  | succ m ih =>
    intro k hk h
    rcases Nat.of_le_succ hk with hle | rfl
    · exact ih k hle (isIndep_decrement x e i₀ m h)
    · exact h

private lemma length_quotient_indep_pow {A : Type} [CommRing A] [IsLocalRing A]
    {r : ℕ} (x : Fin r → A) (hspan : Ideal.span (Set.range x) = maximalIdeal A) :
    ∀ (S : ℕ) (e : Fin r → ℕ),
      (∑ i : Fin r, (e i - 1)) = S →
      (∀ i : Fin r, 1 ≤ e i) →
      IsIndep (fun i => x i ^ e i) →
      Module.length A (A ⧸ Ideal.span (Set.range (fun i => x i ^ e i))) =
        ((∏ i : Fin r, e i : ℕ) : ℕ∞) := by
  classical
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro e hS he1 hind
    by_cases hS0 : S = 0
    · subst hS0
      have hall1 : ∀ i : Fin r, e i = 1 := by
        intro i
        have h0 : e i - 1 = 0 :=
          (Finset.sum_eq_zero_iff.mp hS) i (Finset.mem_univ i)
        have hge := he1 i
        omega
      have hfun : (fun i : Fin r => x i ^ e i) = x := by
        funext i; rw [hall1 i, pow_one]
      have hprod : (∏ i : Fin r, e i) = 1 :=
        Finset.prod_eq_one fun i _ => hall1 i
      haveI : IsSimpleModule A (A ⧸ maximalIdeal A) := isSimpleModule_quot_maximalIdeal A
      rw [hfun, hspan, hprod, Nat.cast_one, Module.length_eq_one]
    · have hne_sum : ∑ i : Fin r, (e i - 1) ≠ 0 := by omega
      obtain ⟨i₀, _, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
      let d₀ : ℕ := e i₀ - 1
      have hd₀_ge1 : 1 ≤ d₀ := Nat.one_le_iff_ne_zero.mpr hi₀_ne
      have hei₀ : e i₀ = d₀ + 1 := by
        have := he1 i₀
        omega
      let e' : Fin r → ℕ := Function.update e i₀ d₀
      let e₁ : Fin r → ℕ := Function.update e i₀ 1
      have he_upd : Function.update e i₀ (d₀ + 1) = e := by
        funext i
        by_cases h : i = i₀
        · subst h; simp [hei₀]
        · simp [Function.update_of_ne h]
      have hind_upd : IsIndep (fun i => x i ^ Function.update e i₀ (d₀ + 1) i) := by
        rwa [he_upd]
      have hind' : IsIndep (fun i => x i ^ e' i) :=
        isIndep_decrement x e i₀ d₀ hind_upd
      have hind₁ : IsIndep (fun i => x i ^ e₁ i) :=
        isIndep_update_le x e i₀ (d₀ + 1) 1 (by omega) hind_upd
      have he'1 : ∀ i : Fin r, 1 ≤ e' i := by
        intro i
        by_cases h : i = i₀
        · subst h; simp [e', hd₀_ge1]
        · simp [e', Function.update_of_ne h, he1 i]
      have he₁1 : ∀ i : Fin r, 1 ≤ e₁ i := by
        intro i
        by_cases h : i = i₀
        · subst h; simp [e₁]
        · simp [e₁, Function.update_of_ne h, he1 i]
      have hS' : (∑ i : Fin r, (e' i - 1)) < S := by
        have h1 : (∑ i : Fin r, (e' i - 1)) + 1 = ∑ i : Fin r, (e i - 1) := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => e' i - 1) (Finset.mem_univ i₀)]
          rw [← Finset.add_sum_erase Finset.univ (fun i => e i - 1) (Finset.mem_univ i₀)]
          have herr : ∑ i ∈ Finset.univ.erase i₀, (e' i - 1) =
              ∑ i ∈ Finset.univ.erase i₀, (e i - 1) :=
            Finset.sum_congr rfl fun i hi => by
              simp [e', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [herr]
          dsimp only [e']
          rw [Function.update_self]
          omega
        omega
      have hS₁ : (∑ i : Fin r, (e₁ i - 1)) < S := by
        have h1 : (∑ i : Fin r, (e₁ i - 1)) + d₀ = ∑ i : Fin r, (e i - 1) := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => e₁ i - 1) (Finset.mem_univ i₀)]
          rw [← Finset.add_sum_erase Finset.univ (fun i => e i - 1) (Finset.mem_univ i₀)]
          have herr : ∑ i ∈ Finset.univ.erase i₀, (e₁ i - 1) =
              ∑ i ∈ Finset.univ.erase i₀, (e i - 1) :=
            Finset.sum_congr rfl fun i hi => by
              simp [e₁, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [herr]
          dsimp only [e₁]
          rw [Function.update_self]
          omega
        omega
      let u : Fin r → A := fun i => x i ^ e i
      let v : Fin r → A := fun i => x i ^ e' i
      let w : Fin r → A := fun i => x i ^ e₁ i
      let Iu : Ideal A := Ideal.span (Set.range u)
      let Iv : Ideal A := Ideal.span (Set.range v)
      let Iw : Ideal A := Ideal.span (Set.range w)
      have hui₀ : u i₀ = x i₀ * v i₀ := by
        simp [u, v, e', hei₀, pow_succ']
      have hvi₀ : v i₀ = x i₀ ^ d₀ := by simp [v, e']
      have hwi₀ : w i₀ = x i₀ := by simp [w, e₁]
      have hune : ∀ i : Fin r, i ≠ i₀ → u i = v i := fun i hi => by
        simp [u, v, e', Function.update_of_ne hi]
      have hwne : ∀ i : Fin r, i ≠ i₀ → w i = v i := fun i hi => by
        simp [w, v, e₁, e', Function.update_of_ne hi]
      have hIu_le_Iv : Iu ≤ Iv := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : i = i₀
        · subst hi; rw [hui₀]
          exact Ideal.mul_mem_left _ (x i) (Ideal.subset_span (Set.mem_range_self i))
        · rw [hune i hi]; exact Ideal.subset_span (Set.mem_range_self i)
      have hIv_le_Iw : Iv ≤ Iw := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : i = i₀
        · subst hi
          have hd : d₀ = (d₀ - 1) + 1 := by omega
          have hmem_w : x i ∈ Iw := hwi₀ ▸ Ideal.subset_span (Set.mem_range_self i)
          rw [hvi₀, hd, pow_succ]
          exact Ideal.mul_mem_left _ (x i ^ (d₀ - 1)) hmem_w
        · rw [← hwne i hi]; exact Ideal.subset_span (Set.mem_range_self i)
      let g : (A ⧸ Iu) →ₗ[A] (A ⧸ Iv) :=
        Submodule.mapQ Iu Iv LinearMap.id (fun _ hx => hIu_le_Iv hx)
      have hg_surj : Function.Surjective g := by
        intro z
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Iv z
        exact ⟨Submodule.Quotient.mk a, rfl⟩
      let ψ₀ : A →ₗ[A] (A ⧸ Iu) :=
        (Submodule.mkQ Iu).comp (LinearMap.mulRight A (v i₀))
      have hψ₀_ker : LinearMap.ker ψ₀ = Iw := by
        ext a
        change (Submodule.Quotient.mk (a * v i₀) : A ⧸ Iu) = 0 ↔ a ∈ Iw
        rw [Submodule.Quotient.mk_eq_zero]
        constructor
        · intro hmem
          obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_sum u (a * v i₀)).mp hmem
          have hrel : ∑ i : Fin r,
              (if i = i₀ then a - c i₀ * x i₀ else -c i) * v i = 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            simp only [↓reduceIte]
            have herr : ∑ i ∈ Finset.univ.erase i₀,
                (if i = i₀ then a - c i₀ * x i₀ else -c i) * v i =
                -(∑ i ∈ Finset.univ.erase i₀, c i * u i) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
              simp [hne, hune i hne]
            rw [herr]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hc
            rw [hui₀] at hc
            linear_combination -hc
          have hmem_v : a - c i₀ * x i₀ ∈ Iv := by
            have h := hind' (fun i => if i = i₀ then a - c i₀ * x i₀ else -c i) hrel i₀
            simpa using h
          have h1 : a - c i₀ * x i₀ ∈ Iw := hIv_le_Iw hmem_v
          have h2 : c i₀ * x i₀ ∈ Iw := by
            rw [← hwi₀]
            exact Ideal.mul_mem_left _ (c i₀) (Ideal.subset_span ⟨i₀, rfl⟩)
          have h3 := Iw.add_mem h1 h2
          simpa using h3
        · intro ha
          obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_sum w a).mp ha
          rw [Finset.sum_mul]
          refine Ideal.sum_mem _ fun i _ => ?_
          by_cases hi : i = i₀
          · subst hi
            have : c i * w i * v i = c i * u i := by
              rw [hui₀, hwi₀]; ring
            rw [this]
            exact Ideal.mul_mem_left _ (c i) (Ideal.subset_span ⟨i, rfl⟩)
          · have : c i * w i * v i₀ = (c i * v i₀) * u i := by
              rw [hwne i hi, hune i hi]; ring
            rw [this]
            exact Ideal.mul_mem_left _ (c i * v i₀) (Ideal.subset_span ⟨i, rfl⟩)
      let ψ : (A ⧸ Iw) →ₗ[A] (A ⧸ Iu) := Submodule.liftQ Iw ψ₀ hψ₀_ker.ge
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Iw z
        have h0 : a ∈ LinearMap.ker ψ₀ := hz
        rw [hψ₀_ker] at h0
        exact (Submodule.Quotient.mk_eq_zero Iw).mpr h0
      have hex : Function.Exact ψ g := by
        intro z
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Iu z
        change (Submodule.Quotient.mk b : A ⧸ Iv) = 0 ↔
          ∃ y : A ⧸ Iw, ψ y = (Submodule.Quotient.mk b : A ⧸ Iu)
        rw [Submodule.Quotient.mk_eq_zero]
        constructor
        · intro hb
          obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_sum v b).mp hb
          refine ⟨Submodule.Quotient.mk (c i₀), ?_⟩
          change (Submodule.Quotient.mk (c i₀ * v i₀) : A ⧸ Iu) =
            Submodule.Quotient.mk (∑ i : Fin r, c i * v i)
          rw [Submodule.Quotient.eq]
          rw [← Finset.add_sum_erase Finset.univ (fun i => c i * v i) (Finset.mem_univ i₀)]
          have : c i₀ * v i₀ - (c i₀ * v i₀ + ∑ i ∈ Finset.univ.erase i₀, c i * v i) =
              -(∑ i ∈ Finset.univ.erase i₀, c i * v i) := by ring
          rw [this]
          refine Iu.neg_mem (Ideal.sum_mem _ fun i hi => ?_)
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          rw [← hune i hne]
          exact Ideal.mul_mem_left _ (c i) (Ideal.subset_span (Set.mem_range_self i))
        · rintro ⟨y, hy⟩
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Iw y
          change (Submodule.Quotient.mk (a * v i₀) : A ⧸ Iu) = Submodule.Quotient.mk b at hy
          have hdiff : a * v i₀ - b ∈ Iu := (Submodule.Quotient.eq Iu).mp hy
          have h1 : a * v i₀ ∈ Iv := Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_range_self i₀))
          have h2 : a * v i₀ - (a * v i₀ - b) ∈ Iv := Iv.sub_mem h1 (hIu_le_Iv hdiff)
          simpa using h2
      have hlen_eq : Module.length A (A ⧸ Iu) =
          Module.length A (A ⧸ Iw) + Module.length A (A ⧸ Iv) :=
        Module.length_eq_add_of_exact ψ g hψ_inj hg_surj hex
      have hih₁ := ih (∑ i : Fin r, (e₁ i - 1)) (hS ▸ hS₁) e₁ rfl he₁1 hind₁
      have hih' := ih (∑ i : Fin r, (e' i - 1)) (hS ▸ hS') e' rfl he'1 hind'
      change Module.length A (A ⧸ Iu) = ((∏ i : Fin r, e i : ℕ) : ℕ∞)
      rw [hlen_eq]
      change Module.length A (A ⧸ Ideal.span (Set.range (fun i => x i ^ e₁ i))) +
          Module.length A (A ⧸ Ideal.span (Set.range (fun i => x i ^ e' i))) = _
      rw [hih₁, hih', ← Nat.cast_add]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ e₁ (Finset.mem_univ i₀)]
      rw [← Finset.mul_prod_erase Finset.univ e' (Finset.mem_univ i₀)]
      rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i₀)]
      have hp1 : ∏ i ∈ Finset.univ.erase i₀, e₁ i = ∏ i ∈ Finset.univ.erase i₀, e i :=
        Finset.prod_congr rfl fun i hi => by
          simp [e₁, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hp' : ∏ i ∈ Finset.univ.erase i₀, e' i = ∏ i ∈ Finset.univ.erase i₀, e i :=
        Finset.prod_congr rfl fun i hi => by
          simp [e', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hp1, hp']
      simp only [e₁, e', Function.update_self, hei₀]
      ring

private lemma isRegularLocalRing_of_frobenius_flat {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsReduced A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (hflat : (frobenius A p).Flat) : IsRegularLocalRing A := by
  have hp : p.Prime := Fact.out
  let r := Module.finrank (ResidueField A) (CotangentSpace A)
  obtain ⟨d, hd_eq, hd_le_r⟩ := exists_nat_ringKrullDim (R := A)
  obtain ⟨ys, N, hys_len, hys_mem, hys_pow⟩ := exists_m_primary_list d (R := A) hd_eq.le
  let I : Ideal A := Ideal.ofList ys
  have hI_le_m : I ≤ maximalIdeal A := by
    dsimp only [I]
    rw [Ideal.ofList, Ideal.span_le]
    intro y hy
    exact hys_mem y hy
  have hI_ne_top : I ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI_le_m
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial hI_ne_top
  haveI : IsArtinian A (A ⧸ I) := isArtinian_of_pow_le N I hys_pow
  have hfinI : IsFiniteLength A (A ⧸ I) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hlenI_ne_top : Module.length A (A ⧸ I) ≠ ⊤ := Module.length_ne_top
  have hlenI_pos : 0 < Module.length A (A ⧸ I) := Module.length_pos
  cases hL : Module.length A (A ⧸ I) with
  | top => exact (hlenI_ne_top hL).elim
  | coe L =>
    have hL_pos : 0 < L := by
      rw [hL] at hlenI_pos
      exact_mod_cast hlenI_pos
    obtain ⟨x, hx_span, hx_ind⟩ := exists_indep_span_maximalIdeal A
    have hxp_ind : IsIndep (fun i : Fin r => (x i) ^ p) := by
      have h := isIndep_map_of_flat (f := frobenius A p) hflat hx_ind
      simpa [frobenius_def] using h
    have hm_map_eq : (maximalIdeal A).map (frobenius A p) =
        Ideal.span (Set.range (fun i : Fin r => (x i) ^ p)) := by
      rw [← hx_span, Ideal.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_range, frobenius_def, exists_exists_eq_and]
      rfl
    have hlen_mF : Module.length A (A ⧸ (maximalIdeal A).map (frobenius A p)) =
        ((p ^ r : ℕ) : ℕ∞) := by
      rw [hm_map_eq]
      have h := length_quotient_indep_pow x hx_span (∑ _ : Fin r, (p - 1)) (fun _ => p) rfl
        (fun _ => hp.one_lt.le) hxp_ind
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
    have hlen_IF : Module.length A (A ⧸ I.map (frobenius A p)) =
        (L : ℕ∞) * ((p ^ r : ℕ) : ℕ∞) := by
      rw [length_quotient_map_of_flat hflat I hfinI, hL, hlen_mF]
    have hI_map_eq : I.map (frobenius A p) = Ideal.ofList (ys.map (fun y => y ^ p)) := by
      dsimp only [I]
      rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]
      congr 1
      ext z
      simp [frobenius_def]
    have hlen_IF_le : Module.length A (A ⧸ I.map (frobenius A p)) ≤
        ((p ^ d : ℕ) : ℕ∞) * (L : ℕ∞) := by
      have h0 := length_quotient_sup_ofList_pow_le (A := A) p ys ⊥
      rw [bot_sup_eq, bot_sup_eq, ← hI_map_eq] at h0
      change Module.length A (A ⧸ I.map (frobenius A p)) ≤
        ((p ^ ys.length : ℕ) : ℕ∞) * Module.length A (A ⧸ I) at h0
      rw [hL] at h0
      have hpow_le : ((p ^ ys.length : ℕ) : ℕ∞) ≤ ((p ^ d : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (Nat.pow_le_pow_right hp.pos hys_len)
      exact h0.trans (mul_le_mul_right' hpow_le _)
    have hineq_enat : (L : ℕ∞) * ((p ^ r : ℕ) : ℕ∞) ≤ ((p ^ d : ℕ) : ℕ∞) * (L : ℕ∞) := by
      rw [← hlen_IF]
      exact hlen_IF_le
    have hineq_nat : L * p ^ r ≤ L * p ^ d := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le] at hineq_enat
      simpa [mul_comm] using hineq_enat
    have hpow_le : p ^ r ≤ p ^ d := Nat.le_of_mul_le_mul_left hineq_nat hL_pos
    have hr_le_d : r ≤ d := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
    have hrd : r = d := le_antisymm hr_le_d hd_le_r
    refine ⟨?_⟩
    change (r : WithBot ℕ∞) = ringKrullDim A
    rw [hrd, hd_eq]

/-! ### Module 3: Regular Local Rings Are Integral Domains -/

private lemma isField_of_maximalIdeal_eq_bot {A : Type} [CommRing A] [IsLocalRing A]
    (hm : maximalIdeal A = ⊥) : IsField A := by
  refine ⟨exists_pair_ne A, mul_comm, fun {a} ha => ?_⟩
  have hnot : a ∉ maximalIdeal A := by rw [hm]; exact ha
  obtain ⟨u, hu⟩ := IsLocalRing.not_mem_maximalIdeal.mp hnot
  exact ⟨↑u⁻¹, by rw [← hu]; exact u.mul_inv⟩

private lemma exists_mem_maximal_not_sq_not_minimalPrimes {R : Type} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
    (hcot : Module.finrank (ResidueField R) (CotangentSpace R) = d + 1)
    (hdim : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ Q ∈ minimalPrimes R, x ∉ Q := by
  classical
  let m := maximalIdeal R
  have hm_not_sq : ¬ (m ≤ m ^ 2) := by
    intro hle
    have hsmul : m ≤ m • m := by simpa [pow_two, smul_eq_mul] using hle
    have hjac : m ≤ (⊥ : Ideal R).jacobson := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hm0 : m = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m (IsNoetherian.noetherian m) hsmul hjac
    have hfield : IsField R := isField_of_maximalIdeal_eq_bot hm0
    have hcot0 : Module.finrank (ResidueField R) (CotangentSpace R) = 0 :=
      (IsLocalRing.finrank_cotangentSpace_eq_zero_iff).mpr hfield
    omega
  have hm_not_min : ∀ Q ∈ minimalPrimes R, ¬ (m ≤ Q) := by
    intro Q hQ hmQ
    have hQm : Q ≤ m := IsLocalRing.le_maximalIdeal hQ.1.1.ne_top
    have hEq : Q = m := le_antisymm hQm hmQ
    have hdim0 : ringKrullDim R ≤ (0 : WithBot ℕ∞) := by
      rw [ringKrullDim, Order.krullDim]
      refine iSup_le fun s => ?_
      have hlen0 : s.length = 0 := by
        by_contra hne
        have hpos : 0 < s.length := Nat.pos_of_ne_zero hne
        have hlt : s.head < s.last :=
          s.strictMono (show (0 : Fin (s.length + 1)) < Fin.last s.length from
            Fin.mk_lt_mk.mpr hpos)
        have hlast_le : s.last.asIdeal ≤ Q := by
          rw [hEq]
          exact IsLocalRing.le_maximalIdeal s.last.isPrime.ne_top
        have hhead_last : s.head.asIdeal ≤ s.last.asIdeal := hlt.le
        have hhead_le : s.head.asIdeal ≤ Q := le_trans hhead_last hlast_le
        have hQ_le_head : Q ≤ s.head.asIdeal := hQ.2 ⟨s.head.isPrime, bot_le⟩ hhead_le
        exact hlt.not_le (hlast_le.trans hQ_le_head)
      simp [hlen0]
    rw [hdim] at hdim0
    have : d + 1 ≤ 0 := by exact_mod_cast hdim0
    omega
  have hfin : (minimalPrimes R).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing R (⊥ : Ideal R)
  let f : Option (Ideal R) → Ideal R := fun o => Option.elim o (m ^ 2) (fun Q => Q)
  let s : Finset (Option (Ideal R)) := hfin.toFinset.image some
  have hp : ∀ i ∈ s, (f i).IsPrime := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨Q, hQs, rfl⟩
    exact (hfin.mem_toFinset.mp hQs).1.1
  have hnot_sub : ¬ ((m : Set R) ⊆
      (f none : Set R) ∪ (f none : Set R) ∪ ⋃ i ∈ (↑s : Set (Option (Ideal R))), (f i : Set R)) := by
    rw [Ideal.subset_union_prime' (f := f) (a := none) (b := none) hp]
    rintro (h1 | h2 | ⟨i, his, hmi⟩)
    · exact hm_not_sq h1
    · exact hm_not_sq h2
    · rcases Finset.mem_image.mp his with ⟨Q, hQs, rfl⟩
      exact hm_not_min Q (hfin.mem_toFinset.mp hQs) hmi
  obtain ⟨x, hxm, hx_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨x, hxm, ?_, ?_⟩
  · intro hx2
    exact hx_not (Or.inl (Or.inl hx2))
  · intro Q hQ hxQ
    apply hx_not
    right
    have hmem : (some Q : Option (Ideal R)) ∈ s :=
      Finset.mem_image_of_mem some (hfin.mem_toFinset.mpr hQ)
    exact Set.mem_biUnion hmem hxQ

private lemma isRegularLocalRing_quotient_of_not_mem_sq {R : Type} [CommRing R]
    [IsRegularLocalRing R] {d : ℕ}
    (hcot : Module.finrank (ResidueField R) (CotangentSpace R) = d + 1)
    {x : R} (hxm : x ∈ maximalIdeal R) (hx_sq : x ∉ maximalIdeal R ^ 2)
    (hx_min : ∀ Q ∈ minimalPrimes R, x ∉ Q) :
    letI : IsLocalRing (R ⧸ Ideal.span {x}) :=
      quotient_isLocalRing_of_le_maximalIdeal (Ideal.span {x})
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm))
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      Module.finrank (ResidueField (R ⧸ Ideal.span {x}))
        (CotangentSpace (R ⧸ Ideal.span {x})) = d := by
  classical
  let I : Ideal R := Ideal.span {x}
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
  let B := R ⧸ I
  let mk : R →+* B := Ideal.Quotient.mk I
  letI : IsLocalRing B := quotient_isLocalRing_of_le_maximalIdeal I hI_le
  haveI : IsNoetherianRing B := isNoetherianRing_of_surjective R B mk Ideal.Quotient.mk_surjective
  have hm_map : (maximalIdeal R).map mk = maximalIdeal B := maximalIdeal_map_quotient I hI_le
  -- Part A: finrank (CotangentSpace B) ≤ d
  let k := ResidueField R
  let V := CotangentSpace R
  let xSub : maximalIdeal R := ⟨x, hxm⟩
  let v₀ : V := (maximalIdeal R).toCotangent xSub
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    exact hx_sq (((maximalIdeal R).toCotangent_eq_zero xSub).mp h0)
  let W : Submodule k V := Submodule.span k {v₀}
  have hfinW : Module.finrank k W = 1 := finrank_span_singleton hv₀
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  have hfinW' : Module.finrank k W' = d := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW'
    change Module.finrank k W + Module.finrank k W' = Module.finrank k V at hadd
    rw [hfinW, hcot] at hadd
    omega
  let b' : Basis (Fin d) k W' := Module.finBasisOfFinrankEq k W' hfinW'
  let ySub : Fin d → maximalIdeal R :=
    fun i => ((maximalIdeal R).toCotangent_surjective (b' i : V)).choose
  have hySub : ∀ i : Fin d, (maximalIdeal R).toCotangent (ySub i) = (b' i : V) :=
    fun i => ((maximalIdeal R).toCotangent_surjective (b' i : V)).choose_spec
  let genSet : Set (maximalIdeal R) := insert xSub (Set.range ySub)
  have hspan_cot : Submodule.span k ((maximalIdeal R).toCotangent '' genSet) = ⊤ := by
    rw [eq_top_iff, ← hW'.sup_eq_top, sup_le_iff]
    constructor
    · change Submodule.span k {v₀} ≤ _
      refine Submodule.span_mono ?_
      rw [Set.singleton_subset_iff]
      exact ⟨xSub, Set.mem_insert _ _, rfl⟩
    · intro v hv
      have hmem_top : (⟨v, hv⟩ : W') ∈ (⊤ : Submodule k W') := Submodule.mem_top
      rw [← b'.span_eq] at hmem_top
      have hmapW := Submodule.mem_map_of_mem (f := W'.subtype) hmem_top
      rw [Submodule.map_span] at hmapW
      refine Submodule.span_mono ?_ hmapW
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨ySub i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, hySub i⟩
  have hspan_sub : Submodule.span R genSet = ⊤ :=
    (CotangentSpace.span_image_eq_top_iff).mp hspan_cot
  have hspan_mR : Ideal.span (insert x (Set.range (fun i : Fin d => (ySub i : R)))) =
      maximalIdeal R := by
    have hmap := congrArg (Submodule.map (maximalIdeal R).subtype) hspan_sub
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
    have himg : (maximalIdeal R).subtype '' genSet =
        insert x (Set.range (fun i : Fin d => (ySub i : R))) := by
      ext r
      simp only [genSet, xSub, Set.image_insert_eq, Set.mem_insert_iff, Set.mem_image,
        Set.mem_range, exists_exists_eq_and, Submodule.coe_subtype]
    rw [himg] at hmap
    exact hmap
  let sB : Finset B := Finset.univ.image (fun i : Fin d => mk (ySub i : R))
  have hspan_mB : Ideal.span (sB : Set B) = maximalIdeal B := by
    rw [← hm_map, ← hspan_mR, Ideal.map_span, Set.image_insert_eq]
    have hmkx : mk x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
    have h0span : Ideal.span {(0 : B)} = ⊥ :=
      le_bot_iff.mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.zero_mem ⊥)))
    rw [hmkx, Ideal.span_insert, h0span, bot_sup_eq]
    congr 1
    ext z
    simp [sB]
  have hcotB_le : Module.finrank (ResidueField B) (CotangentSpace B) ≤ d := by
    refine le_trans (finrank_cotangentSpace_le_of_span B sB hspan_mB) ?_
    calc sB.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := Fintype.card_fin d
  -- Part B: ringKrullDim B = d
  have hdimR : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← IsRegularLocalRing.reg, hcot]
  have hdimB_le : ringKrullDim B ≤ (d : WithBot ℕ∞) :=
    ringKrullDim_quotient_span_singleton_le x hx_min hdimR.le
  obtain ⟨kB, hkB_eq, _⟩ := exists_nat_ringKrullDim (R := B)
  have hkB_le_d : kB ≤ d := by
    rw [hkB_eq] at hdimB_le
    exact_mod_cast hdimB_le
  obtain ⟨ysB, N, hlenB, hmemB, hpowB⟩ := exists_m_primary_list kB (R := B) hkB_eq.le
  have hlift : ∀ z ∈ maximalIdeal B, ∃ r ∈ maximalIdeal R, mk r = z := by
    intro z hz
    rw [← hm_map, Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective] at hz
    rcases hz with ⟨r, hr, rfl⟩
    have hr_m : r ∈ maximalIdeal R := by
      have : r ∈ maximalIdeal R ⊔ I := Ideal.mem_sup_left hr
      rwa [sup_eq_left.mpr hI_le] at this
    exact ⟨r, hr_m, rfl⟩
  let liftElem : B → R := fun z =>
    if hz : z ∈ maximalIdeal B then (hlift z hz).choose else 0
  let ysR : List R := ysB.map liftElem
  have hmap_ofList : (Ideal.ofList ysR).map mk = Ideal.ofList ysB := by
    have haux : ∀ (l : List B), (∀ z ∈ l, z ∈ maximalIdeal B) →
        (Ideal.ofList (l.map liftElem)).map mk = Ideal.ofList l := by
      intro l
      induction l with
      | nil => intro _; simp [Ideal.ofList]
      | cons z zs ih_l =>
        intro hl
        have hzm : z ∈ maximalIdeal B := hl z List.mem_cons_self
        have hmk_z : mk (liftElem z) = z := by
          simp only [liftElem, dif_pos hzm]
          exact (hlift z hzm).choose_spec.2
        rw [List.map_cons, ofList_cons, ofList_cons, Ideal.map_sup,
          Ideal.map_span, Set.image_singleton, hmk_z,
          ih_l (fun w hw => hl w (List.mem_cons_of_mem z hw))]
    exact haux ysB hmemB
  have hpowR : maximalIdeal R ^ N ≤ Ideal.ofList (x :: ysR) := by
    intro a ha
    have hmk_a : mk a ∈ maximalIdeal B ^ N := by
      rw [← hm_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem mk ha
    have hmk_in : mk a ∈ (Ideal.ofList ysR).map mk := by
      rw [hmap_ofList]
      exact hpowB hmk_a
    have hcomap : a ∈ ((Ideal.ofList ysR).map mk).comap mk := hmk_in
    have hker : Ideal.comap mk ⊥ = I := Ideal.mk_ker
    rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective, hker] at hcomap
    rw [ofList_cons, sup_comm]
    exact hcomap
  let sR : Finset R := (x :: ysR).toFinset
  have hsR_card : sR.card ≤ kB + 1 := by
    calc sR.card ≤ (x :: ysR).length := List.toFinset_card_le _
      _ = ysB.length + 1 := by simp [ysR]
      _ ≤ kB + 1 := Nat.add_le_add_right hlenB 1
  have hsR_span : Ideal.span (sR : Set R) = Ideal.ofList (x :: ysR) := by
    rw [Ideal.ofList]
    congr 1
    ext r
    simp [sR]
  have hsR_le_m : Ideal.span (sR : Set R) ≤ maximalIdeal R := by
    rw [Ideal.span_le]
    intro r hr
    simp only [sR, Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hxm
    · rw [List.mem_map] at hr
      rcases hr with ⟨z, hz, rfl⟩
      have hzm : z ∈ maximalIdeal B := hmemB z hz
      simp only [liftElem, dif_pos hzm]
      exact (hlift z hzm).choose_spec.1
  have hminR : maximalIdeal R ∈ (Ideal.span (sR : Set R)).minimalPrimes := by
    refine ⟨⟨(maximalIdeal.isMaximal R).isPrime, hsR_le_m⟩, ?_⟩
    intro q ⟨hq_prime, hq_ge⟩ _
    intro a ha
    have haN : a ^ N ∈ q := hq_ge (hsR_span.symm ▸ hpowR (Ideal.pow_mem_pow ha N))
    exact hq_prime.mem_of_pow_mem N haN
  have hhtR := krull_altitude_theorem (kB + 1) sR hsR_card (maximalIdeal R) hminR
  have hd_le_kB : d ≤ kB := by
    have h1 := IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim (R := R)
    rw [hdimR] at h1
    have h2 : ((d + 1 : ℕ) : ℕ∞) ≤ ((kB + 1 : ℕ) : ℕ∞) := by
      have h3 : (maximalIdeal R).primeHeight = ((d + 1 : ℕ) : ℕ∞) := WithBot.coe_inj.mp h1
      rwa [h3] at hhtR
    have h4 : d + 1 ≤ kB + 1 := by exact_mod_cast h2
    omega
  have hkB_eq_d : kB = d := le_antisymm hkB_le_d hd_le_kB
  have hdimB_eq : ringKrullDim B = (d : WithBot ℕ∞) := by rw [hkB_eq, hkB_eq_d]
  have hd_le_cotB : d ≤ Module.finrank (ResidueField B) (CotangentSpace B) := by
    have h := ringKrullDim_le_finrank_cotangentSpace (R := B)
    rw [hdimB_eq] at h
    exact_mod_cast h
  have hcotB_eq : Module.finrank (ResidueField B) (CotangentSpace B) = d :=
    le_antisymm hcotB_le hd_le_cotB
  refine ⟨⟨?_⟩, hcotB_eq⟩
  rw [hcotB_eq, hdimB_eq]

private lemma isDomain_of_isRegularLocalRing_aux (d : ℕ) :
    ∀ {R : Type} [CommRing R] [IsRegularLocalRing R],
      Module.finrank (ResidueField R) (CotangentSpace R) = d → IsDomain R := by
  induction d with
  | zero =>
    intro R _ _ hcot
    have hfield : IsField R := (IsLocalRing.finrank_cotangentSpace_eq_zero_iff).mp hcot
    letI : Field R := hfield.toField
    infer_instance
  | succ d ih =>
    intro R _ _ hcot
    have hdimR : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.reg, hcot]
    obtain ⟨x, hxm, hx_sq, hx_min⟩ :=
      exists_mem_maximal_not_sq_not_minimalPrimes hcot hdimR
    let I : Ideal R := Ideal.span {x}
    have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
    letI : IsLocalRing (R ⧸ I) := quotient_isLocalRing_of_le_maximalIdeal I hI_le
    obtain ⟨hregB, hcotB⟩ :=
      isRegularLocalRing_quotient_of_not_mem_sq hcot hxm hx_sq hx_min
    letI : IsRegularLocalRing (R ⧸ I) := hregB
    haveI : IsDomain (R ⧸ I) := ih hcotB
    haveI : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
    obtain ⟨Q, hQ_min, hQ_le⟩ :=
      Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := I) bot_le
    haveI : Q.IsPrime := hQ_min.1.1
    have hx_not_Q : x ∉ Q := hx_min Q hQ_min
    have hQ_smul : Q ≤ I • Q := by
      intro q hq
      rcases Ideal.mem_span_singleton.mp (hQ_le hq) with ⟨r, rfl⟩
      have hr : r ∈ Q := ((‹Q.IsPrime›.mem_or_mem hq).resolve_left hx_not_Q)
      change x * r ∈ I • Q
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) hr
    have hjac : I ≤ (⊥ : Ideal R).jacobson := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact hI_le
    have hQ_bot : Q = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I Q (IsNoetherian.noetherian Q) hQ_smul hjac
    have hbot_prime : (⊥ : Ideal R).IsPrime := hQ_bot ▸ ‹Q.IsPrime›
    haveI : NoZeroDivisors R :=
      ⟨fun {a b} hab => by
        have hmem : a * b ∈ (⊥ : Ideal R) := Ideal.mem_bot.mpr hab
        rcases hbot_prime.mem_or_mem hmem with ha | hb
        · exact Or.inl (Ideal.mem_bot.mp ha)
        · exact Or.inr (Ideal.mem_bot.mp hb)⟩
    exact NoZeroDivisors.to_isDomain R

/-! ### Module 4: Flatness Extensions and Single-Regular-Element Local Criterion -/

@[ext]
private structure FrobRing (R : Type) where
  val : R

private instance {R : Type} [CommRing R] : CommRing (FrobRing R) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  mul a b := ⟨a.val * b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  npow n a := ⟨a.val ^ n⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul a.val n
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext; exact zero_zsmul a.val
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  npow_zero _ := by ext; exact pow_zero _
  npow_succ n a := by ext; exact pow_succ a.val n
  zero_mul _ := by ext; exact zero_mul _
  mul_zero _ := by ext; exact mul_zero _
  left_distrib _ _ _ := by ext; exact left_distrib _ _ _
  right_distrib _ _ _ := by ext; exact right_distrib _ _ _
  mul_comm _ _ := by ext; exact mul_comm _ _
  natCast_zero := by ext; exact Nat.cast_zero
  natCast_succ n := by ext; exact Nat.cast_succ n
  intCast_ofNat n := by ext; exact Int.cast_natCast n
  intCast_negSucc n := by ext; exact Int.cast_negSucc n

private def toFrobRing (R : Type) [CommRing R] : R ≃+* FrobRing R where
  toFun r := ⟨r⟩
  invFun s := s.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma flat_comp_toFrobRing_iff {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    ((toFrobRing B).toRingHom.comp f).Flat ↔ f.Flat := by
  constructor
  · intro h
    have hsymm : (toFrobRing B).symm.toRingHom.Flat :=
      RingHom.Flat.of_bijective (toFrobRing B).symm.bijective
    have hcomp : ((toFrobRing B).symm.toRingHom.comp ((toFrobRing B).toRingHom.comp f)).Flat :=
      RingHom.Flat.comp h hsymm
    have heq : (toFrobRing B).symm.toRingHom.comp ((toFrobRing B).toRingHom.comp f) = f := by
      ext a; rfl
    rwa [heq] at hcomp
  · intro h
    exact RingHom.Flat.comp h (RingHom.Flat.of_bijective (toFrobRing B).bijective)

private lemma flat_of_exact {R : Type} [CommRing R]
    {N₁ N₂ N₃ : Type} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]
    (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    [Module.Flat R N₁] [Module.Flat R N₃] : Module.Flat R N₂ := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hcomm_g : I.subtype.lTensor N₃ (g.rTensor I z) = g.rTensor R (I.subtype.lTensor N₂ z) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  have hinj₃ : Function.Injective (I.subtype.lTensor N₃) :=
    Module.Flat.iff_lTensor_injective'.mp inferInstance I
  have hgz : g.rTensor I z = 0 := by
    apply hinj₃
    rw [hcomm_g, hz, map_zero, map_zero]
  have hex_I : Function.Exact (f.rTensor I) (g.rTensor I) := rTensor_exact I hex hg
  obtain ⟨z₁, rfl⟩ := (hex_I z).mp hgz
  have hcomm_f : f.rTensor R (I.subtype.lTensor N₁ z₁) =
      I.subtype.lTensor N₂ (f.rTensor I z₁) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
  have hinj_fR : Function.Injective (f.rTensor R) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := R) f hf
  have hz₁_R : I.subtype.lTensor N₁ z₁ = 0 := by
    apply hinj_fR
    rw [hcomm_f, hz, map_zero]
  have hinj₁ : Function.Injective (I.subtype.lTensor N₁) :=
    Module.Flat.iff_lTensor_injective'.mp inferInstance I
  have hz₁ : z₁ = 0 := hinj₁ (by rw [hz₁_R, map_zero])
  rw [hz₁, map_zero]

private lemma frobenius_quot_pow_hom_ker {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime]
    [CharP A p] (x : A) (k : ℕ) (hk : k ≤ p) :
    ∀ a ∈ Ideal.span {x},
      ((Ideal.Quotient.mk (Ideal.span {x ^ k})).comp (frobenius A p)) a = 0 := by
  intro a ha
  rcases Ideal.mem_span_singleton.mp ha with ⟨r, rfl⟩
  rw [RingHom.comp_apply, frobenius_def, mul_pow, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact ⟨x ^ (p - k) * r ^ p, by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]⟩

private def frobQuotHom {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (x : A) (k : ℕ) (hk : k ≤ p) :
    (A ⧸ Ideal.span {x}) →+* FrobRing (A ⧸ Ideal.span {x ^ k}) :=
  (toFrobRing (A ⧸ Ideal.span {x ^ k})).toRingHom.comp
    (Ideal.Quotient.lift (Ideal.span {x})
      ((Ideal.Quotient.mk (Ideal.span {x ^ k})).comp (frobenius A p))
      (frobenius_quot_pow_hom_ker p x k hk))

private lemma flat_quotient_pow_frobenius {A : Type} [CommRing A] [IsDomain A]
    (p : ℕ) [Fact p.Prime] [CharP A p] {x : A} (hx0 : x ≠ 0)
    [CharP (A ⧸ Ideal.span {x}) p]
    (hflatB : (frobenius (A ⧸ Ideal.span {x}) p).Flat) :
    (Ideal.Quotient.lift (Ideal.span {x})
      ((Ideal.Quotient.mk (Ideal.span {x ^ p})).comp (frobenius A p))
      (frobenius_quot_pow_hom_ker p x p le_rfl)).Flat := by
  let B := A ⧸ Ideal.span {x}
  have hflatBF : ((toFrobRing B).toRingHom.comp (frobenius B p)).Flat :=
    (flat_comp_toFrobRing_iff (frobenius B p)).mpr hflatB
  have hind : ∀ (k : ℕ) (hk : k ≤ p), (frobQuotHom p x k hk).Flat := by
    intro k
    induction k with
    | zero =>
      intro hk
      let Q₀ := FrobRing (A ⧸ Ideal.span {x ^ 0})
      letI : Algebra B Q₀ := (frobQuotHom p x 0 hk).toAlgebra
      change Module.Flat B Q₀
      haveI : Subsingleton Q₀ :=
        ⟨fun u v => by
          ext
          obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u.val
          obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective v.val
          rw [← ha, ← hb, Ideal.Quotient.eq, pow_zero, Ideal.span_singleton_one]
          trivial⟩
      rw [Module.Flat.iff_lTensor_injective']
      intro I
      haveI : Subsingleton (Q₀ ⊗[B] I) :=
        ⟨fun u v => by
          have hz : ∀ w : Q₀ ⊗[B] I, w = 0 := fun w =>
            TensorProduct.induction_on w rfl
              (fun q i => by rw [Subsingleton.elim q 0, zero_tmul])
              (fun w₁ w₂ h₁ h₂ => by rw [h₁, h₂, add_zero])
          rw [hz u, hz v]⟩
      exact fun u v _ => Subsingleton.elim u v
    | succ k ih =>
      intro hk
      have hk_le : k ≤ p := Nat.le_of_succ_le hk
      let BF := FrobRing B
      let Q₁ := FrobRing (A ⧸ Ideal.span {x ^ (k + 1)})
      let Q₀ := FrobRing (A ⧸ Ideal.span {x ^ k})
      letI : Algebra B BF := ((toFrobRing B).toRingHom.comp (frobenius B p)).toAlgebra
      letI : Algebra B Q₁ := (frobQuotHom p x (k + 1) hk).toAlgebra
      letI : Algebra B Q₀ := (frobQuotHom p x k hk_le).toAlgebra
      haveI : Module.Flat B BF := hflatBF
      haveI : Module.Flat B Q₀ := ih hk_le
      change Module.Flat B Q₁
      have hspan_le : Ideal.span {x ^ (k + 1)} ≤ Ideal.span {x ^ k} := by
        rw [Ideal.span_le, Set.singleton_subset_iff, pow_succ]
        exact Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_singleton _))
      let g : Q₁ →ₗ[B] Q₀ :=
        { toFun := fun q => ⟨Ideal.Quotient.factor hspan_le q.val⟩
          map_add' := fun q₁ q₂ => by
            ext
            exact map_add (Ideal.Quotient.factor hspan_le) q₁.val q₂.val
          map_smul' := fun b q => by
            ext
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
            obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective q.val
            have hq : q = ⟨Ideal.Quotient.mk _ s⟩ := by ext; exact hs.symm
            rw [hq]
            rfl }
      have hg_surj : Function.Surjective g := by
        intro q
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective q.val
        refine ⟨⟨Ideal.Quotient.mk _ s⟩, ?_⟩
        ext
        exact hs
      let μ₀ : A →ₗ[A] A ⧸ Ideal.span {x ^ (k + 1)} :=
        (Submodule.mkQ (Ideal.span {x ^ (k + 1)})).comp (LinearMap.mulRight A (x ^ k))
      have hμ₀_ker : Ideal.span {x} ≤ LinearMap.ker μ₀ := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        change (Ideal.Quotient.mk (Ideal.span {x ^ (k + 1)}) (x * x ^ k)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← pow_succ']
        exact Ideal.subset_span (Set.mem_singleton _)
      let μA : (A ⧸ Ideal.span {x}) →ₗ[A] (A ⧸ Ideal.span {x ^ (k + 1)}) :=
        Submodule.liftQ (Ideal.span {x}) μ₀ hμ₀_ker
      let f : BF →ₗ[B] Q₁ :=
        { toFun := fun m => ⟨μA m.val⟩
          map_add' := fun m₁ m₂ => by
            ext
            exact map_add μA m₁.val m₂.val
          map_smul' := fun b m => by
            ext
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
            obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective m.val
            have hm' : m = ⟨Ideal.Quotient.mk _ s⟩ := by ext; exact hs.symm
            rw [hm']
            change Ideal.Quotient.mk (Ideal.span {x ^ (k + 1)}) ((a ^ p * s) * x ^ k) =
              Ideal.Quotient.mk (Ideal.span {x ^ (k + 1)}) (a ^ p * (s * x ^ k))
            rw [mul_assoc] }
      have hf_inj : Function.Injective f := by
        intro m₁ m₂ hm
        ext
        obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective m₁.val
        obtain ⟨s₂, hs₂⟩ := Ideal.Quotient.mk_surjective m₂.val
        rw [← hs₁, ← hs₂]
        have hval : μA (Ideal.Quotient.mk _ s₁) = μA (Ideal.Quotient.mk _ s₂) := by
          rw [hs₁, hs₂]
          exact congrArg FrobRing.val hm
        have hdiff : (s₁ - s₂) * x ^ k ∈ Ideal.span {x ^ (k + 1)} := by
          have h1 : Ideal.Quotient.mk (Ideal.span {x ^ (k + 1)}) ((s₁ - s₂) * x ^ k) = 0 := by
            rw [sub_mul]
            exact sub_eq_zero.mpr hval
          exact Ideal.Quotient.eq_zero_iff_mem.mp h1
        rcases Ideal.mem_span_singleton.mp hdiff with ⟨r, hr⟩
        have hxk_ne : x ^ k ≠ 0 := pow_ne_zero k hx0
        have heq_mul : (s₁ - s₂) * x ^ k = (x * r) * x ^ k := by
          rw [hr, pow_succ]
          ring
        have hsub_eq : s₁ - s₂ = x * r := mul_right_cancel₀ hxk_ne heq_mul
        rw [Ideal.Quotient.eq]
        exact Ideal.mem_span_singleton.mpr ⟨r, hsub_eq⟩
      have hex : Function.Exact f g := by
        intro q
        obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective q.val
        have hq : q = ⟨Ideal.Quotient.mk _ t⟩ := by ext; exact ht.symm
        rw [hq]
        change g ⟨Ideal.Quotient.mk _ t⟩ = 0 ↔
          ∃ m : BF, f m = ⟨Ideal.Quotient.mk _ t⟩
        constructor
        · intro hg0
          have ht_mem : t ∈ Ideal.span {x ^ k} := by
            have h0 : Ideal.Quotient.mk (Ideal.span {x ^ k}) t = 0 :=
              congrArg FrobRing.val hg0
            exact Ideal.Quotient.eq_zero_iff_mem.mp h0
          rcases Ideal.mem_span_singleton.mp ht_mem with ⟨s, rfl⟩
          refine ⟨⟨Ideal.Quotient.mk _ s⟩, ?_⟩
          ext
          change Ideal.Quotient.mk (Ideal.span {x ^ (k + 1)}) (s * x ^ k) =
            Ideal.Quotient.mk (Ideal.span {x ^ (k + 1)}) (x ^ k * s)
          rw [mul_comm]
        · rintro ⟨m, hm⟩
          obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective m.val
          have hm' : m = ⟨Ideal.Quotient.mk _ s⟩ := by ext; exact hs.symm
          have hval : Ideal.Quotient.mk (Ideal.span {x ^ (k + 1)}) (s * x ^ k) =
              Ideal.Quotient.mk (Ideal.span {x ^ (k + 1)}) t := by
            rw [hm'] at hm
            exact congrArg FrobRing.val hm
          have hdiff : s * x ^ k - t ∈ Ideal.span {x ^ (k + 1)} :=
            (Submodule.Quotient.eq _).mp hval
          have h1 : s * x ^ k ∈ Ideal.span {x ^ k} :=
            Ideal.mem_span_singleton.mpr ⟨s, mul_comm _ _⟩
          have h2 : s * x ^ k - (s * x ^ k - t) ∈ Ideal.span {x ^ k} :=
            (Ideal.span {x ^ k}).sub_mem h1 (hspan_le hdiff)
          have ht_in : t ∈ Ideal.span {x ^ k} := by simpa using h2
          ext
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ht_in
      exact flat_of_exact f g hf_inj hg_surj hex
  exact (flat_comp_toFrobRing_iff _).mp (hind p le_rfl)

private lemma finite_tensorProduct_of_fg {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M] [Module.Finite S M]
    (I : Ideal R) (hI : I.FG) : Module.Finite S (M ⊗[R] I) := by
  classical
  obtain ⟨sM, hsM⟩ := Module.Finite.fg_top (R := S) (M := M)
  obtain ⟨sI, hsI⟩ := hI
  let gens : Finset (M ⊗[R] I) := (sM ×ˢ sI.attach).image fun p =>
    p.1 ⊗ₜ[R] (⟨p.2.1, hsI ▸ Submodule.subset_span p.2.2⟩ : I)
  refine ⟨⟨gens, ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  refine TensorProduct.induction_on z (Submodule.zero_mem _) (fun m a => ?_)
    (fun u v hu hv => Submodule.add_mem _ hu hv)
  have hm : m ∈ Submodule.span S (sM : Set M) := hsM.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun m' _ => m' ⊗ₜ[R] a ∈ Submodule.span S (gens : Set (M ⊗[R] I)))
    (fun m' hm' => ?_) (by dsimp only; rw [zero_tmul]; exact Submodule.zero_mem _)
    (fun m₁ m₂ _ _ h₁ h₂ => by dsimp only at h₁ h₂ ⊢; rw [add_tmul]; exact Submodule.add_mem _ h₁ h₂)
    (fun s m' _ h' => by dsimp only at h' ⊢; rw [← smul_tmul']; exact Submodule.smul_mem _ s h') hm
  have ha : a.1 ∈ Ideal.span (sI : Set R) := hsI.symm ▸ a.2
  have hmem : ∀ r (hr : r ∈ Ideal.span (sI : Set R)),
      m' ⊗ₜ[R] (⟨r, hsI ▸ hr⟩ : I) ∈ Submodule.span S (gens : Set (M ⊗[R] I)) := by
    intro r hr
    refine Submodule.span_induction (p := fun r' hr' =>
        m' ⊗ₜ[R] (⟨r', hsI ▸ hr'⟩ : I) ∈ Submodule.span S (gens : Set (M ⊗[R] I)))
      (fun r' hr' => Submodule.subset_span (Finset.mem_image.mpr
        ⟨(m', ⟨r', hr'⟩), Finset.mem_product.mpr ⟨hm', Finset.mem_attach _ _⟩, rfl⟩))
      (by
        dsimp only
        have : (⟨0, hsI ▸ Submodule.zero_mem _⟩ : I) = 0 := rfl
        rw [this, tmul_zero]
        exact Submodule.zero_mem _)
      (fun r₁ r₂ hr₁ hr₂ h₁ h₂ => by
        dsimp only at h₁ h₂ ⊢
        have : (⟨r₁ + r₂, hsI ▸ Submodule.add_mem _ hr₁ hr₂⟩ : I) =
            (⟨r₁, hsI ▸ hr₁⟩ : I) + (⟨r₂, hsI ▸ hr₂⟩ : I) := rfl
        rw [this, tmul_add]
        exact Submodule.add_mem _ h₁ h₂)
      (fun c r' hr' h' => by
        dsimp only at h' ⊢
        have : (⟨c • r', hsI ▸ Submodule.smul_mem _ c hr'⟩ : I) =
            c • (⟨r', hsI ▸ hr'⟩ : I) := rfl
        rw [this, tmul_smul, ← algebraMap_smul S c]
        exact Submodule.smul_mem _ (algebraMap R S c) h') hr
  exact hmem a.1 ha

private lemma span_singleton_le_ker_comp {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : R) :
    ∀ a ∈ Ideal.span {x}, ((Ideal.Quotient.mk (Ideal.span {φ x})).comp φ) a = 0 := by
  intro a ha
  rcases Ideal.mem_span_singleton.mp ha with ⟨r, rfl⟩
  rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton.mpr ⟨φ r, rfl⟩

private lemma flat_baseChange_quotient {R S : Type} [CommRing R] [CommRing S]
    {φ : R →+* S} {x : R}
    (hflat_bar : (Ideal.Quotient.lift (Ideal.span {x})
      ((Ideal.Quotient.mk (Ideal.span {φ x})).comp φ)
      (span_singleton_le_ker_comp φ x)).Flat) :
    letI : Algebra R S := φ.toAlgebra
    Module.Flat (R ⧸ Ideal.span {x}) ((R ⧸ Ideal.span {x}) ⊗[R] S) := by
  letI : Algebra R S := φ.toAlgebra
  let RBar := R ⧸ Ideal.span {x}
  let SBar := S ⧸ Ideal.span {φ x}
  let qR : R →+* RBar := Ideal.Quotient.mk (Ideal.span {x})
  let qS : S →+* SBar := Ideal.Quotient.mk (Ideal.span {φ x})
  let φBar : RBar →+* SBar :=
    Ideal.Quotient.lift (Ideal.span {x}) (qS.comp φ) (span_singleton_le_ker_comp φ x)
  let S' := FrobRing SBar
  let φBar' : RBar →+* S' := (toFrobRing SBar).toRingHom.comp φBar
  letI : Algebra RBar S' := φBar'.toAlgebra
  letI : Algebra R S' := (φBar'.comp qR).toAlgebra
  haveI : IsScalarTower R RBar S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Flat RBar S' := (flat_comp_toFrobRing_iff φBar).mpr hflat_bar
  let fwdBil : RBar →ₗ[RBar] (S →ₗ[R] S') :=
    { toFun := fun rBar =>
        { toFun := fun s => ⟨φBar rBar * qS s⟩
          map_add' := fun s₁ s₂ => by
            ext
            change φBar rBar * qS (s₁ + s₂) = φBar rBar * qS s₁ + φBar rBar * qS s₂
            rw [map_add, mul_add]
          map_smul' := fun r s => by
            ext
            change φBar rBar * qS (φ r * s) = φBar (qR r) * (φBar rBar * qS s)
            have hr : φBar (qR r) = qS (φ r) := rfl
            rw [hr, map_mul]
            ring }
      map_add' := fun r₁ r₂ => by
        apply LinearMap.ext; intro s
        ext
        change φBar (r₁ + r₂) * qS s = φBar r₁ * qS s + φBar r₂ * qS s
        rw [map_add, add_mul]
      map_smul' := fun c rBar => by
        apply LinearMap.ext; intro s
        ext
        change φBar (c * rBar) * qS s = φBar c * (φBar rBar * qS s)
        rw [map_mul, mul_assoc] }
  let fwd : (RBar ⊗[R] S) →ₗ[RBar] S' := AlgebraTensorModule.lift fwdBil
  let invFun : S' → (RBar ⊗[R] S) := fun s' =>
    Quotient.liftOn' s'.val (fun s => (1 : RBar) ⊗ₜ[R] s) (fun s₁ s₂ h => by
      have hmem : s₁ - s₂ ∈ Ideal.span {φ x} :=
        (Submodule.Quotient.eq (Ideal.span {φ x})).mp (Quotient.sound' h)
      rcases Ideal.mem_span_singleton.mp hmem with ⟨t, ht⟩
      rw [← sub_eq_zero, ← tmul_sub, ht]
      have hxt : φ x * t = x • t := rfl
      have hx1 : x • (1 : RBar) = 0 := by
        change qR x * 1 = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton x)
      rw [hxt, ← smul_tmul, hx1, zero_tmul])
  let inv : S' →ₗ[RBar] (RBar ⊗[R] S) :=
    { toFun := invFun
      map_add' := fun u₁ u₂ => by
        obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective u₁.val
        obtain ⟨s₂, hs₂⟩ := Ideal.Quotient.mk_surjective u₂.val
        have hu₁ : u₁ = ⟨qS s₁⟩ := by ext; exact hs₁.symm
        have hu₂ : u₂ = ⟨qS s₂⟩ := by ext; exact hs₂.symm
        have hu₁₂ : u₁ + u₂ = ⟨qS (s₁ + s₂)⟩ := by
          ext
          change u₁.val + u₂.val = qS (s₁ + s₂)
          rw [← hs₁, ← hs₂, map_add]
        rw [hu₁₂, hu₁, hu₂]
        exact tmul_add (1 : RBar) s₁ s₂
      map_smul' := fun rBar u => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rBar
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective u.val
        have hu : u = ⟨qS s⟩ := by ext; exact hs.symm
        have hru : (qR r) • u = ⟨qS (φ r * s)⟩ := by
          ext
          change φBar (qR r) * u.val = qS (φ r * s)
          rw [← hs]
          exact (map_mul qS (φ r) s).symm
        rw [hru, hu]
        change (1 : RBar) ⊗ₜ[R] (r • s) = (qR r) • ((1 : RBar) ⊗ₜ[R] s)
        rw [← smul_tmul, smul_tmul']
        have : r • (1 : RBar) = (qR r) • (1 : RBar) := rfl
        rw [this] }
  let e : (RBar ⊗[R] S) ≃ₗ[RBar] S' :=
    LinearEquiv.ofLinear fwd inv
      (by
        apply LinearMap.ext; intro u
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective u.val
        have hu : u = ⟨qS s⟩ := by ext; exact hs.symm
        rw [hu]
        ext
        change φBar 1 * qS s = qS s
        rw [map_one, one_mul])
      (by
        apply LinearMap.ext; intro z
        refine TensorProduct.induction_on z (by simp) (fun rBar s => ?_)
          (fun z₁ z₂ h₁ h₂ => ?_)
        · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rBar
          change (1 : RBar) ⊗ₜ[R] (r • s) = (qR r) ⊗ₜ[R] s
          rw [← smul_tmul]
          have : r • (1 : RBar) = qR r := by
            change qR r * 1 = qR r
            rw [mul_one]
          rw [this]
        · simp only [LinearMap.comp_apply, LinearMap.id_apply] at h₁ h₂ ⊢
          rw [map_add, map_add, h₁, h₂])
  exact Module.Flat.of_linearEquiv e

private lemma pi_lTensor_eq_zero_of_ker {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) (I : Ideal R)
    (hflat : Module.Flat (R ⧸ Ideal.span {x}) ((R ⧸ Ideal.span {x}) ⊗[R] M))
    (z : M ⊗[R] I) (hz : I.subtype.lTensor M z = 0) :
    let qR : R →+* R ⧸ Ideal.span {x} := Ideal.Quotient.mk (Ideal.span {x})
    let J : Ideal (R ⧸ Ideal.span {x}) := Ideal.map qR I
    let π : I →ₗ[R] J :=
      { toFun := fun a => ⟨qR a.1, Ideal.mem_map_of_mem qR a.2⟩
        map_add' := fun a₁ a₂ => Subtype.ext (map_add qR a₁.1 a₂.1)
        map_smul' := fun r a => Subtype.ext (by change qR (r * a.1) = r • qR a.1; rw [map_mul]; rfl) }
    π.lTensor M z = 0 := by
  let Rk := R ⧸ Ideal.span {x}
  let Mk := Rk ⊗[R] M
  let qR : R →+* Rk := Ideal.Quotient.mk (Ideal.span {x})
  let J : Ideal Rk := Ideal.map qR I
  let π : I →ₗ[R] J :=
    { toFun := fun a => ⟨qR a.1, Ideal.mem_map_of_mem qR a.2⟩
      map_add' := fun a₁ a₂ => Subtype.ext (map_add qR a₁.1 a₂.1)
      map_smul' := fun r a => Subtype.ext (by change qR (r * a.1) = r • qR a.1; rw [map_mul]; rfl) }
  let eJ : Mk ⊗[Rk] J ≃ₗ[R] M ⊗[R] J :=
    ((TensorProduct.comm Rk Mk J).restrictScalars R) ≪≫ₗ
      ((AlgebraTensorModule.cancelBaseChange R Rk Rk J M).restrictScalars R) ≪≫ₗ
      (TensorProduct.comm R J M)
  let eR : Mk ⊗[Rk] Rk ≃ₗ[R] M ⊗[R] Rk :=
    ((TensorProduct.comm Rk Mk Rk).restrictScalars R) ≪≫ₗ
      ((AlgebraTensorModule.cancelBaseChange R Rk Rk Rk M).restrictScalars R) ≪≫ₗ
      (TensorProduct.comm R Rk M)
  let πR : R →ₗ[R] Rk := (Ideal.Quotient.mkₐ R (Ideal.span {x})).toLinearMap
  have hcomm : ∀ w : M ⊗[R] I,
      J.subtype.lTensor Mk (eJ.symm (π.lTensor M w)) =
        eR.symm (πR.lTensor M (I.subtype.lTensor M w)) := by
    intro w
    refine TensorProduct.induction_on w
      (by rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero])
      (fun s a => ?_)
      (fun u v hu hv => by rw [map_add, map_add, map_add, hu, hv, map_add, map_add, map_add])
    simp only [eJ, eR, π, πR, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.restrictScalars_symm_apply, LinearMap.lTensor_tmul,
      TensorProduct.comm_symm_tmul, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    rfl
  have hinj : Function.Injective (J.subtype.lTensor Mk) :=
    Module.Flat.iff_lTensor_injective'.mp hflat J
  apply eJ.symm.injective
  apply hinj
  rw [hcomm z, hz, map_zero, map_zero, map_zero, map_zero]

private lemma flat_of_regular_quotient_flat {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S]
    {φ : R →+* S} (h_map : Ideal.map φ (maximalIdeal R) ≤ maximalIdeal S)
    {x : R} (hxm : x ∈ maximalIdeal R) (hφx_reg : ∀ s : S, φ x * s = 0 → s = 0)
    (hflat_bar : (Ideal.Quotient.lift (Ideal.span {x})
      ((Ideal.Quotient.mk (Ideal.span {φ x})).comp φ)
      (span_singleton_le_ker_comp φ x)).Flat) :
    φ.Flat := by
  letI : Algebra R S := φ.toAlgebra
  haveI : IsScalarTower R S S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hflat_Mk : Module.Flat (R ⧸ Ideal.span {x}) ((R ⧸ Ideal.span {x}) ⊗[R] S) :=
    flat_baseChange_quotient hflat_bar
  let μ : ∀ (I : Ideal R), (S ⊗[R] I) →ₗ[S] S := fun I =>
    AlgebraTensorModule.lift
      { toFun := fun s =>
          { toFun := fun a => s * φ a.1
            map_add' := fun a₁ a₂ => by
              change s * φ (a₁.1 + a₂.1) = s * φ a₁.1 + s * φ a₂.1
              rw [map_add, mul_add]
            map_smul' := fun r a => by
              change s * φ (r * a.1) = φ r * (s * φ a.1)
              rw [map_mul]
              ring }
        map_add' := fun s₁ s₂ => by
          apply LinearMap.ext; intro a
          change (s₁ + s₂) * φ a.1 = s₁ * φ a.1 + s₂ * φ a.1
          rw [add_mul]
        map_smul' := fun c s => by
          apply LinearMap.ext; intro a
          change (c * s) * φ a.1 = c * (s * φ a.1)
          rw [mul_assoc] }
  have hμ_iff : ∀ (I : Ideal R) (w : S ⊗[R] I),
      μ I w = 0 ↔ I.subtype.lTensor S w = 0 := by
    intro I w
    let eSR : (S ⊗[R] R) ≃ₗ[S] S := AlgebraTensorModule.rid R S S
    have hcomp : ∀ t : S ⊗[R] I, eSR (I.subtype.lTensor S t) = μ I t := by
      intro t
      refine TensorProduct.induction_on t (by rw [map_zero, map_zero, map_zero])
        (fun s a => by
          change a.1 • s = s * φ a.1
          change φ a.1 * s = s * φ a.1
          rw [mul_comm])
        (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂])
    rw [← hcomp w]
    exact ⟨fun h => eSR.injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  have hstep : ∀ (I : Ideal R),
      let I' : Ideal R := Submodule.comap (LinearMap.mulLeft R x) I
      let α : I' →ₗ[R] I :=
        { toFun := fun a => ⟨x * a.1, a.2⟩
          map_add' := fun a₁ a₂ => Subtype.ext (mul_add x a₁.1 a₂.1)
          map_smul' := fun r a => Subtype.ext (by change x * (r * a.1) = r * (x * a.1); ring) }
      ∀ z ∈ LinearMap.ker (μ I),
        ∃ v ∈ LinearMap.ker (μ I'), α.baseChange S v = z := by
    intro I I' α z hz
    let qR : R →+* R ⧸ Ideal.span {x} := Ideal.Quotient.mk (Ideal.span {x})
    let J : Ideal (R ⧸ Ideal.span {x}) := Ideal.map qR I
    let π : I →ₗ[R] J :=
      { toFun := fun a => ⟨qR a.1, Ideal.mem_map_of_mem qR a.2⟩
        map_add' := fun a₁ a₂ => Subtype.ext (map_add qR a₁.1 a₂.1)
        map_smul' := fun r a => Subtype.ext (by change qR (r * a.1) = r • qR a.1; rw [map_mul]; rfl) }
    have hπ_surj : Function.Surjective π := by
      rintro ⟨y, hy⟩
      rw [Ideal.mem_map_iff_of_surjective qR Ideal.Quotient.mk_surjective] at hy
      rcases hy with ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    have hex_απ : Function.Exact α π := by
      intro a
      change π a = 0 ↔ ∃ b : I', α b = a
      constructor
      · intro ha0
        have hmem : a.1 ∈ Ideal.span {x} :=
          Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val ha0)
        rcases Ideal.mem_span_singleton.mp hmem with ⟨r, hr⟩
        have hrI' : r ∈ I' := by
          change x * r ∈ I
          rw [← hr]
          exact a.2
        exact ⟨⟨r, hrI'⟩, Subtype.ext hr.symm⟩
      · rintro ⟨b, rfl⟩
        apply Subtype.ext
        change qR (x * b.1) = 0
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x)),
          zero_mul]
    have hαS_eq : (α.baseChange S : S ⊗[R] I' → S ⊗[R] I) = α.lTensor S :=
      LinearMap.baseChange_eq_ltensor α
    have hπS_eq : (π.baseChange S : S ⊗[R] I → S ⊗[R] J) = π.lTensor S :=
      LinearMap.baseChange_eq_ltensor π
    have hex_S : Function.Exact (α.baseChange S) (π.baseChange S) := by
      intro w
      have h := lTensor_exact S hex_απ hπ_surj w
      change π.lTensor S w = 0 ↔ w ∈ Set.range (α.lTensor S) at h
      rwa [← hπS_eq, ← hαS_eq] at h
    have hz_lt : I.subtype.lTensor S z = 0 := (hμ_iff I z).mp hz
    have hπz : π.baseChange S z = 0 := by
      change (π.baseChange S : S ⊗[R] I → S ⊗[R] J) z = 0
      rw [hπS_eq]
      exact pi_lTensor_eq_zero_of_ker x I hflat_Mk z hz_lt
    obtain ⟨v, hv⟩ := (hex_S z).mp hπz
    have hμ_α : ∀ t : S ⊗[R] I', μ I (α.baseChange S t) = φ x * μ I' t := by
      intro t
      refine TensorProduct.induction_on t (by rw [map_zero, map_zero, map_zero, mul_zero])
        (fun s b => ?_)
        (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, map_add, mul_add])
      change s * φ (x * b.1) = φ x * (s * φ b.1)
      rw [map_mul]
      ring
    have hμv : μ I' v = 0 := by
      apply hφx_reg
      rw [← hμ_α v, hv]
      exact hz
    exact ⟨v, hμv, hv⟩
  change Module.Flat R S
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz_ker : z ∈ LinearMap.ker (μ I) := (hμ_iff I z).mpr hz
  let chain : ℕ → Ideal R :=
    fun n => Nat.rec I (fun _ J => Submodule.comap (LinearMap.mulLeft R x) J) n
  have hchain_le : ∀ n : ℕ, chain n ≤ chain (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      exact I.mul_mem_left x hr
    | succ n ih =>
      intro r hr
      exact ih hr
  have hmono : Monotone chain := monotone_nat_of_le_succ hchain_le
  obtain ⟨N, hN⟩ :=
    monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) ⟨chain, hmono⟩
  have hstab : chain (N + 1) ≤ chain N := (hN (N + 1) (Nat.le_succ N)).symm.le
  have hker_fixed : ∀ (JN : Ideal R),
      Submodule.comap (LinearMap.mulLeft R x) JN ≤ JN → LinearMap.ker (μ JN) = ⊥ := by
    intro JN hstab_JN
    let KN : Submodule S (S ⊗[R] JN) := LinearMap.ker (μ JN)
    haveI :=
      finite_tensorProduct_of_fg (R := R) (S := S) (M := S) JN (IsNoetherian.noetherian JN)
    have hKN_smul : KN ≤ (Ideal.span {φ x} : Ideal S) • KN := by
      intro w hw
      obtain ⟨v, hv_ker, rfl⟩ := hstep JN w hw
      let incEq : Submodule.comap (LinearMap.mulLeft R x) JN →ₗ[R] JN :=
        { toFun := fun a => ⟨a.1, hstab_JN a.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let v' : S ⊗[R] JN := incEq.baseChange S v
      have hv'_ker : v' ∈ KN := by
        change μ JN (incEq.baseChange S v) = 0
        have heq_μ : ∀ t : S ⊗[R] (Submodule.comap (LinearMap.mulLeft R x) JN),
            μ JN (incEq.baseChange S t) = μ (Submodule.comap (LinearMap.mulLeft R x) JN) t := by
          intro t
          refine TensorProduct.induction_on t (by rw [map_zero, map_zero, map_zero])
            (fun _ _ => rfl)
            (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, map_add])
        rw [heq_μ v]
        exact hv_ker
      have hα_eq : ∀ t : S ⊗[R] (Submodule.comap (LinearMap.mulLeft R x) JN),
          (LinearMap.baseChange S
            ({ toFun := fun a => ⟨x * a.1, a.2⟩
               map_add' := fun a₁ a₂ => Subtype.ext (mul_add x a₁.1 a₂.1)
               map_smul' := fun r a => Subtype.ext (by change x * (r * a.1) = r * (x * a.1); ring) } :
              Submodule.comap (LinearMap.mulLeft R x) JN →ₗ[R] JN)) t =
            (φ x) • (incEq.baseChange S t) := by
        intro t
        refine TensorProduct.induction_on t (by rw [map_zero, map_zero, smul_zero])
          (fun s a => ?_)
          (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, smul_add])
        change s ⊗ₜ[R] (x • (⟨a.1, hstab_JN a.2⟩ : JN)) =
          (φ x * s) ⊗ₜ[R] (⟨a.1, hstab_JN a.2⟩ : JN)
        rw [← smul_tmul]
        rfl
      rw [hα_eq v]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton (φ x))) hv'_ker
    have hφx_m : φ x ∈ maximalIdeal S := h_map (Ideal.mem_map_of_mem φ hxm)
    have hjac : Ideal.span {φ x} ≤ (⊥ : Ideal S).jacobson := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hφx_m)
    exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (Ideal.span {φ x}) KN (IsNoetherian.noetherian KN) hKN_smul hjac
  have hker_N : LinearMap.ker (μ (chain N)) = ⊥ := hker_fixed (chain N) hstab
  have hker_back_step : ∀ (J : Ideal R),
      LinearMap.ker (μ (Submodule.comap (LinearMap.mulLeft R x) J)) = ⊥ →
      LinearMap.ker (μ J) = ⊥ := by
    intro J hprev
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨v, hv_ker, rfl⟩ := hstep J w hw
    rw [hprev] at hv_ker
    have hv0 : v = 0 := (Submodule.mem_bot S).mp hv_ker
    rw [hv0, map_zero]
    exact Submodule.zero_mem ⊥
  have hback : ∀ n : ℕ, n ≤ N → LinearMap.ker (μ (chain (N - n))) = ⊥ := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa using hker_N
    | succ n ih =>
      intro hn
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have hsucc : N - (n + 1) + 1 = N - n := by omega
      have hprev : LinearMap.ker (μ (chain (N - (n + 1) + 1))) = ⊥ := by
        rw [hsucc]
        exact ih hn'
      exact hker_back_step (chain (N - (n + 1))) hprev
  have hker0 : LinearMap.ker (μ I) = ⊥ := by
    have h := hback N le_rfl
    rw [Nat.sub_self] at h
    exact h
  rw [hker0] at hz_ker
  exact (Submodule.mem_bot S).mp hz_ker

/-! ### Module 5: Leaf 1 — Regular Implies Flat Frobenius (`frobenius_flat_of_isRegularLocalRing`) -/

private lemma frobenius_flat_of_isRegularLocalRing_aux (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ∀ {A : Type} [CommRing A] [IsRegularLocalRing A] [CharP A p],
      Module.finrank (ResidueField A) (CotangentSpace A) = d → (frobenius A p).Flat := by
  induction d with
  | zero =>
    intro A _ _ _ hcot
    have hfield : IsField A := (IsLocalRing.finrank_cotangentSpace_eq_zero_iff).mp hcot
    letI : Field A := hfield.toField
    letI : Algebra A A := (frobenius A p).toAlgebra
    change Module.Flat A A
    infer_instance
  | succ d ih =>
    intro A _ _ _ hcot
    have hp : p.Prime := Fact.out
    haveI : IsDomain A := isDomain_of_isRegularLocalRing_aux (d + 1) hcot
    have hdimA : ringKrullDim A = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.reg, hcot]
    obtain ⟨x, hxm, hx_sq, hx_min⟩ :=
      exists_mem_maximal_not_sq_not_minimalPrimes hcot hdimA
    have hx0 : x ≠ 0 := fun h => hx_sq (h ▸ (maximalIdeal A ^ 2).zero_mem)
    let I : Ideal A := Ideal.span {x}
    have hI_le : I ≤ maximalIdeal A := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
    let B := A ⧸ I
    letI : IsLocalRing B := quotient_isLocalRing_of_le_maximalIdeal I hI_le
    obtain ⟨hregB, hcotB⟩ :=
      isRegularLocalRing_quotient_of_not_mem_sq hcot hxm hx_sq hx_min
    letI : IsRegularLocalRing B := hregB
    have hcharB : ringChar B = p := by
      have hdvd : ringChar B ∣ p := by
        rw [← CharP.cast_eq_zero_iff B (ringChar B) p]
        change Ideal.Quotient.mk I (p : A) = 0
        rw [CharP.cast_eq_zero A p, map_zero]
      rcases hp.eq_one_or_self_of_dvd (ringChar B) hdvd with h1 | hp'
      · exfalso
        have h01 : (1 : B) = 0 := by
          have := CharP.cast_eq_zero B (ringChar B)
          rw [h1, Nat.cast_one] at this
          exact this
        exact one_ne_zero h01
      · exact hp'
    haveI : CharP B p := ringChar.of_eq hcharB
    have hflatB : (frobenius B p).Flat := ih hcotB
    have hflat_quotA := flat_quotient_pow_frobenius p hx0 hflatB
    let S := FrobRing A
    haveI : Nontrivial S :=
      ⟨⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg FrobRing.val h)⟩⟩
    letI : IsLocalRing S :=
      IsLocalRing.of_surjective' (toFrobRing A).toRingHom (toFrobRing A).surjective
    haveI : IsNoetherianRing S :=
      isNoetherianRing_of_surjective A S (toFrobRing A).toRingHom (toFrobRing A).surjective
    let φ : A →+* S := (toFrobRing A).toRingHom.comp (frobenius A p)
    have h_map : Ideal.map φ (maximalIdeal A) ≤ maximalIdeal S := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hu_pow : IsUnit (a ^ p) := hu.map (toFrobRing A).symm.toRingHom
      rcases hu_pow with ⟨u, hu_eq⟩
      have hp_pred : p = 1 + (p - 1) := by
        have := hp.pos
        omega
      have hmul1 : a * (a ^ (p - 1) * ↑u⁻¹) = 1 := by
        calc a * (a ^ (p - 1) * ↑u⁻¹)
            = (a ^ 1 * a ^ (p - 1)) * ↑u⁻¹ := by rw [pow_one, mul_assoc]
          _ = a ^ p * ↑u⁻¹ := by rw [← pow_add, ← hp_pred]
          _ = ↑u * ↑u⁻¹ := by rw [← hu_eq]
          _ = 1 := u.mul_inv
      have hu_a : IsUnit a := isUnit_of_mul_eq_one a (a ^ (p - 1) * ↑u⁻¹) hmul1
      exact ((mem_maximalIdeal a).mp ha) hu_a
    have hφx_reg : ∀ s : S, φ x * s = 0 → s = 0 := by
      intro s hs
      ext
      have hval : x ^ p * s.val = 0 := congrArg FrobRing.val hs
      rcases mul_eq_zero.mp hval with hxp | hs0
      · exact (pow_ne_zero p hx0 hxp).elim
      · exact hs0
    let eQuot_fwd : (S ⧸ Ideal.span {φ x}) →+* (A ⧸ Ideal.span {x ^ p}) :=
      Ideal.Quotient.lift (Ideal.span {φ x})
        ((Ideal.Quotient.mk (Ideal.span {x ^ p})).comp (toFrobRing A).symm.toRingHom)
        (span_singleton_le_ker_comp (toFrobRing A).symm.toRingHom (φ x))
    let eQuot_inv : (A ⧸ Ideal.span {x ^ p}) →+* (S ⧸ Ideal.span {φ x}) :=
      Ideal.Quotient.lift (Ideal.span {x ^ p})
        ((Ideal.Quotient.mk (Ideal.span {φ x})).comp (toFrobRing A).toRingHom)
        (span_singleton_le_ker_comp (toFrobRing A).toRingHom (x ^ p))
    have heQuot_bij : Function.Bijective eQuot_inv := by
      refine Function.bijective_iff_has_inverse.mpr ⟨eQuot_fwd, ?_, ?_⟩
      · intro y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl
      · intro y
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl
    have hcomp_lift :
        (Ideal.Quotient.lift (Ideal.span {x})
          ((Ideal.Quotient.mk (Ideal.span {φ x})).comp φ)
          (span_singleton_le_ker_comp φ x)) =
        eQuot_inv.comp
          (Ideal.Quotient.lift (Ideal.span {x})
            ((Ideal.Quotient.mk (Ideal.span {x ^ p})).comp (frobenius A p))
            (frobenius_quot_pow_hom_ker p x p le_rfl)) := by
      ext a
      rfl
    have hflat_barS :
        (Ideal.Quotient.lift (Ideal.span {x})
          ((Ideal.Quotient.mk (Ideal.span {φ x})).comp φ)
          (span_singleton_le_ker_comp φ x)).Flat := by
      rw [hcomp_lift]
      exact RingHom.Flat.comp hflat_quotA (RingHom.Flat.of_bijective heQuot_bij)
    have hflat_φ : φ.Flat :=
      flat_of_regular_quotient_flat h_map hxm hφx_reg hflat_barS
    exact (flat_comp_toFrobRing_iff (frobenius A p)).mp hflat_φ

private lemma frobenius_flat_of_isRegularLocalRing {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsReduced A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (hreg : IsRegularLocalRing A) : (frobenius A p).Flat := by
  letI : IsRegularLocalRing A := hreg
  exact frobenius_flat_of_isRegularLocalRing_aux p
    (Module.finrank (ResidueField A) (CotangentSpace A)) rfl

end KunzProof

/--
Let $A$ be a reduced Noetherian local ring, $\mathrm{Char}\ A = p$.
Show that the absolute Frobenius $F_A\colon A\to A, a\mapsto a^p$ is flat if and only if $A$ is regular.-/
theorem IsRegularLocalRing.frobenius_flat {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsReduced A] (p : ℕ) [Fact p.Prime] [CharP A p] :
    (frobenius A p).Flat ↔ IsRegularLocalRing A :=
  ⟨KunzProof.isRegularLocalRing_of_frobenius_flat p,
   KunzProof.frobenius_flat_of_isRegularLocalRing p⟩