import Mathlib

open IsLocalRing ModuleCat CategoryTheory

section

variable {R : Type} [CommRing R]

instance : CategoryTheory.HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (ModuleCat R)

noncomputable def moduleDepth (N M : ModuleCat.{0} R) : ℕ∞ :=
  sSup {n : ℕ∞ | ∀ i : ℕ, i < n → Subsingleton (CategoryTheory.Abelian.Ext.{0} N M i)}

noncomputable def Ideal.depth (I : Ideal R) (M : ModuleCat.{0} R) : ℕ∞ :=
  moduleDepth (ModuleCat.of R (R ⧸ I)) M

noncomputable def IsLocalRing.depth [IsLocalRing R] (M : ModuleCat.{0} R) : ℕ∞ :=
  (IsLocalRing.maximalIdeal R).depth M

variable (R)

class IsCohenMacaulayLocalRing : Prop extends IsLocalRing R where
  depth_eq_dim : ringKrullDim R = IsLocalRing.depth (ModuleCat.of R R)

class IsCohenMacaulayRing : Prop where
  CM_localize : ∀ p : Ideal R, ∀ (_ : p.IsPrime), IsCohenMacaulayLocalRing (Localization.AtPrime p)

end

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

section
open IsLocalRing
namespace B43
/-! ### Module 1: Krull's Altitude Theorem, Artinian Quotients, and System of Parameters -/

lemma krull_principal_ideal_local {R : Type*} [CommRing R] [IsNoetherianRing R]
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

lemma krull_principal_ideal {R : Type*} [CommRing R] [IsNoetherianRing R]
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

lemma krull_altitude_theorem (n : ℕ) :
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

lemma ringKrullDim_le_finrank_cotangentSpace {R : Type} [CommRing R]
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

lemma finrank_cotangentSpace_le_of_span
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

lemma isArtinian_of_pow_le {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] :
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

lemma exists_nat_ringKrullDim {R : Type} [CommRing R] [IsLocalRing R]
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

lemma quotient_isLocalRing_of_le_maximalIdeal {R : Type} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I ≤ maximalIdeal R) : IsLocalRing (R ⧸ I) := by
  have hne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

lemma maximalIdeal_map_quotient {R : Type} [CommRing R] [IsLocalRing R]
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

lemma ringKrullDim_quotient_span_singleton_le {R : Type} [CommRing R]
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

lemma ofList_cons {R : Type} [CommRing R] (a : R) (l : List R) :
    Ideal.ofList (a :: l) = Ideal.span {a} ⊔ Ideal.ofList l := by
  rw [Ideal.ofList, Ideal.ofList, ← Ideal.span_union]
  congr 1
  ext r
  simp [List.mem_cons]

lemma exists_pow_maximalIdeal_le_bot_of_forall_prime_eq {R : Type} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R]
    (huniq : ∀ P : Ideal R, P.IsPrime → P = maximalIdeal R) :
    ∃ N : ℕ, maximalIdeal R ^ N ≤ (⊥ : Ideal R) := by
  have hrad : maximalIdeal R ≤ (⊥ : Ideal R).radical := by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨_, hP⟩ => (huniq P hP).ge
  exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)

lemma exists_m_primary_list (d : ℕ) :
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


/-! ### Module 3: Regular Local Rings Are Integral Domains -/

lemma isField_of_maximalIdeal_eq_bot {A : Type} [CommRing A] [IsLocalRing A]
    (hm : maximalIdeal A = ⊥) : IsField A := by
  refine ⟨exists_pair_ne A, mul_comm, fun {a} ha => ?_⟩
  have hnot : a ∉ maximalIdeal A := by rw [hm]; exact ha
  obtain ⟨u, hu⟩ := IsLocalRing.not_mem_maximalIdeal.mp hnot
  exact ⟨↑u⁻¹, by rw [← hu]; exact u.mul_inv⟩

lemma exists_mem_maximal_not_sq_not_minimalPrimes {R : Type} [CommRing R]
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

lemma isRegularLocalRing_quotient_of_not_mem_sq {R : Type} [CommRing R]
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

lemma isDomain_of_isRegularLocalRing_aux (d : ℕ) :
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


end B43
end

section
namespace B81
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
section Block1

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

lemma hasProjectiveDimensionLT_one_of_projective (P : C) [Projective P] :
    HasProjectiveDimensionLT P 1 := by
  letI := HasDerivedCategory.standard C
  letI := HasExt.standard C
  rw [hasProjectiveDimensionLT_iff]
  intro i hi Y e
  ext
  change e.hom = (0 : Ext.{max u v} P Y i).hom
  rw [Ext.zero_hom]
  let W := (HomotopyCategory.subcategoryAcyclic C).W
  let S₀P : CochainComplex C ℤ := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj P
  let S₀Y : CochainComplex C ℤ := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Y
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e_iso_tgt : ((DerivedCategory.singleFunctor C 0).obj Y)⟦(i : ℤ)⟧ ≅
      DerivedCategory.Qh.obj ((q.obj S₀Y)⟦(i : ℤ)⟧) :=
    (DerivedCategory.Qh.commShiftIso (i : ℤ)).symm.app (q.obj S₀Y)
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction DerivedCategory.Qh W
    (e.hom ≫ e_iso_tgt.hom)
  let K : CochainComplex C ℤ := φ.X'.as
  obtain ⟨s₀, hs₀⟩ := q.map_surjective (X := K) (Y := S₀P) φ.s
  obtain ⟨f₀, hf₀⟩ := q.map_surjective (X := K) (Y := S₀Y⟦(i : ℤ)⟧)
    (φ.f ≫ (q.commShiftIso (i : ℤ)).inv.app S₀Y)
  have hs_qiso : QuasiIso s₀ := by
    have hsW : (HomotopyCategory.subcategoryAcyclic C).W φ.s := φ.hs
    rw [← HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W] at hsW
    rw [← hs₀, HomotopyCategory.quotient_map_mem_quasiIso_iff] at hsW
    exact hsW
  haveI : IsIso (HomologicalComplex.homologyMap s₀ 0) :=
    (quasiIsoAt_iff_isIso_homologyMap s₀ 0).mp ((quasiIso_iff s₀).mp hs_qiso 0)
  let isoH : K.homology 0 ≅ P :=
    asIso (HomologicalComplex.homologyMap s₀ 0) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 P
  haveI : Epi (K.homologyπ 0 ≫ isoH.hom) := epi_comp _ _
  let u : P ⟶ K.cycles 0 := Projective.factorThru (𝟙 P) (K.homologyπ 0 ≫ isoH.hom)
  have hu : u ≫ K.homologyπ 0 ≫ isoH.hom = 𝟙 P := Projective.factorThru_comp _ _
  let g₀ : S₀P ⟶ K :=
    HomologicalComplex.mkHomFromSingle (u ≫ K.iCycles 0) (fun k hk => by
      simp [Category.assoc, HomologicalComplex.iCycles_d])
  have hgs : g₀ ≫ s₀ = 𝟙 S₀P := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, g₀,
      HomologicalComplex.mkHomFromSingle_f, Category.assoc]
    rw [← HomologicalComplex.cyclesMap_i]
    rw [← cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P).hom]
    simp only [Category.assoc, Category.id_comp]
    rw [← HomologicalComplex.singleObjCyclesSelfIso_hom,
      ← HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
      ← Category.assoc (HomologicalComplex.cyclesMap s₀ 0),
      ← HomologicalComplex.homologyπ_naturality]
    have h4 := congrArg ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P).hom ≫ ·) hu
    simp only [isoH, Iso.trans_hom, asIso_hom, Category.assoc, Category.comp_id] at h4 ⊢
    rw [Category.id_comp]
    exact h4
  have hgf : g₀ ≫ f₀ = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    have hzero : IsZero ((S₀Y⟦(i : ℤ)⟧).X 0) := by
      change IsZero (S₀Y.X (0 + (i : ℤ)))
      rw [zero_add]
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Y (i : ℤ) (by omega)
    exact hzero.eq_of_tgt _ _
  have hmap : φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W) = 0 := by
    have hinv : DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.s = 𝟙 _ := by
      rw [← hs₀, ← Functor.map_comp, ← Functor.map_comp, hgs]
      simp
    have h_eq : φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W) =
        DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.f := by
      calc φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W)
          = 𝟙 _ ≫ φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W) :=
            (Category.id_comp _).symm
        _ = (DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.s) ≫
              φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W) := by
            erw [hinv]; rfl
        _ = DerivedCategory.Qh.map (q.map g₀) ≫
              (DerivedCategory.Qh.map φ.s ≫
                φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W)) :=
            Category.assoc _ _ _
        _ = DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.f := by
            rw [MorphismProperty.RightFraction.map_s_comp_map]
    rw [h_eq]
    have h_comp : DerivedCategory.Qh.map (q.map g₀) ≫ DerivedCategory.Qh.map φ.f ≫
        DerivedCategory.Qh.map ((q.commShiftIso (i : ℤ)).inv.app S₀Y) = 0 := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← hf₀, ← Functor.map_comp,
        hgf, Functor.map_zero, Functor.map_zero]
    haveI : IsIso (DerivedCategory.Qh.map ((q.commShiftIso (i : ℤ)).inv.app S₀Y)) := inferInstance
    rw [← cancel_mono (DerivedCategory.Qh.map ((q.commShiftIso (i : ℤ)).inv.app S₀Y)),
      Category.assoc, h_comp, zero_comp]
  have h0 : e.hom ≫ e_iso_tgt.hom = 0 := by
    rw [hφ, hmap]
  rw [← cancel_mono e_iso_tgt.hom, h0, zero_comp]

lemma projective_of_hasProjectiveDimensionLT_one (X : C) [HasProjectiveDimensionLT X 1] :
    Projective X := by
  letI := HasDerivedCategory.standard C
  letI := HasExt.standard C
  refine ⟨fun {E Y} f e he => ?_⟩
  let S : ShortComplex C := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel e)) inferInstance he
  have h_ext0 : (Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 :=
    Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 (le_refl 1)
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ f) (zero_add 1) h_ext0
  let u₀ : (DerivedCategory.singleFunctor C 0).obj X ⟶ (DerivedCategory.singleFunctor C 0).obj E :=
    (ShiftedHom.homEquiv (↑(0 : ℕ) : ℤ) (by simp)).symm x₂.hom
  have hcomp : u₀ ≫ (DerivedCategory.singleFunctor C 0).map e =
      (DerivedCategory.singleFunctor C 0).map f := by
    apply (ShiftedHom.homEquiv (↑(0 : ℕ) : ℤ) (by simp)).injective
    change ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) (u₀ ≫ (DerivedCategory.singleFunctor C 0).map e) =
      ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) ((DerivedCategory.singleFunctor C 0).map f)
    calc ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) (u₀ ≫ (DerivedCategory.singleFunctor C 0).map e)
        = u₀ ≫ ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) ((DerivedCategory.singleFunctor C 0).map e) := by
          simp [ShiftedHom.mk₀, Category.assoc]
      _ = (ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) u₀).comp
            (ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) ((DerivedCategory.singleFunctor C 0).map e))
            (by simp) :=
          (ShiftedHom.mk₀_comp (↑(0 : ℕ) : ℤ) (by simp) u₀ _).symm
      _ = x₂.hom.comp (Ext.mk₀ e).hom (by simp) := by
          rw [show ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) u₀ = x₂.hom from
            (ShiftedHom.homEquiv (↑(0 : ℕ) : ℤ) (by simp)).apply_symm_apply x₂.hom, Ext.mk₀_hom]
      _ = (Ext.mk₀ f).hom := by
          rw [← Ext.comp_hom, hx₂]
      _ = ShiftedHom.mk₀ (↑(0 : ℕ) : ℤ) (by simp) ((DerivedCategory.singleFunctor C 0).map f) :=
          Ext.mk₀_hom f
  let H0 := DerivedCategory.homologyFunctor C 0
  let eH : DerivedCategory.singleFunctor C 0 ⋙ H0 ≅ 𝟭 C :=
    isoWhiskerRight
      ((SingleFunctors.evaluation _ _ 0).mapIso (DerivedCategory.singleFunctorsPostcompQIso C)) H0 ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (CochainComplex.singleFunctor C 0)
      (DerivedCategory.homologyFunctorFactors C 0) ≪≫
    HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℤ) 0
  let g : X ⟶ E := eH.inv.app X ≫ H0.map u₀ ≫ eH.hom.app E
  refine ⟨g, ?_⟩
  dsimp only [g]
  rw [Category.assoc, Category.assoc]
  have hnat_e : H0.map ((DerivedCategory.singleFunctor C 0).map e) ≫ eH.hom.app Y =
      eH.hom.app E ≫ e := eH.hom.naturality e
  have hnat_f : H0.map ((DerivedCategory.singleFunctor C 0).map f) ≫ eH.hom.app Y =
      eH.hom.app X ≫ f := eH.hom.naturality f
  calc eH.inv.app X ≫ H0.map u₀ ≫ eH.hom.app E ≫ e
      = eH.inv.app X ≫ H0.map u₀ ≫
          H0.map ((DerivedCategory.singleFunctor C 0).map e) ≫ eH.hom.app Y := by
        rw [← hnat_e]
    _ = eH.inv.app X ≫ H0.map ((DerivedCategory.singleFunctor C 0).map f) ≫ eH.hom.app Y := by
        rw [← Category.assoc (H0.map u₀), ← Functor.map_comp, hcomp]
    _ = eH.inv.app X ≫ eH.hom.app X ≫ f := by
        rw [hnat_f]
    _ = f := by rw [← Category.assoc, eH.inv_hom_id_app, Category.id_comp]

end Block1

section Block2

def linearMapExtendQuot {R A B : Type} [CommRing R] (J : Ideal R)
    [AddCommGroup A] [Module R A] [Module (R ⧸ J) A] [IsScalarTower R (R ⧸ J) A]
    [AddCommGroup B] [Module R B] [Module (R ⧸ J) B] [IsScalarTower R (R ⧸ J) B]
    (f : A →ₗ[R] B) : A →ₗ[R ⧸ J] B where
  toFun := f
  map_add' := f.map_add
  map_smul' rbar a := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
    change f (algebraMap R (R ⧸ J) r • a) = algebraMap R (R ⧸ J) r • f a
    rw [algebraMap_smul, algebraMap_smul, map_smul]

inductive HasFinFreeRes (R : Type) [CommRing R] :
    ∀ (M : Type) [AddCommGroup M] [Module R M], ℕ → ℤ → Prop
  | base (M : Type) [AddCommGroup M] [Module R M] (m : ℕ)
      (e : M ≃ₗ[R] (Fin m → R)) : HasFinFreeRes R M 0 (m : ℤ)
  | step (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) (chi : ℤ) (m : ℕ)
      (f : (Fin m → R) →ₗ[R] M) (hf : Function.Surjective f)
      (hk : HasFinFreeRes R (LinearMap.ker f) n chi) :
      HasFinFreeRes R M (n + 1) ((m : ℤ) - chi)

inductive HasMinFreeRes (R : Type) [CommRing R] [IsLocalRing R] :
    ∀ (M : Type) [AddCommGroup M] [Module R M], ℕ → Prop
  | base (M : Type) [AddCommGroup M] [Module R M] (m : ℕ)
      (e : M ≃ₗ[R] (Fin m → R)) : HasMinFreeRes R M 0
  | step (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) (m : ℕ)
      (f : (Fin m → R) →ₗ[R] M) (hf : Function.Surjective f)
      (hmin : LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin m → R)))
      (hk : HasMinFreeRes R (LinearMap.ker f) n) :
      HasMinFreeRes R M (n + 1)

lemma hasFinFreeRes_of_equiv {R M M' : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) (e : M' ≃ₗ[R] M) :
    HasFinFreeRes R M' n chi := by
  cases h with
  | base _ m e0 => exact HasFinFreeRes.base M' m (e.trans e0)
  | step _ n chi' m f hf hk =>
    let f' : (Fin m → R) →ₗ[R] M' := e.symm.toLinearMap.comp f
    have hf' : Function.Surjective f' := e.symm.surjective.comp hf
    have hker : LinearMap.ker f' = LinearMap.ker f := by
      ext x; simp [f', LinearMap.mem_ker]
    have ek : LinearMap.ker f' ≃ₗ[R] LinearMap.ker f := LinearEquiv.ofEq _ _ hker
    exact HasFinFreeRes.step M' n chi' m f' hf' (hasFinFreeRes_of_equiv hk ek)

lemma hasFinFreeRes_of_hasMinFreeRes {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (h : HasMinFreeRes R M n) :
    ∃ chi, HasFinFreeRes R M n chi := by
  induction h with
  | base M m e => exact ⟨m, HasFinFreeRes.base M m e⟩
  | step M n m f hf _ _ ih =>
    obtain ⟨chi, hchi⟩ := ih
    exact ⟨(m : ℤ) - chi, HasFinFreeRes.step M n chi m f hf hchi⟩

lemma exists_minimal_surjection (R M : Type) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (m : ℕ) (f : (Fin m → R) →ₗ[R] M), Function.Surjective f ∧
      LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin m → R)) := by
  let k := IsLocalRing.ResidueField R
  let N : Submodule R M := IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)
  let Q := M ⧸ N
  have htors : Module.IsTorsionBySet R Q (IsLocalRing.maximalIdeal R) := by
    intro q r
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    change Submodule.Quotient.mk (r.1 • x) = (0 : Q)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul r.2 Submodule.mem_top
  letI : Module k Q := htors.module
  haveI : IsScalarTower R k Q := htors.isScalarTower
  haveI : Module.Finite k Q := Module.Finite.of_restrictScalars_finite R k Q
  let b := Module.finBasis k Q
  let m := Module.finrank k Q
  have hlift : ∀ i : Fin m, ∃ v : M, N.mkQ v = b i :=
    fun i => Submodule.mkQ_surjective N (b i)
  choose v hv using hlift
  let f : (Fin m → R) →ₗ[R] M := (Pi.basisFun R (Fin m)).constr R v
  have hf_apply : ∀ c : Fin m → R, f c = ∑ i, c i • v i := by
    intro c
    simp [f, Pi.basisFun_equivFun, Finsupp.linearCombination_apply]
  have hf_surj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
    intro x _
    have hcoeff : ∀ i : Fin m, ∃ r : R, IsLocalRing.residue R r = b.repr (N.mkQ x) i :=
      fun i => Ideal.Quotient.mk_surjective _
    choose c hc using hcoeff
    have hdiff : x - f c ∈ N := by
      rw [← Submodule.ker_mkQ N, LinearMap.mem_ker, map_sub, hf_apply, map_sum, sub_eq_zero]
      rw [← b.sum_repr (N.mkQ x)]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hv i, ← hc i]
      exact (algebraMap_smul k (c i) (b i)).symm
    have hsum : x = f c + (x - f c) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self f c) hdiff
  have hker : LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin m → R)) := by
    intro c hc
    rw [LinearMap.mem_ker, hf_apply] at hc
    have h0 : ∑ i : Fin m, IsLocalRing.residue R (c i) • b i = 0 := by
      have := congrArg N.mkQ hc
      rw [map_zero, map_sum] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hv i]
      exact algebraMap_smul k (c i) (b i)
    have hci : ∀ i : Fin m, c i ∈ IsLocalRing.maximalIdeal R := by
      intro i
      have hli := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun j => IsLocalRing.residue R (c j)) h0 i
      exact Ideal.Quotient.eq_zero_iff_mem.mp hli
    have hceq : c = ∑ i : Fin m, c i • (Pi.single i (1 : R) : Fin m → R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hceq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (hci i) Submodule.mem_top
  exact ⟨m, f, hf_surj, hker⟩

lemma free_of_projective_local (R M : Type) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ m : ℕ, Nonempty (M ≃ₗ[R] (Fin m → R)) := by
  obtain ⟨m, f, hf_surj, hker⟩ := exists_minimal_surjection R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf_surj
  let p : (Fin m → R) →ₗ[R] (Fin m → R) := LinearMap.id - s.comp f
  have hrange : LinearMap.range p = LinearMap.ker f := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, p, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_sub, show f (s (f y)) = f y from LinearMap.congr_fun hs (f y), sub_self]
    · intro hx
      exact ⟨x, by rw [hx, map_zero, sub_zero]⟩
  have hfg : (LinearMap.ker f).FG := by
    rw [← hrange, ← Submodule.map_top]
    exact Module.Finite.fg_top.map p
  have hle : LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • LinearMap.ker f := by
    have hmap : (LinearMap.ker f).map p = LinearMap.ker f := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simp [p, hy]
      · intro hx
        exact ⟨x, hx, by simp [p, hx]⟩
    calc LinearMap.ker f = (LinearMap.ker f).map p := hmap.symm
      _ ≤ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin m → R))).map p :=
        Submodule.map_mono hker
      _ = IsLocalRing.maximalIdeal R • ((⊤ : Submodule R (Fin m → R)).map p) :=
        Submodule.map_smul'' _ _ _
      _ = IsLocalRing.maximalIdeal R • LinearMap.ker f := by
        rw [Submodule.map_top, hrange]
  have hbot : LinearMap.ker f = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg hle
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  exact ⟨m, ⟨(LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hbot, hf_surj⟩).symm⟩⟩

lemma shortExact_ker_surj {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hf : Function.Surjective f) :
    (ShortComplex.moduleCatMk (LinearMap.ker f).subtype f
      (by ext ⟨_, hx⟩; exact hx)).ShortExact := by
  let S := ShortComplex.moduleCatMk (LinearMap.ker f).subtype f (by ext ⟨_, hx⟩; exact hx)
  have hex : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    ext
    simp [S]
  haveI : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr Subtype.val_injective
  haveI : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr hf
  exact ShortComplex.ShortExact.mk' hex inferInstance inferInstance

lemma hasMinFreeRes_of_hasProjectiveDimensionLE (R : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) n → HasMinFreeRes R M n
  | 0, M, _, _, _, hpd => by
    haveI : HasProjectiveDimensionLT (ModuleCat.of R M) 1 := hpd
    haveI : Projective (ModuleCat.of R M) := projective_of_hasProjectiveDimensionLT_one _
    haveI : Module.Projective R M := IsProjective.iff_projective.mpr inferInstance
    obtain ⟨m, ⟨e⟩⟩ := free_of_projective_local R M
    exact HasMinFreeRes.base M m e
  | n + 1, M, _, _, _, hpd => by
    obtain ⟨m, f, hf, hker⟩ := exists_minimal_surjection R M
    have hS := shortExact_ker_surj f hf
    haveI : Projective (ModuleCat.of R (Fin m → R)) :=
      ModuleCat.projective_of_free (Pi.basisFun R (Fin m))
    have hF : HasProjectiveDimensionLT (ModuleCat.of R (Fin m → R)) (n + 1) := by
      haveI := hasProjectiveDimensionLT_one_of_projective (ModuleCat.of R (Fin m → R))
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
    have hKpd : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker f)) n :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) hF hpd
    haveI : Module.Finite R (LinearMap.ker f) := inferInstance
    exact HasMinFreeRes.step M n m f hf hker
      (hasMinFreeRes_of_hasProjectiveDimensionLE R n (LinearMap.ker f) hKpd)

lemma hasProjectiveDimensionLE_of_hasFinFreeRes {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) :
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  induction h with
  | base M m e =>
    haveI : Projective (ModuleCat.of R M) :=
      ModuleCat.projective_of_free ((Pi.basisFun R (Fin m)).map e.symm)
    exact hasProjectiveDimensionLT_one_of_projective (ModuleCat.of R M)
  | step M n chi m f hf _ ih =>
    have hS := shortExact_ker_surj f hf
    haveI : Projective (ModuleCat.of R (Fin m → R)) :=
      ModuleCat.projective_of_free (Pi.basisFun R (Fin m))
    have hF : HasProjectiveDimensionLT (ModuleCat.of R (Fin m → R)) (n + 2) := by
      haveI := hasProjectiveDimensionLT_one_of_projective (ModuleCat.of R (Fin m → R))
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 2) (by omega)
    exact hS.hasProjectiveDimensionLT_X₃ (n + 1) ih hF

lemma module_finite_of_hasFinFreeRes {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) :
    Module.Finite R M := by
  cases h with
  | base _ m e => exact Module.Finite.equiv e.symm
  | step _ _ _ m f hf _ => exact Module.Finite.of_surjective f hf

end Block2

section Block3

lemma depth_zero_free {S M : Type} [CommRing S] [IsLocalRing S]
    [AddCommGroup M] [Module S M]
    (hdepth : ∃ a : S, a ≠ 0 ∧ ∀ x ∈ IsLocalRing.maximalIdeal S, x * a = 0)
    {n : ℕ} (h : HasMinFreeRes S M n) :
    ∃ r : ℕ, Nonempty (M ≃ₗ[S] (Fin r → S)) := by
  obtain ⟨a, ha0, hax⟩ := hdepth
  induction h with
  | base M m e => exact ⟨m, ⟨e⟩⟩
  | step M n m f hf hmin _ ih =>
    obtain ⟨r, ⟨ek⟩⟩ := ih
    have hr0 : r = 0 := by
      by_contra hr
      have hpos : 0 < r := Nat.pos_of_ne_zero hr
      let idx : Fin r := ⟨0, hpos⟩
      let v : LinearMap.ker f := ek.symm (Pi.single idx (1 : S))
      have hav : a • v.1 = 0 := by
        have hvmem : v.1 ∈ IsLocalRing.maximalIdeal S • (⊤ : Submodule S (Fin m → S)) := hmin v.2
        refine Submodule.smul_induction_on hvmem ?_ ?_
        · intro x hx w _
          rw [smul_smul, mul_comm, hax x hx, zero_smul]
        · intro w₁ w₂ h₁ h₂
          rw [smul_add, h₁, h₂, add_zero]
      have hav' : a • v = 0 := Subtype.ext hav
      have h1 : ek (a • v) = 0 := by rw [hav', map_zero]
      rw [map_smul, LinearEquiv.apply_symm_apply] at h1
      have h2 := congrFun h1 idx
      simp [idx] at h2
      exact ha0 h2
    subst hr0
    have hbot : LinearMap.ker f = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hsub : Subsingleton (LinearMap.ker f) := ek.toEquiv.subsingleton
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0)
    exact ⟨m, ⟨(LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hbot, hf⟩).symm⟩⟩

def prodLinearEquiv {S A B C D : Type} [CommRing S]
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    [AddCommGroup C] [Module S C] [AddCommGroup D] [Module S D]
    (e₁ : A ≃ₗ[S] C) (e₂ : B ≃ₗ[S] D) : (A × B) ≃ₗ[S] (C × D) :=
  LinearEquiv.ofLinear (LinearMap.prodMap e₁.toLinearMap e₂.toLinearMap)
    (LinearMap.prodMap e₁.symm.toLinearMap e₂.symm.toLinearMap)
    (by apply LinearMap.ext; rintro ⟨c, d⟩; simp)
    (by apply LinearMap.ext; rintro ⟨a, b⟩; simp)

lemma euler_unique {S M : Type} [CommRing S] [IsLocalRing S]
    [AddCommGroup M] [Module S M] {n : ℕ} {chi : ℤ}
    (h : HasFinFreeRes S M n chi) :
    ∀ r : ℕ, Nonempty (M ≃ₗ[S] (Fin r → S)) → chi = (r : ℤ) := by
  induction h with
  | base M m e =>
    intro r ⟨er⟩
    have hfr := LinearEquiv.finrank_eq (e.symm.trans er)
    rw [Module.finrank_fin_fun S, Module.finrank_fin_fun S] at hfr
    exact_mod_cast hfr
  | step M n chi m f hf _ ih =>
    intro r ⟨er⟩
    haveI : Module.Free S M := Module.Free.of_equiv er.symm
    haveI : Module.Projective S M := inferInstance
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hfs : ∀ z, f (s z) = z := fun z => LinearMap.congr_fun hs z
    let splitEquiv : (Fin m → S) ≃ₗ[S] LinearMap.ker f × M :=
      LinearEquiv.ofLinear
        { toFun := fun x => (⟨x - s (f x), by
            rw [LinearMap.mem_ker, map_sub, hfs (f x), sub_self]⟩, f x)
          map_add' := fun x y => by ext <;> simp [sub_add_sub_comm]
          map_smul' := fun c x => by ext <;> simp [smul_sub] }
        { toFun := fun p => p.1.1 + s p.2
          map_add' := fun p q => by simp; abel
          map_smul' := fun c p => by simp }
        (by
          apply LinearMap.ext
          rintro ⟨⟨x, hx⟩, y⟩
          apply Prod.ext
          · apply Subtype.ext
            simp [LinearMap.mem_ker.mp hx, hfs y]
          · simp [LinearMap.mem_ker.mp hx, hfs y])
        (by
          apply LinearMap.ext
          intro x
          simp)
    haveI : Module.Finite S (LinearMap.ker f) :=
      Module.Finite.of_surjective ((LinearMap.fst S (LinearMap.ker f) M).comp splitEquiv.toLinearMap)
        (Prod.fst_surjective.comp splitEquiv.surjective)
    haveI : Module.Projective S (LinearMap.ker f) := by
      haveI : Module.Projective S (LinearMap.ker f × M) :=
        Module.Projective.of_equiv splitEquiv
      exact Module.Projective.of_split (LinearMap.inl S (LinearMap.ker f) M)
        (LinearMap.fst S (LinearMap.ker f) M) (by ext; rfl)
    obtain ⟨k, ⟨ek⟩⟩ := free_of_projective_local S (LinearMap.ker f)
    have hchi : chi = (k : ℤ) := ih k ⟨ek⟩
    let eProd : (Fin m → S) ≃ₗ[S] (Fin k → S) × (Fin r → S) :=
      splitEquiv.trans (prodLinearEquiv ek er)
    have hfr := LinearEquiv.finrank_eq eProd
    rw [Module.finrank_fin_fun S, Module.finrank_prod,
      Module.finrank_fin_fun S, Module.finrank_fin_fun S] at hfr
    omega

end Block3

section Block4

lemma hasFinFreeRes_localize {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (S : Submonoid R)
    {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) :
    HasFinFreeRes (Localization S) (LocalizedModule S M) n chi := by
  induction h with
  | base M m e =>
    let b : Basis (Fin m) R M := (Pi.basisFun R (Fin m)).map e.symm
    let bS : Basis (Fin m) (Localization S) (LocalizedModule S M) :=
      b.ofIsLocalizedModule (Localization S) S (LocalizedModule.mkLinearMap S M)
    exact HasFinFreeRes.base _ m bS.equivFun
  | step M n chi m f hf _ ih =>
    let bF : Basis (Fin m) (Localization S) (LocalizedModule S (Fin m → R)) :=
      (Pi.basisFun R (Fin m)).ofIsLocalizedModule (Localization S) S
        (LocalizedModule.mkLinearMap S (Fin m → R))
    let eF : LocalizedModule S (Fin m → R) ≃ₗ[Localization S] (Fin m → Localization S) :=
      bF.equivFun
    let fS : LocalizedModule S (Fin m → R) →ₗ[Localization S] LocalizedModule S M :=
      LocalizedModule.map S f
    let g : (Fin m → Localization S) →ₗ[Localization S] LocalizedModule S M :=
      fS.comp eF.symm.toLinearMap
    have hg : Function.Surjective g := (LocalizedModule.map_surjective S f hf).comp eF.symm.surjective
    let ιS : LocalizedModule S (LinearMap.ker f) →ₗ[Localization S] LocalizedModule S (Fin m → R) :=
      LocalizedModule.map S (LinearMap.ker f).subtype
    have hιS_inj : Function.Injective ιS :=
      LocalizedModule.map_injective S (LinearMap.ker f).subtype Subtype.val_injective
    have hex_orig : Function.Exact (LinearMap.ker f).subtype f := by
      intro x
      simp [LinearMap.mem_ker]
    have hex_loc : Function.Exact ιS fS :=
      LocalizedModule.map_exact S (LinearMap.ker f).subtype f hex_orig
    have hrange_eq : LinearMap.range (eF.toLinearMap.comp ιS) = LinearMap.ker g := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, g,
        LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨z, rfl⟩
        rw [LinearEquiv.symm_apply_apply]
        exact (hex_loc (ιS z)).mpr ⟨z, rfl⟩
      · intro hy
        obtain ⟨z, hz⟩ := (hex_loc (eF.symm y)).mp hy
        exact ⟨z, by rw [hz, LinearEquiv.apply_symm_apply]⟩
    let φ : LocalizedModule S (LinearMap.ker f) →ₗ[Localization S] LinearMap.ker g :=
      (eF.toLinearMap.comp ιS).codRestrict (LinearMap.ker g) (fun z => by
        rw [← hrange_eq]; exact LinearMap.mem_range_self _ z)
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro z₁ z₂ h12
        exact hιS_inj (eF.injective (congrArg Subtype.val h12))
      · rintro ⟨y, hy⟩
        rw [← hrange_eq] at hy
        obtain ⟨z, hz⟩ := hy
        exact ⟨z, Subtype.ext hz⟩
    let ek : LinearMap.ker g ≃ₗ[Localization S] LocalizedModule S (LinearMap.ker f) :=
      (LinearEquiv.ofBijective φ hφ_bij).symm
    exact HasFinFreeRes.step _ n chi m g hg (hasFinFreeRes_of_equiv ih ek)

end Block4

section Block5

lemma associatedPrimes_shortExact {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (N : Submodule R M) :
    associatedPrimes R M ⊆ associatedPrimes R N ∪ associatedPrimes R (M ⧸ N) := by
  intro q hq
  rcases hq with ⟨hq_prime, x, hxq⟩
  by_cases h : ∃ r : R, r • x ≠ 0 ∧ r • x ∈ N
  · left
    obtain ⟨r, hr0, hrN⟩ := h
    refine ⟨hq_prime, ⟨r • x, hrN⟩, ?_⟩
    ext s
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, SetLike.mk_smul_mk,
      Submodule.mk_eq_zero]
    rw [smul_smul]
    have hsx : (s * r) • x = 0 ↔ s * r ∈ q := by
      rw [hxq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    have hrq : r ∉ q := by
      intro hr
      rw [hxq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr
      exact hr0 hr
    rw [hsx, hq_prime.mul_mem_iff_mem_or_mem]
    exact ⟨fun hs => Or.inl hs, fun hsr => hsr.resolve_right hrq⟩
  · right
    push_neg at h
    refine ⟨hq_prime, N.mkQ x, ?_⟩
    ext s
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Submodule.mkQ_apply,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hs
      have hs0 : s • x = 0 := by
        rw [hxq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hs
        exact hs
      rw [hs0]; exact N.zero_mem
    · intro hsN
      have hs0 : s • x = 0 := by
        by_contra hne
        exact absurd hsN (h s hne)
      rw [hxq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hs0

lemma associatedPrimes_quot_prime_subset {R : Type} [CommRing R]
    (p : Ideal R) (hp : p.IsPrime) :
    associatedPrimes R (R ⧸ p) ⊆ {p} := by
  rintro q ⟨hq_prime, y, hqy⟩
  rw [Set.mem_singleton_iff]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have ha : a ∉ p := by
    intro hap
    have hy0 : Ideal.Quotient.mk p a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hap
    apply hq_prime.ne_top
    rw [hqy, hy0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
  ext s
  rw [hqy, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  change Ideal.Quotient.mk p (s * a) = 0 ↔ s ∈ p
  rw [Ideal.Quotient.eq_zero_iff_mem, hp.mul_mem_iff_mem_or_mem]
  exact ⟨fun h => h.resolve_right ha, fun h => Or.inl h⟩

lemma associatedPrimes_finite (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (associatedPrimes R M).Finite := by
  haveI : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
  let S : Set (Submodule R M) := { N | (associatedPrimes R N).Finite }
  have hbot : (⊥ : Submodule R M) ∈ S := by
    change (associatedPrimes R (⊥ : Submodule R M)).Finite
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.finite_empty
  obtain ⟨N₀, hN₀, hmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S ⟨⊥, hbot⟩
  by_cases htop : N₀ = ⊤
  · subst htop
    have heq := LinearEquiv.AssociatedPrimes.eq (Submodule.topEquiv (R := R) (M := M))
    rw [← heq]
    exact hN₀
  · exfalso
    haveI : Nontrivial (M ⧸ N₀) :=
      Submodule.Quotient.nontrivial_of_lt_top N₀ (lt_top_iff_ne_top.mpr htop)
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R (M ⧸ N₀)
    rcases hp with ⟨hp_prime, y, hpy⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N₀ y
    have hxN₀ : x ∉ N₀ := by
      intro hx
      have hy0 : N₀.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N₀).mpr hx
      apply hp_prime.ne_top
      rw [hpy, hy0, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
    let N₁ : Submodule R M := N₀ ⊔ Submodule.span R {x}
    have hlt : N₀ < N₁ := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have : x ∈ N₁ := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
      rw [← heq] at this
      exact hxN₀ this
    let K : Submodule R N₁ := N₀.comap N₁.subtype
    let eK : K ≃ₗ[R] N₀ :=
      LinearEquiv.ofLinear
        { toFun := fun z => ⟨z.1.1, z.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        { toFun := fun z => ⟨⟨z.1, Submodule.mem_sup_left z.2⟩, z.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (by ext; rfl) (by ext; rfl)
    let φ : R →ₗ[R] N₁ ⧸ K :=
      { toFun := fun r =>
          K.mkQ ⟨r • x, Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)⟩
        map_add' := fun r₁ r₂ => by
          rw [← map_add]; exact congrArg K.mkQ (Subtype.ext (add_smul r₁ r₂ x))
        map_smul' := fun r₁ r₂ => by
          simp only [RingHom.id_apply, smul_eq_mul, ← map_smul]
          exact congrArg K.mkQ (Subtype.ext (mul_smul r₁ r₂ x)) }
    have hφ_surj : Function.Surjective φ := by
      intro z
      obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective K z
      rw [Submodule.mem_sup] at hw
      obtain ⟨n₀, hn₀, v, hv, rfl⟩ := hw
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨r, rfl⟩ := hv
      refine ⟨r, ?_⟩
      change K.mkQ ⟨r • x, _⟩ = K.mkQ ⟨n₀ + r • x, _⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change (r • x - (n₀ + r • x)) ∈ N₀
      have : r • x - (n₀ + r • x) = -n₀ := by abel
      rw [this]
      exact N₀.neg_mem hn₀
    have hφ_ker : LinearMap.ker φ = p := by
      ext r
      rw [LinearMap.mem_ker, hpy, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      change K.mkQ ⟨r • x, _⟩ = 0 ↔ r • N₀.mkQ x = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← map_smul,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    let eQ : (R ⧸ p) ≃ₗ[R] (N₁ ⧸ K) :=
      (Submodule.quotEquivOfEq p (LinearMap.ker φ) hφ_ker.symm).trans
        (φ.quotKerEquivOfSurjective hφ_surj)
    have hN₁_fin : N₁ ∈ S := by
      change (associatedPrimes R N₁).Finite
      refine Set.Finite.subset ?_ (associatedPrimes_shortExact K)
      rw [LinearEquiv.AssociatedPrimes.eq eK, ← LinearEquiv.AssociatedPrimes.eq eQ]
      exact Set.Finite.union hN₀ (Set.Finite.subset (Set.finite_singleton p)
        (associatedPrimes_quot_prime_subset p hp_prime))
    exact hmax N₁ hN₁_fin hlt

lemma depth_zero_at_associatedPrime {R : Type} [CommRing R]
    {p : Ideal R} (hp : p ∈ associatedPrimes R R) :
    haveI : p.IsPrime := hp.1
    ∃ a : Localization.AtPrime p, a ≠ 0 ∧
      ∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p), x * a = 0 := by
  haveI : p.IsPrime := hp.1
  obtain ⟨_, c, hcp⟩ := hp
  let Rp := Localization.AtPrime p
  refine ⟨algebraMap R Rp c, ?_, ?_⟩
  · intro h0
    rw [IsLocalization.map_eq_zero_iff p.primeCompl] at h0
    obtain ⟨s, hs⟩ := h0
    have hsp : s.1 ∈ p := by
      rw [SetLike.ext_iff.mp hcp s.1, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      exact hs
    exact s.2 hsp
  · intro x hx
    obtain ⟨r, s, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    have hrp : r ∈ p := (IsLocalization.AtPrime.mk'_mem_maximal_iff Rp p r s).mp hx
    have hrc : r * c = 0 := by
      rw [SetLike.ext_iff.mp hcp r, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        smul_eq_mul] at hrp
      exact hrp
    rw [← IsLocalization.mk'_one (M := p.primeCompl) Rp c,
      ← IsLocalization.mk'_mul, hrc, IsLocalization.mk'_zero]

noncomputable def localizedIdealToRing {R : Type} [CommRing R]
    (I : Ideal R) (p : Ideal R) [p.IsPrime] :
    LocalizedModule p.primeCompl I →ₗ[Localization.AtPrime p] Localization.AtPrime p :=
  let Rp := Localization.AtPrime p
  { toFun := fun x => LocalizedModule.liftOn x
      (fun q : I × p.primeCompl => IsLocalization.mk' Rp q.1.1 q.2) (by
        rintro ⟨⟨y₁, hy₁⟩, s₁⟩ ⟨⟨y₂, hy₂⟩, s₂⟩ ⟨u, hu⟩
        rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists p.primeCompl Rp]
        have h1 : u.1 * (s₂.1 * y₁) = u.1 * (s₁.1 * y₂) := congrArg Subtype.val hu
        refine ⟨u, ?_⟩
        change u.1 * (s₂.1 * y₁) = u.1 * (s₁.1 * y₂)
        exact h1)
    map_add' := fun a b => by
      refine LocalizedModule.induction_on₂ (fun y₁ y₂ s₁ s₂ => ?_) a b
      dsimp only
      rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
        LocalizedModule.liftOn_mk]
      change IsLocalization.mk' Rp (s₂.1 * y₁.1 + s₁.1 * y₂.1) (s₁ * s₂) =
        IsLocalization.mk' Rp y₁.1 s₁ + IsLocalization.mk' Rp y₂.1 s₂
      rw [show (s₂.1 * y₁.1 + s₁.1 * y₂.1 : R) = y₁.1 * s₂.1 + y₂.1 * s₁.1 by ring,
        IsLocalization.mk'_add]
    map_smul' := fun r a => by
      refine Localization.induction_on r (fun q => ?_)
      rcases q with ⟨t, s₁⟩
      refine LocalizedModule.induction_on (fun y s₂ => ?_) a
      dsimp only [RingHom.id_apply, smul_eq_mul]
      rw [LocalizedModule.mk_smul_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]
      change IsLocalization.mk' Rp (t * y.1) (s₁ * s₂) =
        Localization.mk t s₁ * IsLocalization.mk' Rp y.1 s₂
      rw [← Localization.mk_eq_mk'_apply, ← Localization.mk_eq_mk'_apply, Localization.mk_mul] }

lemma localizedIdealToRing_mk {R : Type} [CommRing R]
    (I : Ideal R) (p : Ideal R) [p.IsPrime] (y : I) (s : p.primeCompl) :
    localizedIdealToRing I p (LocalizedModule.mk y s) =
      IsLocalization.mk' (Localization.AtPrime p) y.1 s := by
  dsimp only [localizedIdealToRing, LinearMap.coe_mk, AddHom.coe_mk]
  exact LocalizedModule.liftOn_mk _ y s

lemma localizedIdealToRing_injective {R : Type} [CommRing R]
    (I : Ideal R) (p : Ideal R) [p.IsPrime] :
    Function.Injective (localizedIdealToRing I p) := by
  intro a b hab
  refine LocalizedModule.induction_on₂ (fun y₁ y₂ s₁ s₂ h => ?_) a b hab
  rw [localizedIdealToRing_mk, localizedIdealToRing_mk, IsLocalization.mk'_eq_iff_eq,
    IsLocalization.eq_iff_exists p.primeCompl (Localization.AtPrime p)] at h
  obtain ⟨u, hu⟩ := h
  rw [LocalizedModule.mk_eq]
  refine ⟨u, Subtype.ext ?_⟩
  change u.1 * (s₂.1 * y₁.1) = u.1 * (s₁.1 * y₂.1)
  have hu' : u.1 * (s₂.1 * y₁.1) = u.1 * (s₁.1 * y₂.1) := by linear_combination hu
  exact hu'

lemma localized_ideal_free_rank_le_one {R : Type} [CommRing R]
    (I : Ideal R) (p : Ideal R) [p.IsPrime] {r : ℕ}
    (e : LocalizedModule p.primeCompl I ≃ₗ[Localization.AtPrime p] (Fin r → Localization.AtPrime p)) :
    r ≤ 1 := by
  by_contra hr
  push_neg at hr
  let Rp := Localization.AtPrime p
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let u := e.symm (Pi.single i₀ (1 : Rp))
  let v := e.symm (Pi.single i₁ (1 : Rp))
  let j := localizedIdealToRing I p
  have hrel : j v • u - j u • v = 0 := by
    apply localizedIdealToRing_injective I p
    rw [map_sub, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have h1 : e (j v • u - j u • v) = 0 := by rw [hrel, map_zero]
  rw [map_sub, map_smul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
  have h2 := congrFun h1 i₀
  simp [i₀, i₁] at h2
  have hv0 : v = 0 := localizedIdealToRing_injective I p (by rw [h2, map_zero])
  have h3 := congrFun (congrArg e hv0) i₁
  simp [v, i₁] at h3

lemma not_le_of_mem_associatedPrimes {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI0 : I ≠ ⊥) {n : ℕ} {chi : ℤ}
    (hres : HasFinFreeRes R I n chi) :
    ∀ p ∈ associatedPrimes R R, ¬ (I ≤ p) := by
  have hfree_at : ∀ (p : Ideal R) (hp : p ∈ associatedPrimes R R),
      haveI : p.IsPrime := hp.1
      ∃ r : ℕ, (chi = (r : ℤ)) ∧
        Nonempty (LocalizedModule p.primeCompl I ≃ₗ[Localization.AtPrime p]
          (Fin r → Localization.AtPrime p)) := by
    intro p hp
    haveI : p.IsPrime := hp.1
    let Rp := Localization.AtPrime p
    let Ip := LocalizedModule p.primeCompl I
    haveI : IsNoetherianRing Rp := IsLocalization.isNoetherianRing p.primeCompl Rp inferInstance
    have hloc : HasFinFreeRes Rp Ip n chi := hasFinFreeRes_localize p.primeCompl hres
    haveI : Module.Finite Rp Ip := module_finite_of_hasFinFreeRes hloc
    have hpd : HasProjectiveDimensionLE (ModuleCat.of Rp Ip) n :=
      hasProjectiveDimensionLE_of_hasFinFreeRes hloc
    have hmin : HasMinFreeRes Rp Ip n := hasMinFreeRes_of_hasProjectiveDimensionLE Rp n Ip hpd
    obtain ⟨r, ⟨er⟩⟩ := depth_zero_free (depth_zero_at_associatedPrime hp) hmin
    exact ⟨r, euler_unique hloc r ⟨er⟩, ⟨er⟩⟩
  have hchi1 : chi = 1 := by
    haveI : Nontrivial I := by
      have hne : ∃ x ∈ I, x ≠ (0 : R) := by
        by_contra h
        push_neg at h
        exact hI0 (eq_bot_iff.mpr h)
      obtain ⟨x, hxI, hx0⟩ := hne
      exact ⟨⟨x, hxI⟩, 0, fun heq => hx0 (congrArg Subtype.val heq)⟩
    obtain ⟨q, hqI⟩ := associatedPrimes.nonempty R I
    have hqR : q ∈ associatedPrimes R R :=
      associatedPrimes.subset_of_injective (f := I.subtype) Subtype.val_injective hqI
    haveI : q.IsPrime := hqR.1
    obtain ⟨r, hchir, ⟨er⟩⟩ := hfree_at q hqR
    have hrle : r ≤ 1 := localized_ideal_free_rank_le_one I q er
    have hrne0 : r ≠ 0 := by
      intro hr0
      subst hr0
      obtain ⟨_, b, hbq⟩ := hqI
      have hsub : Subsingleton (LocalizedModule q.primeCompl I) := er.toEquiv.subsingleton
      have hb0 : LocalizedModule.mk b (1 : q.primeCompl) = 0 := Subsingleton.elim _ _
      rw [← LocalizedModule.zero_mk (1 : q.primeCompl), LocalizedModule.mk_eq] at hb0
      obtain ⟨u, hu⟩ := hb0
      simp only [one_smul, smul_zero] at hu
      have huq : u.1 ∈ q := by
        rw [SetLike.ext_iff.mp hbq u.1, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact hu
      exact u.2 huq
    have hr1 : r = 1 := by omega
    rw [hchir, hr1]; rfl
  intro p hp hIp
  haveI : p.IsPrime := hp.1
  let Rp := Localization.AtPrime p
  obtain ⟨r, hchir, ⟨er⟩⟩ := hfree_at p hp
  have hr1 : r = 1 := by omega
  subst hr1
  obtain ⟨a, ha0, hax⟩ := depth_zero_at_associatedPrime hp
  let u := er.symm (fun _ => (1 : Rp))
  have hau : a • u ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg er h0) ⟨0, by omega⟩
    simp [u] at h1
    exact ha0 h1
  have hju : localizedIdealToRing I p u ∉ IsLocalRing.maximalIdeal Rp := by
    intro hmem
    apply hau
    apply localizedIdealToRing_injective I p
    rw [map_smul, map_zero, smul_eq_mul, mul_comm, hax _ hmem]
  refine LocalizedModule.induction_on (fun y s h => ?_) u hju
  rw [localizedIdealToRing_mk] at h
  exact h ((IsLocalization.AtPrime.mk'_mem_maximal_iff Rp p y.1 s).mpr (hIp y.2))

lemma exists_regular_not_mem_max_smul {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤)
    {n : ℕ} {chi : ℤ} (hres : HasFinFreeRes R I n chi) :
    ∃ x ∈ I, x ∉ IsLocalRing.maximalIdeal R • I ∧ IsSMulRegular R x := by
  classical
  have hnotle : ∀ p ∈ associatedPrimes R R, ¬ (I ≤ p) :=
    not_le_of_mem_associatedPrimes I hI0 hres
  let S : Finset (Ideal R) := (associatedPrimes_finite R R).toFinset
  have hS_mem : ∀ p, p ∈ S ↔ p ∈ associatedPrimes R R := by
    intro p; simp [S]
  let T : Finset (Ideal R) := S.filter (fun p => ∀ q ∈ S, p ≤ q → p = q)
  have hT_max : ∀ p ∈ S, ∃ q ∈ T, p ≤ q := by
    intro p hp
    let U : Finset (Ideal R) := S.filter (fun q => p ≤ q)
    have hUne : U.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, le_refl p⟩⟩
    obtain ⟨q, hqU, hqmax⟩ := Finset.exists_maximal U hUne
    refine ⟨q, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqU).1, fun r hr hqr => ?_⟩,
      (Finset.mem_filter.mp hqU).2⟩
    have hrU : r ∈ U := Finset.mem_filter.mpr ⟨hr, (Finset.mem_filter.mp hqU).2.trans hqr⟩
    by_contra hne
    exact hqmax r hrU (lt_of_le_of_ne hqr hne)
  have ha_ex : ∃ a ∈ I, a ∉ IsLocalRing.maximalIdeal R • I := by
    by_contra h
    push_neg at h
    have hle : I ≤ IsLocalRing.maximalIdeal R • I := h
    have hfg : I.FG := IsNoetherian.noetherian I
    exact hI0 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I hfg hle
      (IsLocalRing.maximalIdeal_le_jacobson ⊥))
  obtain ⟨a, haI, ha_not_mI⟩ := ha_ex
  let T₁ := T.filter (fun p => a ∈ p)
  let T₂ := T.filter (fun p => a ∉ p)
  let J : Ideal R := (IsLocalRing.maximalIdeal R * I) * ∏ q ∈ T₂, q
  have hJ_mI : J ≤ IsLocalRing.maximalIdeal R • I := by
    rw [smul_eq_mul]
    exact Ideal.mul_le_right
  have hJ_T₂ : ∀ q ∈ T₂, J ≤ q := by
    intro q hq
    refine le_trans Ideal.mul_le_left ?_
    exact le_trans Ideal.prod_le_inf (Finset.inf_le hq)
  have hJ_not_T₁ : ∀ p ∈ T₁, ¬ (J ≤ p) := by
    intro p hpT₁ hJp
    have hpT : p ∈ T := (Finset.mem_filter.mp hpT₁).1
    have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
    have hpAss : p ∈ associatedPrimes R R := (hS_mem p).mp hpS
    have hpPrime : p.IsPrime := hpAss.1
    rw [hpPrime.mul_le] at hJp
    rcases hJp with hmI | hprod
    · rw [hpPrime.mul_le] at hmI
      rcases hmI with hm | hI
      · exact hnotle p hpAss ((IsLocalRing.le_maximalIdeal hItop).trans hm)
      · exact hnotle p hpAss hI
    · have hex_prod : ∀ (s : Finset (Ideal R)), (∏ q ∈ s, q) ≤ p → ∃ q ∈ s, q ≤ p := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro h1
          simp only [Finset.prod_empty, Ideal.one_eq_top] at h1
          exact False.elim (hpPrime.ne_top (top_unique h1))
        | @insert q s hqs ih =>
          intro h1
          rw [Finset.prod_insert hqs, hpPrime.mul_le] at h1
          rcases h1 with hqp | hsp
          · exact ⟨q, Finset.mem_insert_self q s, hqp⟩
          · obtain ⟨q', hq's, hq'p⟩ := ih hsp
            exact ⟨q', Finset.mem_insert_of_mem hq's, hq'p⟩
      obtain ⟨q, hqT₂, hqp⟩ := hex_prod T₂ hprod
      have hqT : q ∈ T := (Finset.mem_filter.mp hqT₂).1
      have hqp_eq : q = p := (Finset.mem_filter.mp hqT).2 p hpS hqp
      subst hqp_eq
      exact (Finset.mem_filter.mp hqT₂).2 (Finset.mem_filter.mp hpT₁).2
  have hb_ex : ∃ b ∈ J, ∀ p ∈ T₁, b ∉ p := by
    by_contra h
    push_neg at h
    have hsub : (J : Set R) ⊆ ⋃ p ∈ T₁, (p : Set R) := by
      intro b hb
      obtain ⟨p, hp, hbp⟩ := h b hb
      exact Set.mem_biUnion hp hbp
    obtain ⟨p, hpT₁, hJp⟩ := (Ideal.subset_union_prime (f := id) (⊥ : Ideal R) (⊥ : Ideal R)
      (fun p hp _ _ => ((hS_mem p).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)).mp hsub
    exact hJ_not_T₁ p hpT₁ hJp
  obtain ⟨b, hbJ, hbT₁⟩ := hb_ex
  refine ⟨a + b, I.add_mem haI (Submodule.smul_le_right (hJ_mI hbJ)), ?_, ?_⟩
  · intro hab
    have : a = (a + b) - b := by ring
    rw [this] at ha_not_mI
    exact ha_not_mI ((IsLocalRing.maximalIdeal R • I).sub_mem hab (hJ_mI hbJ))
  · have hnotmem : a + b ∉ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
      intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨p, hpAss, habp⟩ := hmem
      obtain ⟨q, hqT, hpq⟩ := hT_max p ((hS_mem p).mpr hpAss)
      have habq : a + b ∈ q := hpq habp
      by_cases haq : a ∈ q
      · have hqT₁ : q ∈ T₁ := Finset.mem_filter.mpr ⟨hqT, haq⟩
        have hbq : b ∈ q := by
          have : b = (a + b) - a := by ring
          rw [this]; exact q.sub_mem habq haq
        exact hbT₁ q hqT₁ hbq
      · have hqT₂ : q ∈ T₂ := Finset.mem_filter.mpr ⟨hqT, haq⟩
        have hbq : b ∈ q := hJ_T₂ q hqT₂ hbJ
        have haq' : a ∈ q := by
          have : a = (a + b) - b := by ring
          rw [this]; exact q.sub_mem habq hbq
        exact haq haq'
    rw [biUnion_associatedPrimes_eq_compl_regular R R] at hnotmem
    exact Set.not_mem_compl_iff.mp hnotmem

end Block5

section Block6

abbrev ModSpan {R : Type} [CommRing R] (x : R) (M : Type)
    [AddCommGroup M] [Module R M] : Type :=
  M ⧸ (Ideal.span {x} • (⊤ : Submodule R M))

lemma mem_span_singleton_smul_top {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (x : R) (m : M) :
    m ∈ Ideal.span {x} • (⊤ : Submodule R M) ↔ ∃ u : M, x • u = m := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr u _
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      exact ⟨c • u, by rw [smul_smul]⟩
    · rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
      exact ⟨u₁ + u₂, smul_add x u₁ u₂⟩
  · rintro ⟨u, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

lemma hasFinFreeRes_mod_regular {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (x : R) (hxR : IsSMulRegular R x)
    {n : ℕ} {chi : ℤ} (h : HasFinFreeRes R M n chi) :
    IsSMulRegular M x →
      HasFinFreeRes (R ⧸ Ideal.span {x}) (ModSpan x M) n chi := by
  let Rbar := R ⧸ Ideal.span {x}
  let mkx := Ideal.Quotient.mk (Ideal.span {x})
  induction h with
  | base M m e =>
    intro _
    let φ : M →ₗ[R] (Fin m → Rbar) :=
      { toFun := fun v i => mkx (e v i)
        map_add' := fun v w => by ext i; simp
        map_smul' := fun r v => by ext i; simp [mkx]; rfl }
    have hker : Ideal.span {x} • (⊤ : Submodule R M) ≤ LinearMap.ker φ := by
      intro v hv
      rw [mem_span_singleton_smul_top] at hv
      obtain ⟨u, rfl⟩ := hv
      rw [LinearMap.mem_ker]
      ext i
      change mkx (e (x • u) i) = 0
      rw [map_smul, Pi.smul_apply, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let ψR : ModSpan x M →ₗ[R] (Fin m → Rbar) := Submodule.liftQ _ φ hker
    let ψ : ModSpan x M →ₗ[Rbar] (Fin m → Rbar) := linearMapExtendQuot (Ideal.span {x}) ψR
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro z₁ z₂ h12
        obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
        obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
        rw [Submodule.Quotient.eq, mem_span_singleton_smul_top]
        have hdiff : ∀ i : Fin m, ∃ c : R, e (v₁ - v₂) i = x * c := by
          intro i
          have hi : mkx (e v₁ i) = mkx (e v₂ i) := congrFun h12 i
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hi
          obtain ⟨c, hc⟩ := hi
          exact ⟨c, by rw [map_sub, Pi.sub_apply, hc]⟩
        choose c hc using hdiff
        refine ⟨e.symm c, ?_⟩
        apply e.injective
        ext i
        rw [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, hc i]
      · intro y
        have hlift : ∀ i : Fin m, ∃ c : R, mkx c = y i :=
          fun i => Ideal.Quotient.mk_surjective (y i)
        choose c hc using hlift
        refine ⟨Submodule.Quotient.mk (e.symm c), ?_⟩
        ext i
        change mkx (e (e.symm c) i) = y i
        rw [LinearEquiv.apply_symm_apply, hc i]
    exact HasFinFreeRes.base _ m (LinearEquiv.ofBijective ψ hψ_bij)
  | step M n chi m f hf hk ih =>
    intro hxM
    have hxF : IsSMulRegular (Fin m → R) x := by
      intro u v huv
      ext i
      exact hxR (congrFun huv i)
    have hxK : IsSMulRegular (LinearMap.ker f) x :=
      IsSMulRegular.submodule (LinearMap.ker f) x hxF
    have ihK : HasFinFreeRes Rbar (ModSpan x (LinearMap.ker f)) n chi := ih hxK
    let φF : (Fin m → R) →ₗ[R] (Fin m → Rbar) :=
      { toFun := fun u i => mkx (u i)
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; rfl }
    have hkerF : Ideal.span {x} • (⊤ : Submodule R (Fin m → R)) ≤ LinearMap.ker φF := by
      intro u hu
      rw [mem_span_singleton_smul_top] at hu
      obtain ⟨w, rfl⟩ := hu
      rw [LinearMap.mem_ker]; ext i
      change mkx (x * w i) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    let ψFR : ModSpan x (Fin m → R) →ₗ[R] (Fin m → Rbar) := Submodule.liftQ _ φF hkerF
    let ψF : ModSpan x (Fin m → R) →ₗ[Rbar] (Fin m → Rbar) :=
      linearMapExtendQuot (Ideal.span {x}) ψFR
    have hψF_bij : Function.Bijective ψF := by
      constructor
      · intro z₁ z₂ h12
        obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
        obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
        rw [Submodule.Quotient.eq, mem_span_singleton_smul_top]
        have hdiff : ∀ i, ∃ c : R, u₁ i - u₂ i = x * c := fun i =>
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun h12 i))
        choose c hc using hdiff
        exact ⟨c, by ext i; exact (hc i).symm⟩
      · intro y
        choose c hc using fun i => Ideal.Quotient.mk_surjective (y i)
        exact ⟨Submodule.Quotient.mk c, by ext i; exact hc i⟩
    let eF : ModSpan x (Fin m → R) ≃ₗ[Rbar] (Fin m → Rbar) := LinearEquiv.ofBijective ψF hψF_bij
    let fbarR : ModSpan x (Fin m → R) →ₗ[R] ModSpan x M :=
      Submodule.mapQ _ _ f (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top)
    let fbar : ModSpan x (Fin m → R) →ₗ[Rbar] ModSpan x M :=
      linearMapExtendQuot (Ideal.span {x}) fbarR
    let g : (Fin m → Rbar) →ₗ[Rbar] ModSpan x M := fbar.comp eF.symm.toLinearMap
    have hg : Function.Surjective g := by
      intro z
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨u, rfl⟩ := hf v
      exact ⟨eF (Submodule.Quotient.mk u), by simp [g, fbar, linearMapExtendQuot, fbarR]⟩
    let ιbarR : ModSpan x (LinearMap.ker f) →ₗ[R] ModSpan x (Fin m → R) :=
      Submodule.mapQ _ _ (LinearMap.ker f).subtype (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top)
    let ιbar : ModSpan x (LinearMap.ker f) →ₗ[Rbar] ModSpan x (Fin m → R) :=
      linearMapExtendQuot (Ideal.span {x}) ιbarR
    have hιbar_inj : Function.Injective ιbar := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change Submodule.Quotient.mk k.1 = (0 : ModSpan x (Fin m → R)) at hz
      rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top] at hz
      obtain ⟨u, hu⟩ := hz
      have hfu : f u = 0 := by
        apply hxM
        change x • f u = x • (0 : M)
        rw [smul_zero, ← map_smul, hu]
        exact k.2
      rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top]
      exact ⟨⟨u, hfu⟩, Subtype.ext hu⟩
    have hrange_eq : LinearMap.range (eF.toLinearMap.comp ιbar) = LinearMap.ker g := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, g,
        LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨z, rfl⟩
        rw [LinearEquiv.symm_apply_apply]
        obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change Submodule.Quotient.mk (f k.1) = (0 : ModSpan x M)
        rw [LinearMap.mem_ker.mp k.2, Submodule.Quotient.mk_zero]
      · intro hy
        obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (eF.symm y)
        rw [← hu] at hy
        change Submodule.Quotient.mk (f u) = (0 : ModSpan x M) at hy
        rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top] at hy
        obtain ⟨w, hw⟩ := hy
        obtain ⟨v, rfl⟩ := hf w
        have hmem : u - x • v ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub, map_smul, hw, sub_self]
        refine ⟨Submodule.Quotient.mk ⟨u - x • v, hmem⟩, ?_⟩
        apply eF.symm.injective
        rw [LinearEquiv.symm_apply_apply, ← hu]
        change Submodule.Quotient.mk (u - x • v) = (Submodule.Quotient.mk u : ModSpan x (Fin m → R))
        rw [Submodule.Quotient.eq, mem_span_singleton_smul_top]
        exact ⟨-v, by rw [smul_neg]; abel⟩
    let φK : ModSpan x (LinearMap.ker f) →ₗ[Rbar] LinearMap.ker g :=
      (eF.toLinearMap.comp ιbar).codRestrict (LinearMap.ker g) (fun z => by
        rw [← hrange_eq]; exact LinearMap.mem_range_self _ z)
    have hφK_bij : Function.Bijective φK := by
      constructor
      · intro z₁ z₂ h12
        have h12' := congrArg (Subtype.val : LinearMap.ker g → (Fin m → Rbar)) h12
        change eF (ιbar z₁) = eF (ιbar z₂) at h12'
        exact hιbar_inj (eF.injective h12')
      · rintro ⟨y, hy⟩
        rw [← hrange_eq] at hy
        obtain ⟨z, hz⟩ := hy
        exact ⟨z, Subtype.ext hz⟩
    let ek : LinearMap.ker g ≃ₗ[Rbar] ModSpan x (LinearMap.ker f) :=
      (LinearEquiv.ofBijective φK hφK_bij).symm
    exact HasFinFreeRes.step _ n chi m g hg (hasFinFreeRes_of_equiv ihK ek)

end Block6

section Block7

lemma exists_cotangent_unit_proj {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (hItop : I ≠ ⊤) (k : ℕ)
    (hfree : Module.Free (R ⧸ I) I.Cotangent)
    (hrank : Module.finrank (R ⧸ I) I.Cotangent = k + 1)
    (x : R) (hxI : x ∈ I) (hx_not_mI : x ∉ IsLocalRing.maximalIdeal R • I) :
    ∃ (b : Basis (Fin (k + 1)) (R ⧸ I) I.Cotangent) (i₀ : Fin (k + 1))
      (u₀ : (R ⧸ I)ˣ), b.repr (I.toCotangent ⟨x, hxI⟩) i₀ = (u₀ : R ⧸ I) := by
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial hItop
  haveI : Module.Finite R I := inferInstance
  haveI : Module.Finite R I.Cotangent :=
    Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
  haveI : Module.Finite (R ⧸ I) I.Cotangent :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ I) _
  let b : Basis (Fin (k + 1)) (R ⧸ I) I.Cotangent :=
    Module.finBasisOfFinrankEq (R ⧸ I) I.Cotangent hrank
  let v : I.Cotangent := I.toCotangent ⟨x, hxI⟩
  have hunit_ex : ∃ i₀ : Fin (k + 1), IsUnit (b.repr v i₀) := by
    by_contra hnu
    push_neg at hnu
    have hlift_c : ∀ i : Fin (k + 1), ∃ r : R, Ideal.Quotient.mk I r = b.repr v i :=
      fun i => Ideal.Quotient.mk_surjective _
    choose c hc using hlift_c
    have hcm : ∀ i : Fin (k + 1), c i ∈ IsLocalRing.maximalIdeal R := by
      intro i hu
      apply hnu i
      rw [← hc i]
      exact hu.map (Ideal.Quotient.mk I)
    have hlift_b : ∀ i : Fin (k + 1), ∃ y : I, I.toCotangent y = b i :=
      fun i => I.toCotangent_surjective _
    choose y hy using hlift_b
    let s : I := ∑ i : Fin (k + 1), c i • y i
    have hs_cot : I.toCotangent s = v := by
      rw [map_sum, ← b.sum_repr v]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hy i, ← hc i]
      exact (algebraMap_smul (R ⧸ I) (c i) (b i)).symm
    have hdiff : x - s.1 ∈ I ^ 2 := by
      have h0 : I.toCotangent (⟨x, hxI⟩ - s) = 0 := by rw [map_sub, hs_cot, sub_self]
      exact (I.toCotangent_eq_zero _).mp h0
    have hdiff_mI : x - s.1 ∈ IsLocalRing.maximalIdeal R • I := by
      have hle : I ^ 2 ≤ IsLocalRing.maximalIdeal R • I := by
        rw [pow_two, ← Ideal.smul_eq_mul]
        exact Submodule.smul_mono_left (IsLocalRing.le_maximalIdeal hItop)
      exact hle hdiff
    have hs_mI : s.1 ∈ IsLocalRing.maximalIdeal R • I := by
      have hval : s.1 = ∑ i : Fin (k + 1), c i • (y i).1 := by
        simp [s]
      rw [hval]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hcm i) (y i).2
    have hx_mI : x ∈ IsLocalRing.maximalIdeal R • I := by
      have : x = (x - s.1) + s.1 := by ring
      rw [this]
      exact (IsLocalRing.maximalIdeal R • I).add_mem hdiff_mI hs_mI
    exact hx_not_mI hx_mI
  obtain ⟨i₀, hu₀⟩ := hunit_ex
  exact ⟨b, i₀, hu₀.unit, hu₀.unit_spec.symm⟩

lemma step_mod_regular_cotangent {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hItop : I ≠ ⊤) (k : ℕ)
    (x : R) (hxI : x ∈ I)
    (b : Basis (Fin (k + 1)) (R ⧸ I) I.Cotangent) (i₀ : Fin (k + 1))
    (u₀ : (R ⧸ I)ˣ) (hu₀ : b.repr (I.toCotangent ⟨x, hxI⟩) i₀ = (u₀ : R ⧸ I)) :
    let Rbar := R ⧸ Ideal.span {x}
    let mkx := Ideal.Quotient.mk (Ideal.span {x})
    let Ibar := I.map mkx
    Ibar ≠ ⊤ ∧
      Module.Free (Rbar ⧸ Ibar) Ibar.Cotangent ∧
      Module.finrank (Rbar ⧸ Ibar) Ibar.Cotangent = k := by
  intro Rbar mkx Ibar
  have hsp_le : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hxI
  have hIbar_ne_top : Ibar ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Ibar.comap mkx := by rw [htop]; trivial
    rw [Ideal.comap_map_of_surjective mkx Ideal.Quotient.mk_surjective] at h1
    have hker : Ideal.comap mkx ⊥ = Ideal.span {x} := Ideal.mk_ker
    rw [hker, sup_eq_left.mpr hsp_le] at h1
    exact hItop ((Ideal.eq_top_iff_one I).mpr h1)
  haveI : Nontrivial (Rbar ⧸ Ibar) := Ideal.Quotient.nontrivial hIbar_ne_top
  let v : I.Cotangent := I.toCotangent ⟨x, hxI⟩
  let u₀inv : R ⧸ I := ↑(u₀⁻¹)
  let π : I.Cotangent →ₗ[R ⧸ I] (R ⧸ I) :=
    u₀inv • ((Finsupp.lapply i₀).comp b.repr.toLinearMap)
  let eQ : (Rbar ⧸ Ibar) ≃+* (R ⧸ I) :=
    (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {x}) I).trans
      (Ideal.quotEquivOfEq (sup_eq_right.mpr hsp_le))
  have heQ_mk : ∀ r : R, eQ (Ideal.Quotient.mk Ibar (mkx r)) = Ideal.Quotient.mk I r := fun _ => rfl
  let φ : I.Cotangent →ₗ[R] Ibar.Cotangent :=
    Ideal.mapCotangent I Ibar (Ideal.Quotient.mkₐ R (Ideal.span {x}))
      (fun a ha => Ideal.mem_map_of_mem mkx ha)
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨a, ha⟩, rfl⟩ := Ibar.toCotangent_surjective z
    dsimp only [Ibar] at ha
    rw [Ideal.map_eq_submodule_map] at ha
    obtain ⟨r, hrI, rfl⟩ := ha
    exact ⟨I.toCotangent ⟨r, hrI⟩, rfl⟩
  have hφv : φ v = 0 := by
    change Ibar.toCotangent ⟨mkx x, _⟩ = 0
    have h0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [show (⟨mkx x, Ideal.mem_map_of_mem mkx hxI⟩ : Ibar) = 0 from Subtype.ext h0, map_zero]
  have hφ_ker : ∀ w : I.Cotangent, φ w = 0 → ∃ t : R ⧸ I, w = t • v := by
    intro w hw
    obtain ⟨⟨a, ha⟩, rfl⟩ := I.toCotangent_surjective w
    change Ibar.toCotangent ⟨mkx a, _⟩ = 0 at hw
    rw [Ibar.toCotangent_eq_zero] at hw
    dsimp only [Ibar] at hw
    rw [← Ideal.map_pow, Ideal.map_eq_submodule_map] at hw
    obtain ⟨b', hbI2, hba⟩ := hw
    have hab : a - b' ∈ Ideal.span {x} := Ideal.Quotient.eq.mp hba.symm
    rw [Ideal.mem_span_singleton] at hab
    obtain ⟨r, hr⟩ := hab
    refine ⟨Ideal.Quotient.mk I r, ?_⟩
    have h1 : (Ideal.Quotient.mk I r) • v = I.toCotangent ⟨r * x, I.mul_mem_left r hxI⟩ := by
      change algebraMap R (R ⧸ I) r • v = _
      rw [algebraMap_smul (R ⧸ I) r v, ← map_smul]
      rfl
    rw [h1, I.toCotangent_eq]
    have hsub : a - r * x = b' := by linear_combination hr
    change a - r * x ∈ I ^ 2
    rw [hsub]; exact hbI2
  have hφ_smul : ∀ (c : Rbar ⧸ Ibar) (w : I.Cotangent), φ (eQ c • w) = c • φ w := by
    intro c w
    obtain ⟨cbar, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective cbar
    rw [heQ_mk r]
    change φ (algebraMap R (R ⧸ I) r • w) = algebraMap Rbar (Rbar ⧸ Ibar) (mkx r) • φ w
    rw [algebraMap_smul (R ⧸ I) r w, map_smul, algebraMap_smul (Rbar ⧸ Ibar) (mkx r) (φ w)]
    rfl
  let w : Fin k → Ibar.Cotangent := fun j => φ (b (i₀.succAbove j))
  have hw_li : LinearIndependent (Rbar ⧸ Ibar) w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hsum0 : φ (∑ l : Fin k, eQ (g l) • b (i₀.succAbove l)) = 0 := by
      rw [map_sum]
      calc ∑ l : Fin k, φ (eQ (g l) • b (i₀.succAbove l))
          = ∑ l : Fin k, g l • φ (b (i₀.succAbove l)) :=
            Finset.sum_congr rfl fun l _ => hφ_smul (g l) _
        _ = 0 := hg
    obtain ⟨t, ht⟩ := hφ_ker _ hsum0
    have hi0 := congrArg (fun z => b.repr z i₀) ht
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at hi0
    have hlhs : ∑ l : Fin k, eQ (g l) * (if i₀.succAbove l = i₀ then (1 : R ⧸ I) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg (Fin.succAbove_ne i₀ l), mul_zero]
    rw [hlhs, hu₀] at hi0
    have ht0 : t = 0 := by
      have hmul : t * (u₀ : R ⧸ I) = 0 := hi0.symm
      calc t = t * ((u₀ : R ⧸ I) * u₀inv) := by simp [u₀inv]
        _ = (t * (u₀ : R ⧸ I)) * u₀inv := by ring
        _ = 0 * u₀inv := by rw [hmul]
        _ = 0 := zero_mul _
    rw [ht0, zero_smul] at ht
    have hcoeff := congrArg (fun z => b.repr z (i₀.succAbove j)) ht
    simp only [map_sum, map_smul, map_zero, Finsupp.coe_finset_sum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
      Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at hcoeff
    have hsingle :
        ∑ l : Fin k, eQ (g l) * (if i₀.succAbove l = i₀.succAbove j then (1 : R ⧸ I) else 0) =
          eQ (g j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        rw [if_neg (fun heq => hlj (Fin.succAbove_right_injective heq)), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsingle] at hcoeff
    exact eQ.injective (by rw [hcoeff, map_zero])
  have hw_span : Submodule.span (Rbar ⧸ Ibar) (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨y, rfl⟩ := hφ_surj z
    let y' : I.Cotangent := y - π y • v
    have hφy' : φ y' = φ y := by
      rw [map_sub]
      have h1 : φ (π y • v) = eQ.symm (π y) • φ v := by
        rw [← hφ_smul, RingEquiv.apply_symm_apply]
      rw [h1, hφv, smul_zero, sub_zero]
    have hy'i0 : b.repr y' i₀ = 0 := by
      simp only [y', map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, π, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply, v, hu₀]
      calc b.repr y i₀ - u₀inv * b.repr y i₀ * (u₀ : R ⧸ I)
          = b.repr y i₀ - b.repr y i₀ * ((u₀ : R ⧸ I) * u₀inv) := by ring
        _ = 0 := by simp [u₀inv]
    have hy'sum : y' = ∑ j : Fin k, b.repr y' (i₀.succAbove j) • b (i₀.succAbove j) := by
      conv_lhs => rw [← b.sum_repr y']
      rw [Fin.sum_univ_succAbove _ i₀, hy'i0, zero_smul, zero_add]
    rw [← hφy', hy'sum, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hsm : φ (b.repr y' (i₀.succAbove j) • b (i₀.succAbove j)) =
        eQ.symm (b.repr y' (i₀.succAbove j)) • w j := by
      rw [← hφ_smul, RingEquiv.apply_symm_apply]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  let bbar : Basis (Fin k) (Rbar ⧸ Ibar) Ibar.Cotangent := Basis.mk hw_li hw_span.ge
  exact ⟨hIbar_ne_top, Module.Free.of_basis bbar, by
    rw [Module.finrank_eq_card_basis bbar, Fintype.card_fin]⟩

private def step_mod_regular_p {R : Type} [CommRing R] (I : Ideal R) (x : R) :
    ModSpan x I →ₗ[R ⧸ Ideal.span {x}] (I.map (Ideal.Quotient.mk (Ideal.span {x}))) :=
  let mkx := Ideal.Quotient.mk (Ideal.span {x})
  let Ibar := I.map mkx
  let pR : ModSpan x I →ₗ[R] Ibar :=
    Submodule.liftQ _
      { toFun := fun a => ⟨mkx a.1, Ideal.mem_map_of_mem mkx a.2⟩
        map_add' := fun a b => Subtype.ext (map_add mkx a.1 b.1)
        map_smul' := fun r a => Subtype.ext (by
          change mkx (r * a.1) = mkx r * mkx a.1
          exact map_mul mkx r a.1) }
      (by
        intro a ha
        rw [mem_span_singleton_smul_top] at ha
        obtain ⟨u, rfl⟩ := ha
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change mkx (x * u.1) = 0
        rw [map_mul]
        have hx0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [hx0, zero_mul])
  linearMapExtendQuot (Ideal.span {x}) pR

private lemma step_mod_regular_p_surj {R : Type} [CommRing R] (I : Ideal R) (x : R) :
    Function.Surjective (step_mod_regular_p I x) := by
  rintro ⟨y, hy⟩
  rw [Ideal.map_eq_submodule_map] at hy
  obtain ⟨r, hrI, rfl⟩ := hy
  exact ⟨Submodule.Quotient.mk ⟨r, hrI⟩, rfl⟩

private noncomputable def step_mod_regular_retract {R : Type} [CommRing R]
    (I : Ideal R) (x : R) (hxI : x ∈ I)
    (π : I.Cotangent →ₗ[R ⧸ I] (R ⧸ I)) (hπv : π (I.toCotangent ⟨x, hxI⟩) = 1) :
    Retract (ModuleCat.of (R ⧸ Ideal.span {x}) (I.map (Ideal.Quotient.mk (Ideal.span {x}))))
      (ModuleCat.of (R ⧸ Ideal.span {x}) (ModSpan x I)) := by
  let Rbar := R ⧸ Ideal.span {x}
  let mkx := Ideal.Quotient.mk (Ideal.span {x})
  let Ibar := I.map mkx
  let p : ModSpan x I →ₗ[Rbar] Ibar := step_mod_regular_p I x
  have hp_surj : Function.Surjective p := step_mod_regular_p_surj I x
  let q : ModSpan x I →ₗ[R] I.Cotangent :=
    Submodule.liftQ _ I.toCotangent (by
      intro a ha
      rw [mem_span_singleton_smul_top] at ha
      obtain ⟨u, rfl⟩ := ha
      rw [LinearMap.mem_ker, I.toCotangent_eq_zero, pow_two]
      exact Ideal.mul_mem_mul hxI u.2)
  let ψ0 : R →ₗ[R] ModSpan x I :=
    { toFun := fun r => Submodule.Quotient.mk (⟨r * x, I.mul_mem_left r hxI⟩ : I)
      map_add' := fun r₁ r₂ => by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (by change (r₁ + r₂) * x = r₁ * x + r₂ * x; ring))
      map_smul' := fun r₁ r₂ => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (by change (r₁ * r₂) * x = r₁ * (r₂ * x); ring)) }
  let ψ : (R ⧸ I) →ₗ[R] ModSpan x I :=
    Submodule.liftQ I ψ0 (by
      intro r hrI
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨r * x, I.mul_mem_left r hxI⟩ : I) = (0 : ModSpan x I)
      rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton_smul_top]
      exact ⟨⟨r, hrI⟩, Subtype.ext (mul_comm x r)⟩)
  let hR : ModSpan x I →ₗ[R] ModSpan x I :=
    LinearMap.id - ψ.comp ((π.restrictScalars R).comp q)
  let h : ModSpan x I →ₗ[Rbar] ModSpan x I := linearMapExtendQuot (Ideal.span {x}) hR
  have hker_le : LinearMap.ker p ≤ LinearMap.ker h := by
    intro z hz
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [LinearMap.mem_ker] at hz ⊢
    have ha0 : mkx a = 0 := congrArg Subtype.val hz
    have hax : a ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp ha0
    rw [Ideal.mem_span_singleton] at hax
    obtain ⟨r, hr⟩ := hax
    have haeq : (⟨a, ha⟩ : I) = r • (⟨x, hxI⟩ : I) :=
      Subtype.ext (by change a = r * x; rw [hr, mul_comm])
    have hπa : π (I.toCotangent ⟨a, ha⟩) = Ideal.Quotient.mk I r := by
      rw [haeq, map_smul, ← algebraMap_smul (R ⧸ I) r (I.toCotangent ⟨x, hxI⟩),
        map_smul, hπv, smul_eq_mul, mul_one]
      rfl
    have hha : h (Submodule.Quotient.mk ⟨a, ha⟩) =
        Submodule.Quotient.mk ⟨a, ha⟩ - ψ (π (I.toCotangent ⟨a, ha⟩)) := rfl
    rw [hha, hπa]
    change Submodule.Quotient.mk (⟨a, ha⟩ : I) -
      Submodule.Quotient.mk (⟨r * x, I.mul_mem_left r hxI⟩ : I) = 0
    rw [sub_eq_zero]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by change a = r * x; rw [hr, mul_comm]))
  let s : Ibar →ₗ[Rbar] ModSpan x I :=
    (Submodule.liftQ (LinearMap.ker p) h hker_le).comp
      (p.quotKerEquivOfSurjective hp_surj).symm.toLinearMap
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := hp_surj y
    have hinv : (p.quotKerEquivOfSurjective hp_surj).symm (p z) = Submodule.Quotient.mk z := by
      apply (p.quotKerEquivOfSurjective hp_surj).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have hsz : s (p z) = h z := by
      change Submodule.liftQ (LinearMap.ker p) h hker_le
        ((p.quotKerEquivOfSurjective hp_surj).symm (p z)) = h z
      rw [hinv]; rfl
    change p (s (p z)) = p z
    rw [hsz]
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hha : h (Submodule.Quotient.mk ⟨a, ha⟩) =
        Submodule.Quotient.mk ⟨a, ha⟩ - ψ (π (I.toCotangent ⟨a, ha⟩)) := rfl
    rw [hha, map_sub, sub_eq_self]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (π (I.toCotangent ⟨a, ha⟩))
    rw [← hr]
    apply Subtype.ext
    change mkx (r * x) = 0
    rw [map_mul]
    have hx0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hx0, mul_zero]
  exact { i := ModuleCat.ofHom s, r := ModuleCat.ofHom p, retract := ModuleCat.hom_ext hps }

lemma step_mod_regular_pd {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) {n : ℕ} (hpd : HasProjectiveDimensionLE (ModuleCat.of R I) n)
    (x : R) (hxI : x ∈ I) (hxR : IsSMulRegular R x)
    (π : I.Cotangent →ₗ[R ⧸ I] (R ⧸ I)) (hπv : π (I.toCotangent ⟨x, hxI⟩) = 1) :
    let Rbar := R ⧸ Ideal.span {x}
    let mkx := Ideal.Quotient.mk (Ideal.span {x})
    let Ibar := I.map mkx
    HasProjectiveDimensionLE (ModuleCat.of Rbar Ibar) n := by
  intro Rbar mkx Ibar
  have hmin : HasMinFreeRes R I n := hasMinFreeRes_of_hasProjectiveDimensionLE R n I hpd
  obtain ⟨chi, hres⟩ := hasFinFreeRes_of_hasMinFreeRes hmin
  have hxI_reg : IsSMulRegular I x := IsSMulRegular.submodule I x hxR
  have hres_mod : HasFinFreeRes Rbar (ModSpan x I) n chi :=
    hasFinFreeRes_mod_regular x hxR hres hxI_reg
  have hpd_mod : HasProjectiveDimensionLE (ModuleCat.of Rbar (ModSpan x I)) n :=
    hasProjectiveDimensionLE_of_hasFinFreeRes hres_mod
  exact (step_mod_regular_retract I x hxI π hπv).hasProjectiveDimensionLT (n + 1)

end Block7

section Block8

open scoped Pointwise

lemma backward_main :
    ∀ (r : ℕ) (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      (I : Ideal R), I ≠ ⊤ →
      Module.Free (R ⧸ I) I.Cotangent →
      Module.finrank (R ⧸ I) I.Cotangent = r →
      (∃ n, HasProjectiveDimensionLE (ModuleCat.of R I) n) →
      ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧ Ideal.ofList rs = I
  | 0, R, _, _, _, I, hItop, hfree, hrank, _ => by
    haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial hItop
    haveI : Module.Finite R I := inferInstance
    haveI : Module.Finite R I.Cotangent :=
      Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
    haveI : Module.Finite (R ⧸ I) I.Cotangent :=
      Module.Finite.of_restrictScalars_finite R (R ⧸ I) _
    let b0 : Basis (Fin 0) (R ⧸ I) I.Cotangent :=
      Module.finBasisOfFinrankEq (R ⧸ I) I.Cotangent hrank
    haveI : Subsingleton I.Cotangent := b0.equivFun.toEquiv.subsingleton
    have hidem : IsIdempotentElem I := I.cotangent_subsingleton_iff.mp inferInstance
    have hle : I ≤ IsLocalRing.maximalIdeal R • I := by
      calc I = I * I := hidem.symm
        _ = I • I := (Ideal.smul_eq_mul I I).symm
        _ ≤ IsLocalRing.maximalIdeal R • I :=
          Submodule.smul_mono_left (IsLocalRing.le_maximalIdeal hItop)
    have hIbot : I = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I (IsNoetherian.noetherian I) hle
        (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    refine ⟨[], ?_, by rw [Ideal.ofList_nil, hIbot]⟩
    refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil R R, ?_⟩
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    exact top_ne_bot
  | k + 1, R, _, _, _, I, hItop, hfree, hrank, ⟨n, hpd⟩ => by
    have hI0 : I ≠ ⊥ := by
      intro hbot
      subst hbot
      haveI : Nontrivial (R ⧸ (⊥ : Ideal R)) := Ideal.Quotient.nontrivial hItop
      haveI : Subsingleton (⊥ : Ideal R).Cotangent :=
        (⊥ : Ideal R).cotangent_subsingleton_iff.mpr (by simp [IsIdempotentElem])
      have : Module.finrank (R ⧸ (⊥ : Ideal R)) (⊥ : Ideal R).Cotangent = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    have hmin : HasMinFreeRes R I n := hasMinFreeRes_of_hasProjectiveDimensionLE R n I hpd
    obtain ⟨chi, hres⟩ := hasFinFreeRes_of_hasMinFreeRes hmin
    obtain ⟨x, hxI, hx_not_mI, hxR⟩ := exists_regular_not_mem_max_smul I hI0 hItop hres
    obtain ⟨b, i₀, u₀, hu₀⟩ := exists_cotangent_unit_proj I hItop k hfree hrank x hxI hx_not_mI
    let u₀inv : R ⧸ I := ↑(u₀⁻¹)
    let π : I.Cotangent →ₗ[R ⧸ I] (R ⧸ I) :=
      u₀inv • ((Finsupp.lapply i₀).comp b.repr.toLinearMap)
    have hπv : π (I.toCotangent ⟨x, hxI⟩) = 1 := by
      simp [π, hu₀, u₀inv]
    let Rbar := R ⧸ Ideal.span {x}
    let mkx := Ideal.Quotient.mk (Ideal.span {x})
    let Ibar := I.map mkx
    have hsp_le : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hxI
    haveI : Nontrivial Rbar := Ideal.Quotient.nontrivial (fun htop =>
      hItop (top_unique (htop ▸ hsp_le)))
    haveI : IsLocalHom mkx := IsLocalHom.of_surjective mkx Ideal.Quotient.mk_surjective
    haveI : IsLocalRing Rbar := IsLocalRing.of_surjective mkx Ideal.Quotient.mk_surjective
    obtain ⟨hIbar_ne_top, hfree_bar, hrank_bar⟩ :=
      step_mod_regular_cotangent I hItop k x hxI b i₀ u₀ hu₀
    have hpd_bar : HasProjectiveDimensionLE (ModuleCat.of Rbar Ibar) n :=
      step_mod_regular_pd I hpd x hxI hxR π hπv
    obtain ⟨rs_bar, hrs_bar_reg, hrs_bar_eq⟩ :=
      backward_main k Rbar Ibar hIbar_ne_top hfree_bar hrank_bar ⟨n, hpd_bar⟩
    choose lift hlift using (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
    let rs : List R := rs_bar.map lift
    have hrs_map : rs.map mkx = rs_bar := by
      rw [List.map_map]
      simp [Function.comp_def, mkx, hlift]
    refine ⟨x :: rs, ?_, ?_⟩
    · rw [RingTheory.Sequence.isRegular_cons_iff']
      refine ⟨hxR, ?_⟩
      rw [hrs_map]
      have heq_sub : Ideal.span {x} = x • (⊤ : Submodule R R) := by
        rw [← Submodule.ideal_span_singleton_smul]
        ext r
        rw [mem_span_singleton_smul_top, Ideal.mem_span_singleton]
        exact ⟨fun h => by obtain ⟨c, rfl⟩ := h; exact ⟨c, rfl⟩,
          fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
      let eR : Rbar ≃ₗ[R] QuotSMulTop x R := Submodule.quotEquivOfEq _ _ heq_sub
      let eRbar : Rbar ≃ₗ[Rbar] QuotSMulTop x R :=
        LinearEquiv.ofBijective (linearMapExtendQuot (Ideal.span {x}) eR.toLinearMap) eR.bijective
      exact (eRbar.isRegular_congr rs_bar).mp hrs_bar_reg
    · have hmap_eq : (Ideal.ofList (x :: rs)).map mkx = I.map mkx := by
        rw [Ideal.ofList_cons, Ideal.map_sup, Ideal.map_ofList, hrs_map, hrs_bar_eq]
        have hx0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hsp0 : (Ideal.span {x}).map mkx = ⊥ := by
          rw [Ideal.map_span, Set.image_singleton, hx0, Ideal.span_singleton_eq_bot]
        rw [hsp0, bot_sup_eq]
      have hcomap := congrArg (Ideal.comap mkx) hmap_eq
      rw [Ideal.comap_map_of_surjective mkx Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective mkx Ideal.Quotient.mk_surjective] at hcomap
      have hker : Ideal.comap mkx ⊥ = Ideal.span {x} := Ideal.mk_ker
      rw [hker] at hcomap
      have h1 : Ideal.span {x} ≤ Ideal.ofList (x :: rs) := by
        rw [Ideal.ofList_cons]; exact le_sup_left
      rw [sup_eq_left.mpr h1, sup_eq_left.mpr hsp_le] at hcomap
      exact hcomap

end Block8

end B81
end

section
open IsLocalRing ModuleCat CategoryTheory
namespace B65
open IsLocalRing ModuleCat CategoryTheory Abelian
/-! ### Module 1: Elementary `Abelian.Ext` toolkit in `ModuleCat.{0} R` -/

def mkSES {R : Type} [CommRing R]
    {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hfg : g.comp f = 0) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.moduleCatMk f g hfg

lemma mkSES_shortExact {R : Type} [CommRing R]
    {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : LinearMap.range f = LinearMap.ker g) :
    (mkSES f g (by
      ext x
      have hx : f x ∈ LinearMap.ker g := by rw [← hker]; exact ⟨x, rfl⟩
      exact hx)).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact hker
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

lemma ext_subsingleton_of_iso_left {R : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (Y : ModuleCat.{0} R) (i : ℕ)
    (h : Subsingleton (Abelian.Ext.{0} (of.{0} R M) Y i)) :
    Subsingleton (Abelian.Ext.{0} (of.{0} R N) Y i) := by
  refine ⟨fun x y => ?_⟩
  have h1 : (Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp x (zero_add i) =
      (Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp y (zero_add i) := h.elim _ _
  have h2 := congrArg (fun z => (Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)).comp z (zero_add i)) h1
  simp only [Ext.mk₀_comp_mk₀_assoc] at h2
  have hid : ModuleCat.ofHom e.symm.toLinearMap ≫ ModuleCat.ofHom e.toLinearMap = 𝟙 _ := by
    ext z; simp
  simpa [hid] using h2

lemma ext_subsingleton_of_iso_right {R : Type} [CommRing R]
    (X : ModuleCat.{0} R)
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (i : ℕ)
    (h : Subsingleton (Abelian.Ext.{0} X (of.{0} R M) i)) :
    Subsingleton (Abelian.Ext.{0} X (of.{0} R N) i) := by
  refine ⟨fun x y => ?_⟩
  have h1 : x.comp (Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)) (add_zero i) =
      y.comp (Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)) (add_zero i) := h.elim _ _
  have h2 := congrArg (fun z => z.comp (Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)) (add_zero i)) h1
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀] at h2
  have hid : ModuleCat.ofHom e.symm.toLinearMap ≫ ModuleCat.ofHom e.toLinearMap = 𝟙 _ := by
    ext z; simp
  simpa [hid] using h2

lemma ext_subsingleton_of_ses {R : Type} [CommRing R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    (Y : ModuleCat.{0} R) (i : ℕ)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₁ Y i))
    (h3 : Subsingleton (Abelian.Ext.{0} S.X₃ Y i)) :
    Subsingleton (Abelian.Ext.{0} S.X₂ Y i) := by
  refine ⟨fun a b => ?_⟩
  suffices h0 : ∀ x : Abelian.Ext.{0} S.X₂ Y i, x = 0 by rw [h0 a, h0 b]
  intro x
  have hfx : (Ext.mk₀ S.f).comp x (zero_add i) = 0 := h1.elim _ _
  obtain ⟨x₃, hx₃⟩ := Ext.contravariant_sequence_exact₂ hS Y x hfx
  have hx₃0 : x₃ = 0 := h3.elim _ _
  rw [← hx₃, hx₃0, Ext.comp_zero]

lemma ext_dimShift_succ_subsingleton {R : Type} [CommRing R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{0} R) (i : ℕ) (hi : 1 ≤ i) :
    Subsingleton (Abelian.Ext.{0} S.X₃ Y (i + 1)) ↔ Subsingleton (Abelian.Ext.{0} S.X₁ Y i) := by
  constructor
  · intro h3
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ x : Abelian.Ext.{0} S.X₁ Y i, x = 0 by rw [h0 a, h0 b]
    intro x
    have hx : hS.extClass.comp x (add_comm 1 i) = 0 := h3.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y x (add_comm 1 i) hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hx₂0 : x₂ = 0 := Ext.eq_zero_of_projective x₂
    rw [← hx₂, hx₂0, Ext.comp_zero]
  · intro h1
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ x : Abelian.Ext.{0} S.X₃ Y (i + 1), x = 0 by rw [h0 a, h0 b]
    intro x
    have hgx : (Ext.mk₀ S.g).comp x (zero_add (i + 1)) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS Y x hgx (add_comm 1 i)
    have hx₁0 : x₁ = 0 := h1.elim _ _
    rw [← hx₁, hx₁0, Ext.comp_zero]

lemma ext1_subsingleton_iff {R : Type} [CommRing R]
    {M₁ M₂ M₃ Y : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup Y]
    [Module R M₁] [Module R M₂] [Module R M₃] [Module R Y]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : LinearMap.range f = LinearMap.ker g)
    [hP : Projective (of.{0} R M₂)] :
    Subsingleton (Abelian.Ext.{0} (of.{0} R M₃) (of.{0} R Y) 1) ↔
      ∀ φ : M₁ →ₗ[R] Y, ∃ ψ : M₂ →ₗ[R] Y, ψ.comp f = φ := by
  let S := mkSES f g (by
    ext x
    have hx : f x ∈ LinearMap.ker g := by rw [← hker]; exact ⟨x, rfl⟩
    exact hx)
  haveI : Projective S.X₂ := hP
  have hS : S.ShortExact := mkSES_shortExact f g hf hg hker
  constructor
  · intro h1 φ
    have h0 : hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1) = 0 := h1.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS (of.{0} R Y)
      (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1) h0
    let ψ : M₂ →ₗ[R] Y := (Ext.homEquiv₀ x₂).hom
    refine ⟨ψ, ?_⟩
    have hmk : Ext.mk₀ (ModuleCat.ofHom ψ) = x₂ := Ext.mk₀_homEquiv₀_apply x₂
    rw [← hmk, Ext.mk₀_comp_mk₀] at hx₂
    have heq := (Ext.mk₀_bijective (of.{0} R M₁) (of.{0} R Y)).1 hx₂
    exact congrArg ModuleCat.Hom.hom heq
  · intro hlift
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ x : Abelian.Ext.{0} (of.{0} R M₃) (of.{0} R Y) 1, x = 0 by rw [h0 a, h0 b]
    intro x
    have hgx : (Ext.mk₀ S.g).comp x (zero_add 1) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS (of.{0} R Y) x hgx (add_zero 1)
    obtain ⟨ψ, hψ⟩ := hlift (Ext.homEquiv₀ x₁).hom
    have hfac : (Ext.mk₀ S.f).comp (Ext.mk₀ (ModuleCat.ofHom ψ)) (zero_add 0) = x₁ := by
      rw [Ext.mk₀_comp_mk₀]
      have : S.f ≫ ModuleCat.ofHom ψ = Ext.homEquiv₀ x₁ := by
        ext z; exact congrArg (fun l => l z) hψ
      rw [this, Ext.mk₀_homEquiv₀_apply]
    rw [← hx₁, ← hfac, ShortComplex.ShortExact.extClass_comp_assoc]

/-! ### Module 1b: `R`-module structure on `Ext` and commutativity of scalar multiplication -/

noncomputable def extRightModule {R : Type} [CommRing R]
    (X Y : ModuleCat.{0} R) (i : ℕ) : Module R (Abelian.Ext.{0} X Y i) where
  smul r e := e.comp (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero i)
  one_smul e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom ((1 : R) • LinearMap.id))) (add_zero i) = e
    have h1 : ModuleCat.ofHom ((1 : R) • (LinearMap.id : Y →ₗ[R] Y)) = 𝟙 Y := by ext z; simp
    rw [h1, Ext.comp_mk₀_id]
  mul_smul r s e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom ((r * s) • LinearMap.id))) (add_zero i) =
      (e.comp (Ext.mk₀ (ModuleCat.ofHom (s • LinearMap.id))) (add_zero i)).comp
        (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero i)
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    congr 2
    ext z
    change (r * s) • z = r • (s • z)
    exact mul_smul r s z
  smul_zero r := by
    change (0 : Abelian.Ext.{0} X Y i).comp _ _ = 0
    exact Ext.zero_comp X i _ i (add_zero i)
  smul_add r e₁ e₂ := by
    change (e₁ + e₂).comp _ _ = e₁.comp _ _ + e₂.comp _ _
    exact Ext.add_comp _ _ _ _
  add_smul r s e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom ((r + s) • LinearMap.id))) (add_zero i) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero i) +
      e.comp (Ext.mk₀ (ModuleCat.ofHom (s • LinearMap.id))) (add_zero i)
    have hadd : ModuleCat.ofHom ((r + s) • (LinearMap.id : Y →ₗ[R] Y)) =
        ModuleCat.ofHom (r • LinearMap.id) + ModuleCat.ofHom (s • LinearMap.id) := by
      ext z; simp [add_smul]
    rw [hadd, Ext.mk₀_add, Ext.comp_add]
  zero_smul e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom ((0 : R) • LinearMap.id))) (add_zero i) = 0
    have h0 : ModuleCat.ofHom ((0 : R) • (LinearMap.id : Y →ₗ[R] Y)) = 0 := by ext z; simp
    rw [h0, Ext.mk₀_zero, Ext.comp_zero]

lemma ext_smul_comm {R : Type} [CommRing R] (x : R)
    (X Y : ModuleCat.{0} R) (i : ℕ) (e : Abelian.Ext.{0} X Y i) :
    (Ext.mk₀ (ModuleCat.ofHom (x • LinearMap.id))).comp e (zero_add i) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (x • LinearMap.id))) (add_zero i) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  apply Ext.ext
  rw [Ext.comp_hom, Ext.comp_hom, Ext.mk₀_hom, Ext.mk₀_hom,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  -- Represent e.hom via DerivedCategory.right_fac_of_isStrictlyLE on shift -(i:ℤ)
  let sX := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj X
  let sY := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj Y
  let μC (K : CochainComplex (ModuleCat.{0} R) ℤ) : K ⟶ K :=
    { f := fun n => ModuleCat.ofHom (x • LinearMap.id)
      comm' := fun n m _ => by ext z; simp }
  have hμ_nat : ∀ {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L),
      μC K ≫ f = f ≫ μC L := fun f => by
    ext n z; simp [μC]
  have hμ_shift : ∀ (K : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ),
      (μC K)⟦a⟧' = μC (K⟦a⟧) := fun K a => by
    ext n z; rfl
  -- Obtain a roof representing the shifted morphism in DerivedCategory
  let φ : DerivedCategory.Q.obj sX ⟶ DerivedCategory.Q.obj (sY⟦(i : ℤ)⟧) :=
    (((SingleFunctors.evaluation _ _ 0).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{0} R))).inv.app X) ≫
    e.hom ≫
    (((SingleFunctors.evaluation _ _ 0).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{0} R))).hom.app Y)⟦(i : ℤ)⟧' ≫
    (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY
  obtain ⟨K, _, π, hπ, g, hφ⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE (C := ModuleCat.{0} R) φ 0
  have hμ_inv : DerivedCategory.Q.map (μC sX) ≫ inv (DerivedCategory.Q.map π) =
      inv (DerivedCategory.Q.map π) ≫ DerivedCategory.Q.map (μC K) := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← Functor.map_comp, hμ_nat, Functor.map_comp,
      IsIso.inv_hom_id_assoc]
  have hμ_φ : DerivedCategory.Q.map (μC sX) ≫ φ = φ ≫ DerivedCategory.Q.map (μC (sY⟦(i : ℤ)⟧)) := by
    rw [hφ, Category.assoc, ← Category.assoc (DerivedCategory.Q.map (μC sX)), hμ_inv,
      Category.assoc, ← Functor.map_comp, hμ_nat, Functor.map_comp]
  -- Transport back through the singleFunctorsPostcompQIso and commShiftIso
  let eIso := (SingleFunctors.evaluation (ModuleCat.{0} R) (DerivedCategory (ModuleCat.{0} R)) 0).mapIso
    (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{0} R))
  have hμ_sX : DerivedCategory.Q.map (μC sX) =
      eIso.inv.app X ≫
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
      eIso.hom.app X := by
    have h := eIso.hom.naturality (ModuleCat.ofHom (x • LinearMap.id) : X ⟶ X)
    have hmap : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (ModuleCat.ofHom (x • LinearMap.id) : X ⟶ X) = μC sX := by
      ext n z
      by_cases hn : n = 0
      · subst hn; rfl
      · have hzero : Limits.IsZero (sX.X n) := by
          dsimp [sX]; exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
        exact congrArg (fun (f : sX.X n ⟶ sX.X n) => f z) (hzero.eq_of_tgt _ _)
    rw [← hmap]
    have h' : (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
        eIso.hom.app X =
        eIso.hom.app X ≫ DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (ModuleCat.ofHom (x • LinearMap.id))) := h
    rw [← Category.assoc]
    have hinv : eIso.inv.app X ≫ (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map
        (ModuleCat.ofHom (x • LinearMap.id)) ≫ eIso.hom.app X =
        eIso.inv.app X ≫ eIso.hom.app X ≫ DerivedCategory.Q.map
          ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id))) := by
      rw [h']
    rw [Category.assoc, hinv, Iso.inv_hom_id_app_assoc]
  have hμ_sY : DerivedCategory.Q.map (μC (sY⟦(i : ℤ)⟧)) =
      (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
      (eIso.inv.app Y ≫
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
      eIso.hom.app Y)⟦(i : ℤ)⟧' ≫
      (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY := by
    have h1 := eIso.hom.naturality (ModuleCat.ofHom (x • LinearMap.id) : Y ⟶ Y)
    have hmap : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (ModuleCat.ofHom (x • LinearMap.id) : Y ⟶ Y) = μC sY := by
      ext n z
      by_cases hn : n = 0
      · subst hn; rfl
      · have hzero : Limits.IsZero (sY.X n) := by
          dsimp [sY]; exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
        exact congrArg (fun (f : sY.X n ⟶ sY.X n) => f z) (hzero.eq_of_tgt _ _)
    have h2 : DerivedCategory.Q.map (μC sY) =
        eIso.inv.app Y ≫
        (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
        eIso.hom.app Y := by
      rw [← hmap]
      have h1' : (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
          eIso.hom.app Y =
          eIso.hom.app Y ≫ DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
            (ModuleCat.ofHom (x • LinearMap.id))) := h1
      rw [h1', Iso.inv_hom_id_app_assoc]
    rw [← h2, ← hμ_shift sY (i : ℤ)]
    have hcomm := (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.naturality (μC sY)
    have hcomm' : DerivedCategory.Q.map ((μC sY)⟦(i : ℤ)⟧') ≫
        (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY =
        (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
        (DerivedCategory.Q.map (μC sY))⟦(i : ℤ)⟧' := hcomm
    calc
      DerivedCategory.Q.map ((μC sY)⟦(i : ℤ)⟧')
          = DerivedCategory.Q.map ((μC sY)⟦(i : ℤ)⟧') ≫
            ((DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
            (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY) := by
              rw [Iso.hom_inv_id_app]; exact (Category.comp_id _).symm
      _ = (DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
            (DerivedCategory.Q.map (μC sY))⟦(i : ℤ)⟧' ≫
            (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY := by
              rw [← Category.assoc, hcomm', Category.assoc]
  have hμ_φ' : eIso.inv.app X ≫
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
      e.hom ≫ (eIso.hom.app Y)⟦(i : ℤ)⟧' ≫ (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY =
      eIso.inv.app X ≫ e.hom ≫
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)))⟦(i : ℤ)⟧' ≫
      (eIso.hom.app Y)⟦(i : ℤ)⟧' ≫ (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY := by
    rw [hμ_sX, hμ_sY] at hμ_φ
    calc
      eIso.inv.app X ≫
        (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
        e.hom ≫ (eIso.hom.app Y)⟦(i : ℤ)⟧' ≫ (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY
          = (eIso.inv.app X ≫
              (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
              eIso.hom.app X) ≫ φ := by
            dsimp only [φ, eIso]
            simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
      _ = φ ≫
            ((DerivedCategory.Q.commShiftIso (i : ℤ)).hom.app sY ≫
              (eIso.inv.app Y ≫
                (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)) ≫
                eIso.hom.app Y)⟦(i : ℤ)⟧' ≫
              (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY) := hμ_φ
      _ = eIso.inv.app X ≫ e.hom ≫
          ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (ModuleCat.ofHom (x • LinearMap.id)))⟦(i : ℤ)⟧' ≫
          (eIso.hom.app Y)⟦(i : ℤ)⟧' ≫ (DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY := by
            dsimp only [φ, eIso]
            simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
            rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
              Iso.hom_inv_id_app_assoc, Functor.map_comp_assoc]
  have h1 := (cancel_epi (eIso.inv.app X)).mp hμ_φ'
  have h2 := (cancel_mono ((DerivedCategory.Q.commShiftIso (i : ℤ)).inv.app sY)).mp
    (by simpa only [← Category.assoc] using h1)
  have h3 := (cancel_mono ((eIso.hom.app Y)⟦(i : ℤ)⟧')).mp
    (by simpa only [← Category.assoc] using h2)
  exact h3

/-! ### Module 2: Vanishing of `Ext^i_A(M, A)` for f.g. `M` over a Gorenstein local ring -/

lemma ext_fg_of_noetherian {A : Type} [CommRing A] [IsNoetherianRing A] :
    ∀ (i : ℕ), 1 ≤ i →
      ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
        @Module.Finite A (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) i) _ _
          (extRightModule (of.{0} A M) (of.{0} A A) i) := by
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  induction k with
  | zero =>
    intro M _ _ _
    letI : Module A (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) 1) :=
      extRightModule (of.{0} A M) (of.{0} A A) 1
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := A) (M := M)
    let g : (Fin n → A) →ₗ[A] M := Fintype.linearCombination A f
    have hg : Function.Surjective g := by
      intro m
      have hm : m ∈ Submodule.span A (Set.range f) := hf ▸ trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      rcases hm with ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      simp [g, Fintype.linearCombination_apply, Finsupp.sum_fintype]
    let K := LinearMap.ker g
    let S := mkSES K.subtype g (by ext x; exact x.2)
    have hS : S.ShortExact := mkSES_shortExact K.subtype g Subtype.val_injective hg
      (by simp [K])
    haveI : Projective S.X₂ := ModuleCat.projective_of_free (Pi.basisFun A (Fin n))
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    -- Hom_A(K, A) is finitely generated over A
    have hHomFG : Module.Finite A (K →ₗ[A] A) := by
      obtain ⟨m, u, hu⟩ := Module.Finite.exists_fin (R := A) (M := K)
      let p : (Fin m → A) →ₗ[A] K := Fintype.linearCombination A u
      have hp : Function.Surjective p := by
        intro x
        have hx : x ∈ Submodule.span A (Set.range u) := hu ▸ trivial
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
        rcases hx with ⟨c, rfl⟩
        exact ⟨c, by simp [p, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
      let inj : (K →ₗ[A] A) →ₗ[A] ((Fin m → A) →ₗ[A] A) := LinearMap.lcomp A A p
      have hinj : Function.Injective inj := fun φ₁ φ₂ h => by
        ext x; obtain ⟨y, rfl⟩ := hp x; exact congrArg (fun l => l y) h
      haveI : Module.Finite A ((Fin m → A) →ₗ[A] A) := Module.Finite.linearMap A A (Fin m → A) A
      exact Module.Finite.of_injective inj hinj
    -- Surjective A-linear map (K →ₗ[A] A) → Ext (of A M) (of A A) 1
    let δ : (K →ₗ[A] A) →ₗ[A] Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) 1 :=
      { toFun := fun φ => hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1)
        map_add' := fun φ₁ φ₂ => by
          have hadd : ModuleCat.ofHom (φ₁ + φ₂) = ModuleCat.ofHom φ₁ + ModuleCat.ofHom φ₂ := rfl
          rw [hadd, Ext.mk₀_add, Ext.comp_add]
        map_smul' := fun r φ => by
          change hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (r • φ))) (add_zero 1) =
            (hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1)).comp
              (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero 1)
          rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
          congr 2 }
    have hδ_surj : Function.Surjective δ := by
      intro e
      have hge : (Ext.mk₀ S.g).comp e (zero_add 1) = 0 := Ext.eq_zero_of_projective _
      obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS (of.{0} A A) e hge (add_zero 1)
      refine ⟨(Ext.homEquiv₀ x₁).hom, ?_⟩
      change hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (Ext.homEquiv₀ x₁).hom)) (add_zero 1) = e
      rw [ModuleCat.ofHom_hom, Ext.mk₀_homEquiv₀_apply, hx₁]
    exact Module.Finite.of_surjective δ hδ_surj
  | succ k ih =>
    intro M _ _ _
    letI : Module A (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) (k + 2)) :=
      extRightModule (of.{0} A M) (of.{0} A A) (k + 2)
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := A) (M := M)
    let g : (Fin n → A) →ₗ[A] M := Fintype.linearCombination A f
    have hg : Function.Surjective g := by
      intro m
      have hm : m ∈ Submodule.span A (Set.range f) := hf ▸ trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      rcases hm with ⟨c, rfl⟩
      exact ⟨c, by simp [g, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
    let K := LinearMap.ker g
    let S := mkSES K.subtype g (by ext x; exact x.2)
    have hS : S.ShortExact := mkSES_shortExact K.subtype g Subtype.val_injective hg (by simp [K])
    haveI : Projective S.X₂ := ModuleCat.projective_of_free (Pi.basisFun A (Fin n))
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    letI : Module A (Abelian.Ext.{0} (of.{0} A K) (of.{0} A A) (k + 1)) :=
      extRightModule (of.{0} A K) (of.{0} A A) (k + 1)
    haveI : Module.Finite A (Abelian.Ext.{0} (of.{0} A K) (of.{0} A A) (k + 1)) :=
      ih (Nat.succ_pos k) K
    let δ : Abelian.Ext.{0} (of.{0} A K) (of.{0} A A) (k + 1) →ₗ[A]
        Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) (k + 2) :=
      { toFun := fun e => hS.extClass.comp e (add_comm 1 (k + 1))
        map_add' := fun e₁ e₂ => Ext.comp_add _ _ _ _
        map_smul' := fun r e => by
          change hS.extClass.comp (e.comp (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero _))
            (add_comm 1 (k + 1)) =
            (hS.extClass.comp e (add_comm 1 (k + 1))).comp
              (Ext.mk₀ (ModuleCat.ofHom (r • LinearMap.id))) (add_zero _)
          rw [Ext.comp_assoc_of_third_deg_zero] }
    have hδ_surj : Function.Surjective δ := by
      intro e
      have hge : (Ext.mk₀ S.g).comp e (zero_add (k + 2)) = 0 := Ext.eq_zero_of_projective _
      exact Ext.contravariant_sequence_exact₃ hS (of.{0} A A) e hge (add_comm 1 (k + 1))
    exact Module.Finite.of_surjective δ hδ_surj

lemma prime_filtration_ext {A : Type} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (i : ℕ)
    (hP : ∀ q : Ideal A, q.IsPrime → I ≤ q →
      Subsingleton (Abelian.Ext.{0} (of.{0} A (A ⧸ q)) (of.{0} A A) i))
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hI : ∀ a ∈ I, ∀ m : M, a • m = 0) :
    Subsingleton (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) i) := by
  haveI : IsNoetherian A M := isNoetherian_of_isNoetherianRing_of_finite A M
  have hquot : ∀ N : Submodule A M,
      Subsingleton (Abelian.Ext.{0} (of.{0} A (M ⧸ N)) (of.{0} A A) i) := by
    intro N
    induction N using WellFoundedGT.induction with
    | ind N ih =>
      by_cases htop : N = ⊤
      · subst htop
        have hzero : Subsingleton (M ⧸ (⊤ : Submodule A M)) :=
          (Submodule.Quotient.subsingleton_iff _).mpr (fun _ => trivial)
        refine ⟨fun a b => ?_⟩
        have h0 : (0 : ModuleCat.of.{0} A (M ⧸ (⊤ : Submodule A M)) ⟶
            ModuleCat.of.{0} A (M ⧸ (⊤ : Submodule A M))) = 𝟙 _ := by
          ext z; exact Subsingleton.elim _ _
        have ha : a = 0 := by rw [← Ext.mk₀_id_comp a, ← h0, Ext.mk₀_zero, Ext.zero_comp]
        have hb : b = 0 := by rw [← Ext.mk₀_id_comp b, ← h0, Ext.mk₀_zero, Ext.zero_comp]
        rw [ha, hb]
      · haveI : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_of_lt_top N (lt_top_iff_ne_top.mpr htop)
        obtain ⟨q, hq⟩ := associatedPrimes.nonempty A (M ⧸ N)
        rcases hq with ⟨hq_prime, y, hq_eq⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
        have hIq : I ≤ q := by
          intro a ha
          rw [hq_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          rw [← Submodule.Quotient.mk_smul, hI a ha x, Submodule.Quotient.mk_zero]
        let N' : Submodule A M := N ⊔ Submodule.span A {x}
        have hNlt : N < N' := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro heq
          have hxN : x ∈ N := by
            rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
          have hy0 : Submodule.Quotient.mk (p := N) x = 0 :=
            (Submodule.Quotient.mk_eq_zero N).mpr hxN
          have hqtop : q = ⊤ := by
            rw [hq_eq, hy0, eq_top_iff]
            intro a _
            rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_zero]
          exact hq_prime.ne_top hqtop
        -- Short exact sequence 0 → A/q → M/N → M/N' → 0
        let f : (A ⧸ q) →ₗ[A] (M ⧸ N) :=
          Submodule.liftQ q (LinearMap.toSpanSingleton A (M ⧸ N) (Submodule.Quotient.mk x)) (by
            intro a ha
            rw [hq_eq] at ha
            exact ha)
        have hf_inj : Function.Injective f := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro z hz
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective q z
          have ha : a • Submodule.Quotient.mk (p := N) x = 0 := hz
          have haq : a ∈ q := by rw [hq_eq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]; exact ha
          exact (Submodule.Quotient.mk_eq_zero q).mpr haq
        let g : (M ⧸ N) →ₗ[A] (M ⧸ N') := Submodule.factor le_sup_left
        have hg_surj : Function.Surjective g := Submodule.factor_surjective le_sup_left
        have hker : LinearMap.range f = LinearMap.ker g := by
          ext z
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N z
          have hgmk : g (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := rfl
          rw [LinearMap.mem_range, LinearMap.mem_ker, hgmk, Submodule.Quotient.mk_eq_zero]
          simp only [N', Submodule.mem_sup, Submodule.mem_span_singleton]
          constructor
          · rintro ⟨w, hw⟩
            obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective q w
            have heq : a • Submodule.Quotient.mk (p := N) x = Submodule.Quotient.mk m := hw
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at heq
            exact ⟨m - a • x, by simpa using N.neg_mem heq, a • x, ⟨a, rfl⟩, by abel⟩
          · rintro ⟨n, hn, _, ⟨a, rfl⟩, hsum⟩
            refine ⟨Submodule.Quotient.mk a, ?_⟩
            change a • Submodule.Quotient.mk (p := N) x = Submodule.Quotient.mk m
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
            have : a • x - m = -n := by rw [← hsum]; abel
            rw [this]; exact N.neg_mem hn
        let S := mkSES f g (LinearMap.ext fun z => by
          have hz : f z ∈ LinearMap.ker g := by rw [← hker]; exact ⟨z, rfl⟩
          exact hz)
        have hS : S.ShortExact := mkSES_shortExact f g hf_inj hg_surj hker
        exact ext_subsingleton_of_ses hS (of.{0} A A) i (hP q hq_prime hIq) (ih N' hNlt)
  exact ext_subsingleton_of_iso_left (Submodule.quotEquivOfEqBot ⊥ rfl) (of.{0} A A) i (hquot ⊥)

lemma gorensteinLocal_ext_fg_vanish {A : Type} [CommRing A] [hA : IsGorensteinLocalRing A] :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      ∀ i : ℕ, n ≤ i → Subsingleton (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) i) := by
  obtain ⟨n₀, hn₀⟩ := IsGorensteinLocalRing.injDim_le_infity (R := A)
  refine ⟨max n₀ 1, le_max_right _ _, ?_⟩
  have hprime : ∀ p : Ideal A, p.IsPrime →
      ∀ i : ℕ, max n₀ 1 ≤ i → Subsingleton (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i) := by
    intro p
    induction p using WellFoundedGT.induction with
    | ind p ih =>
      intro hp i hi
      by_cases hmax : p = IsLocalRing.maximalIdeal A
      · subst hmax
        exact hn₀ i (le_trans (le_max_left _ _) hi)
      · have hlt : p < IsLocalRing.maximalIdeal A :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) hmax
        obtain ⟨x, hx_m, hx_p⟩ := SetLike.exists_of_lt hlt
        let J : Ideal A := p ⊔ Ideal.span {x}
        have hpltJ : p < J :=
          lt_of_le_of_ne le_sup_left fun heq =>
            hx_p (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
        have hJ_vanish : ∀ j : ℕ, max n₀ 1 ≤ j →
            Subsingleton (Abelian.Ext.{0} (of.{0} A (A ⧸ J)) (of.{0} A A) j) := by
          intro j hj
          refine prime_filtration_ext J j (fun q hq hJq => ih q (lt_of_lt_of_le hpltJ hJq) hq j hj)
            (A ⧸ J) (fun a ha m => ?_)
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective J m
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact J.mul_mem_right b ha
        -- Short exact sequence 0 → A/p --(· x)--> A/p → A/J → 0
        let mulX : (A ⧸ p) →ₗ[A] (A ⧸ p) := x • LinearMap.id
        have hmulX_inj : Function.Injective mulX := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro z hz
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p z
          have hxa : x * a ∈ p := by
            have : x • Submodule.Quotient.mk (p := p) a = 0 := hz
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
            exact this
          have hap : a ∈ p := (hp.mem_or_mem hxa).resolve_left hx_p
          exact (Submodule.Quotient.mk_eq_zero p).mpr hap
        let proj : (A ⧸ p) →ₗ[A] (A ⧸ J) := Submodule.factor le_sup_left
        have hproj_surj : Function.Surjective proj := Submodule.factor_surjective le_sup_left
        have hker : LinearMap.range mulX = LinearMap.ker proj := by
          ext z
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p z
          have hpmk : proj (Submodule.Quotient.mk a) = Submodule.Quotient.mk a := rfl
          rw [LinearMap.mem_range, LinearMap.mem_ker, hpmk, Submodule.Quotient.mk_eq_zero]
          simp only [J, Submodule.mem_sup, Ideal.mem_span_singleton]
          constructor
          · rintro ⟨w, hw⟩
            obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective p w
            have heq : x • Submodule.Quotient.mk (p := p) b = Submodule.Quotient.mk a := hw
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at heq
            exact ⟨a - x * b, by simpa using p.neg_mem heq, x * b, ⟨b, rfl⟩, by ring⟩
          · rintro ⟨u, hu, _, ⟨b, rfl⟩, hsum⟩
            refine ⟨Submodule.Quotient.mk b, ?_⟩
            change x • Submodule.Quotient.mk (p := p) b = Submodule.Quotient.mk a
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
            have : x • b - a = -u := by rw [smul_eq_mul, ← hsum]; ring
            rw [this]; exact p.neg_mem hu
        let S := mkSES mulX proj (LinearMap.ext fun z => by
          have hz : mulX z ∈ LinearMap.ker proj := by rw [← hker]; exact ⟨z, rfl⟩
          exact hz)
        have hS : S.ShortExact := mkSES_shortExact mulX proj hmulX_inj hproj_surj hker
        -- Apply Nakayama to E = Ext^i_A(A/p, A)
        letI : Module A (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i) :=
          extRightModule (of.{0} A (A ⧸ p)) (of.{0} A A) i
        haveI : Module.Finite A (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i) :=
          ext_fg_of_noetherian i (le_trans (le_max_right _ _) hi) (A ⧸ p)
        have hsurj_x : ∀ e : Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i,
            ∃ e', x • e' = e := by
          intro e
          have h0 : hS.extClass.comp e (add_comm 1 i) = 0 :=
            (hJ_vanish (i + 1) (by omega)).elim _ _
          obtain ⟨e', he'⟩ := Ext.contravariant_sequence_exact₁ hS (of.{0} A A) e (add_comm 1 i) h0
          refine ⟨e', ?_⟩
          change e'.comp (Ext.mk₀ (ModuleCat.ofHom (x • LinearMap.id))) (add_zero i) = e
          rw [← ext_smul_comm]
          exact he'
        have htop_le : (⊤ : Submodule A (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i)) ≤
            IsLocalRing.maximalIdeal A • ⊤ := by
          intro e _
          obtain ⟨e', rfl⟩ := hsurj_x e
          exact Submodule.smul_mem_smul hx_m trivial
        have hbot : (⊤ : Submodule A (Abelian.Ext.{0} (of.{0} A (A ⧸ p)) (of.{0} A A) i)) = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal A) ⊤
            (Module.Finite.fg_top) htop_le (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
        refine ⟨fun a b => ?_⟩
        have ha : a = 0 := by
          have : a ∈ (⊥ : Submodule A _) := hbot ▸ trivial
          exact this
        have hb : b = 0 := by
          have : b ∈ (⊥ : Submodule A _) := hbot ▸ trivial
          exact this
        rw [ha, hb]
  intro M _ _ _ i hi
  exact prime_filtration_ext ⊥ i (fun q hq _ => hprime q hq i hi) M (fun a ha m => by
    rw [Ideal.mem_bot.mp ha, zero_smul])

/-! ### Module 3: Localization of a Gorenstein local ring at any prime ideal -/

noncomputable def localizedFinFreeEquiv {A : Type} [CommRing A]
    (S : Submonoid A) (r : ℕ) :
    LocalizedModule S (Fin r → A) ≃ₗ[Localization S] (Fin r → Localization S) := by
  let As := Localization S
  let f : (Fin r → A) →ₗ[A] (Fin r → As) :=
    { toFun := fun v j => algebraMap A As (v j)
      map_add' := fun u v => by ext j; simp
      map_smul' := fun a v => by ext j; simp [Algebra.smul_def] }
  have hunit : ∀ s : S, IsUnit ((algebraMap A (Module.End A (Fin r → As))) (s : A)) := fun s => by
    rw [Module.End.isUnit_iff]
    constructor
    · intro u v huv
      ext j
      have h := congrFun huv j
      simp only [Module.algebraMap_end_apply, Pi.smul_apply, Algebra.smul_def] at h
      exact (IsLocalization.map_units As s).mul_left_cancel h
    · intro w
      refine ⟨fun j => IsLocalization.mk' As 1 s * w j, ?_⟩
      ext j
      simp only [Module.algebraMap_end_apply, Pi.smul_apply, Algebra.smul_def]
      rw [← mul_assoc, IsLocalization.mk'_spec', map_one, one_mul]
  let fwd : LocalizedModule S (Fin r → A) →ₗ[As] (Fin r → As) :=
    (IsLocalizedModule.lift S (LocalizedModule.mkLinearMap S (Fin r → A)) f hunit)
      |>.extendScalarsOfIsLocalization S As
  let bwd : (Fin r → As) →ₗ[As] LocalizedModule S (Fin r → A) :=
    { toFun := fun w => ∑ j : Fin r, w j • LocalizedModule.mk (Pi.single j (1 : A)) 1
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_smul, Finset.smul_sum] }
  refine LinearEquiv.ofLinear fwd bwd ?_ ?_
  · ext w j
    have h1 : ∀ i : Fin r, fwd (LocalizedModule.mk (Pi.single i (1 : A)) 1) =
        (Pi.single i (1 : As) : Fin r → As) := by
      intro i
      have hmk : fwd (LocalizedModule.mk (Pi.single i (1 : A)) 1) = f (Pi.single i (1 : A)) :=
        IsLocalizedModule.lift_apply S (LocalizedModule.mkLinearMap S (Fin r → A)) f hunit _
      rw [hmk]
      ext t
      by_cases ht : t = i
      · subst ht; simp [f, Pi.single_eq_same]
      · simp [f, Pi.single_eq_of_ne ht]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [h1 j, Pi.single_eq_same, mul_one]
    · intro i _ hij; rw [h1 i, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · ext x
    refine LocalizedModule.induction_on (fun v s => ?_) x
    have hmk : fwd (LocalizedModule.mk v s) = (IsLocalization.mk' As 1 s) • f v := by
      have hs : (algebraMap A As (s : A)) • fwd (LocalizedModule.mk v s) = f v := by
        rw [← map_smul]
        have hsm : (algebraMap A As (s : A)) • LocalizedModule.mk v s = LocalizedModule.mk v 1 := by
          rw [show algebraMap A As (s : A) = Localization.mk (s : A) 1 from rfl,
            LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
          exact ⟨1, by simp [Submonoid.smul_def]⟩
        rw [hsm]
        exact IsLocalizedModule.lift_apply S (LocalizedModule.mkLinearMap S (Fin r → A)) f hunit v
      ext j
      have hj := congrFun hs j
      simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
      apply (IsLocalization.map_units As s).mul_left_cancel
      rw [hj, ← mul_assoc, IsLocalization.mk'_spec', map_one, one_mul]
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [hmk]
    simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, f]
    have hsum : ∑ j : Fin r,
        (IsLocalization.mk' As 1 s * algebraMap A As (v j)) •
          (LocalizedModule.mk (Pi.single j (1 : A)) (1 : S) : LocalizedModule S (Fin r → A)) =
        (IsLocalization.mk' As 1 s) •
          (LocalizedModule.mk (∑ j : Fin r, v j • (Pi.single j (1 : A) : Fin r → A)) (1 : S) :
            LocalizedModule S (Fin r → A)) := by
      have hmksum : (LocalizedModule.mk (∑ j : Fin r, v j • (Pi.single j (1 : A) : Fin r → A)) (1 : S) :
          LocalizedModule S (Fin r → A)) =
          ∑ j : Fin r, LocalizedModule.mk (v j • (Pi.single j (1 : A) : Fin r → A)) (1 : S) :=
        map_sum (LocalizedModule.mkLinearMap S (Fin r → A)) _ _
      rw [hmksum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul, show algebraMap A As (v j) = Localization.mk (v j) 1 from rfl,
        LocalizedModule.mk_smul_mk, one_mul]
    rw [hsum]
    have hv : ∑ j : Fin r, v j • (Pi.single j (1 : A) : Fin r → A) = v := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hij; rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hv, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_smul, mul_one]

lemma localizedMap_mk {A : Type} [CommRing A] (S : Submonoid A)
    {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [Module A M₁] [Module A M₂]
    (g : M₁ →ₗ[A] M₂) (x : M₁) (s : S) :
    (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) (Localization S) g) (LocalizedModule.mk x s) =
      LocalizedModule.mk (g x) s := by
  let fS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
    (LocalizedModule.mkLinearMap S M₂) (Localization S) g
  have h1 : (algebraMap A (Localization S) (s : A)) • fS (LocalizedModule.mk x s) =
      LocalizedModule.mk (g x) 1 := by
    rw [← map_smul]
    have hsm : (algebraMap A (Localization S) (s : A)) • LocalizedModule.mk x s =
        LocalizedModule.mk x 1 := by
      rw [show algebraMap A (Localization S) (s : A) = Localization.mk (s : A) 1 from rfl,
        LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
      exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [hsm]
    exact IsLocalizedModule.map_apply S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) g x
  have h2 : (IsLocalization.mk' (Localization S) 1 s) •
      ((algebraMap A (Localization S) (s : A)) • fS (LocalizedModule.mk x s)) =
      (IsLocalization.mk' (Localization S) 1 s) • LocalizedModule.mk (g x) 1 := congrArg _ h1
  rw [← mul_smul, mul_comm, IsLocalization.mk'_spec', map_one, one_smul] at h2
  rw [h2, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_smul, mul_one]

lemma localizedMap_inj {A : Type} [CommRing A] (S : Submonoid A)
    {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [Module A M₁] [Module A M₂]
    (g : M₁ →ₗ[A] M₂) (hg : Function.Injective g) :
    Function.Injective (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) (Localization S) g) := by
  intro x y hxy
  rw [← sub_eq_zero] at hxy ⊢
  rw [← map_sub] at hxy
  revert hxy
  refine LocalizedModule.induction_on (fun m s h => ?_) (x - y)
  rw [localizedMap_mk] at h
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h ⊢
  rcases h with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  simp only [one_smul, smul_zero] at hu ⊢
  apply hg
  simpa [map_smul, map_zero] using hu

lemma localizedMap_surj {A : Type} [CommRing A] (S : Submonoid A)
    {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [Module A M₁] [Module A M₂]
    (g : M₁ →ₗ[A] M₂) (hg : Function.Surjective g) :
    Function.Surjective (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) (Localization S) g) := by
  intro y
  refine LocalizedModule.induction_on (fun m s => ?_) y
  obtain ⟨v, rfl⟩ := hg m
  exact ⟨LocalizedModule.mk v s, localizedMap_mk S g v s⟩

lemma localizedMap_range_eq_ker {A : Type} [CommRing A] (S : Submonoid A)
    {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module A M₁] [Module A M₂] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃) (hfg : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₁)
      (LocalizedModule.mkLinearMap S M₂) (Localization S) f) =
    LinearMap.ker (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M₂)
      (LocalizedModule.mkLinearMap S M₃) (Localization S) g) := by
  have hex := LocalizedModule.map_exact S f g (LinearMap.exact_iff.mpr hfg.symm)
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  exact (hex y).symm

lemma ext1_localized_vanish_core {A : Type} [CommRing A] [IsNoetherianRing A]
    (S : Submonoid A) (r : ℕ) (K M : Type)
    [AddCommGroup K] [Module A K] [Module.Finite A K]
    [AddCommGroup M] [Module A M]
    (f : K →ₗ[A] (Fin r → A)) (g : (Fin r → A) →ₗ[A] M)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : LinearMap.range f = LinearMap.ker g)
    (hM : Subsingleton (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) 1)) :
    Subsingleton (Abelian.Ext.{0} (of.{0} (Localization S) (LocalizedModule S M))
      (of.{0} (Localization S) (Localization S)) 1) := by
  let As := Localization S
  haveI : Projective (of.{0} A (Fin r → A)) := ModuleCat.projective_of_free (Pi.basisFun A (Fin r))
  have hliftA : ∀ φ : K →ₗ[A] A, ∃ ψ : (Fin r → A) →ₗ[A] A, ψ.comp f = φ :=
    (ext1_subsingleton_iff f g hf hg hker).mp hM
  let fS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S K)
    (LocalizedModule.mkLinearMap S (Fin r → A)) (Localization S) f
  let gS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
    (LocalizedModule.mkLinearMap S M) (Localization S) g
  have hfS_inj : Function.Injective fS := localizedMap_inj S f hf
  have hgS_surj : Function.Surjective gS := localizedMap_surj S g hg
  have hkerS : LinearMap.range fS = LinearMap.ker gS := localizedMap_range_eq_ker S f g hker
  haveI : Projective (of.{0} (Localization S) (LocalizedModule S (Fin r → A))) :=
    ModuleCat.projective_of_free ((Pi.basisFun (Localization S) (Fin r)).map
      (localizedFinFreeEquiv S r).symm)
  rw [ext1_subsingleton_iff (Y := Localization S) fS gS hfS_inj hgS_surj hkerS]
  intro Φ
  obtain ⟨m, genK, hgenK⟩ := Module.Finite.exists_fin (R := A) (M := K)
  let pK : (Fin m → A) →ₗ[A] K := Fintype.linearCombination A genK
  have hpK : Function.Surjective pK := by
    intro x
    have hx : x ∈ Submodule.span A (Set.range genK) := hgenK ▸ trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, rfl⟩
    exact ⟨c, by simp [pK, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
  haveI : Module.Finite A (LinearMap.ker pK) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker pK))
  obtain ⟨t, relK, hrelK⟩ := Module.Finite.exists_fin (R := A) (M := LinearMap.ker pK)
  have hmk_ex : ∀ j : Fin m, ∃ (a : A) (s : S),
      IsLocalization.mk' As a s = Φ (LocalizedModule.mk (genK j) 1) :=
    fun j => IsLocalization.mk'_surjective S _
  choose aJ sJ hsJ using hmk_ex
  let s₀ : S := ∏ j : Fin m, sJ j
  have hb_ex : ∀ j : Fin m, ∃ b : A,
      algebraMap A As b = algebraMap A As (s₀ : A) * Φ (LocalizedModule.mk (genK j) 1) := by
    intro j
    have hdvd : (sJ j : A) ∣ (s₀ : A) := by
      rw [Submonoid.coe_finset_prod]
      exact Finset.dvd_prod_of_mem (fun i => (sJ i : A)) (Finset.mem_univ j)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q * aJ j, ?_⟩
    calc
      algebraMap A As (q * aJ j)
          = algebraMap A As q * algebraMap A As (aJ j) := map_mul _ _ _
      _ = algebraMap A As q * (algebraMap A As (sJ j : A) * IsLocalization.mk' As (aJ j) (sJ j)) := by
            rw [IsLocalization.mk'_spec']
      _ = (algebraMap A As (sJ j : A) * algebraMap A As q) * Φ (LocalizedModule.mk (genK j) 1) := by
            rw [hsJ j]; ring
      _ = algebraMap A As (s₀ : A) * Φ (LocalizedModule.mk (genK j) 1) := by rw [← map_mul, ← hq]
  choose bJ hbJ using hb_ex
  have hrel_zero : ∀ l : Fin t, ∃ s' : S,
      (s' : A) * (∑ j : Fin m, (relK l).1 j * bJ j) = 0 := by
    intro l
    have hmap0 : algebraMap A As (∑ j : Fin m, (relK l).1 j * bJ j) = 0 := by
      rw [map_sum]
      have h1 : ∑ j : Fin m, algebraMap A As ((relK l).1 j * bJ j) =
          algebraMap A As (s₀ : A) * Φ (LocalizedModule.mk (pK (relK l).1) 1) := by
        rw [show pK (relK l).1 = ∑ j : Fin m, (relK l).1 j • genK j from
          Fintype.linearCombination_apply A genK (relK l).1]
        rw [show (LocalizedModule.mk (∑ j : Fin m, (relK l).1 j • genK j) (1 : S) :
            LocalizedModule S K) = ∑ j : Fin m, LocalizedModule.mk ((relK l).1 j • genK j) (1 : S)
          from map_sum (LocalizedModule.mkLinearMap S K) _ _, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hbJ j]
        have hsm : (LocalizedModule.mk ((relK l).1 j • genK j) (1 : S) : LocalizedModule S K) =
            (algebraMap A As ((relK l).1 j)) •
              (LocalizedModule.mk (genK j) (1 : S) : LocalizedModule S K) := by
          rw [show algebraMap A As ((relK l).1 j) = Localization.mk ((relK l).1 j) 1 from rfl,
            LocalizedModule.mk_smul_mk, one_mul]
        rw [hsm, map_smul, smul_eq_mul]
        ring
      rw [h1, (relK l).2, LocalizedModule.zero_mk, map_zero, mul_zero]
    exact (IsLocalization.map_eq_zero_iff S As _).mp hmap0
  choose s'L hs'L using hrel_zero
  let s₁ : S := ∏ l : Fin t, s'L l
  let sAll : S := s₁ * s₀
  let φ₀ : (Fin m → A) →ₗ[A] A :=
    { toFun := fun c => ∑ j : Fin m, c j * ((s₁ : A) * bJ j)
      map_add' := fun c₁ c₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hφ₀_ker : LinearMap.ker pK ≤ LinearMap.ker φ₀ := by
    intro c hc
    have hc_span : (⟨c, hc⟩ : LinearMap.ker pK) ∈ Submodule.span A (Set.range relK) :=
      hrelK ▸ trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hc_span
    rcases hc_span with ⟨d, hd⟩
    have hc_eq : c = ∑ l : Fin t, d l • (relK l).1 := by
      have := congrArg Subtype.val hd
      simpa [Finsupp.sum_fintype] using this.symm
    rw [LinearMap.mem_ker, hc_eq, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul]
    have hl0 : φ₀ (relK l).1 = 0 := by
      dsimp only [φ₀, LinearMap.coe_mk, AddHom.coe_mk]
      have hfac : ∑ j : Fin m, (relK l).1 j * ((s₁ : A) * bJ j) =
          (s₁ : A) * ∑ j : Fin m, (relK l).1 j * bJ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]
      have hdvd : (s'L l : A) ∣ (s₁ : A) := by
        rw [Submonoid.coe_finset_prod]
        exact Finset.dvd_prod_of_mem (fun i => (s'L i : A)) (Finset.mem_univ l)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, mul_comm (s'L l : A) q, mul_assoc, hs'L l, mul_zero]
    rw [hl0, smul_zero]
  let eK : ((Fin m → A) ⧸ LinearMap.ker pK) ≃ₗ[A] K :=
    LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker pK) pK le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
        fun x => by obtain ⟨c, rfl⟩ := hpK x; exact ⟨Submodule.Quotient.mk c, rfl⟩⟩
  let φ : K →ₗ[A] A := (Submodule.liftQ (LinearMap.ker pK) φ₀ hφ₀_ker).comp eK.symm.toLinearMap
  have hφ_comp : ∀ c : Fin m → A, φ (pK c) = φ₀ c := fun c => by
    have h1 : eK.symm (pK c) = Submodule.Quotient.mk c := (eK.symm_apply_eq).mpr rfl
    change Submodule.liftQ (LinearMap.ker pK) φ₀ hφ₀_ker (eK.symm (pK c)) = φ₀ c
    rw [h1]; rfl
  have hφ_eq : ∀ x : K, algebraMap A As (φ x) =
      algebraMap A As (sAll : A) * Φ (LocalizedModule.mk x 1) := by
    intro x
    obtain ⟨c, rfl⟩ := hpK x
    rw [hφ_comp c]
    dsimp only [φ₀, LinearMap.coe_mk, AddHom.coe_mk, sAll]
    rw [show pK c = ∑ j : Fin m, c j • genK j from by simp [pK, Fintype.linearCombination_apply]]
    rw [show (LocalizedModule.mk (∑ j : Fin m, c j • genK j) (1 : S) :
        LocalizedModule S K) = ∑ j : Fin m, LocalizedModule.mk (c j • genK j) (1 : S)
      from map_sum (LocalizedModule.mkLinearMap S K) _ _, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submonoid.coe_mul, map_mul, map_mul, map_mul, hbJ j]
    have hsm : (LocalizedModule.mk (c j • genK j) (1 : S) : LocalizedModule S K) =
        (algebraMap A As (c j)) •
          (LocalizedModule.mk (genK j) (1 : S) : LocalizedModule S K) := by
      rw [show algebraMap A As (c j) = Localization.mk (c j) 1 from rfl,
        LocalizedModule.mk_smul_mk, one_mul]
    rw [hsm, map_smul, smul_eq_mul]
    ring
  obtain ⟨ψ, hψ⟩ := hliftA φ
  let ψS : LocalizedModule S (Fin r → A) →ₗ[As] As :=
    (IsLocalization.mk' As 1 sAll) •
      (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
        (Algebra.linearMap A As) As ψ)
  refine ⟨ψS, ?_⟩
  ext z
  refine LocalizedModule.induction_on (fun x s => ?_) z
  simp only [LinearMap.comp_apply, ψS, fS, LinearMap.smul_apply, smul_eq_mul]
  rw [localizedMap_mk S f x s]
  have hmapψ : (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
      (Algebra.linearMap A As) As ψ) (LocalizedModule.mk (f x) s) =
      IsLocalization.mk' As (ψ (f x)) s := by
    apply (IsLocalization.map_units As s).mul_left_cancel
    rw [IsLocalization.mk'_spec']
    have hsm : algebraMap A As (s : A) *
        (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
          (Algebra.linearMap A As) As ψ) (LocalizedModule.mk (f x) s) =
        (IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
          (Algebra.linearMap A As) As ψ) (LocalizedModule.mk (f x) 1) := by
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      rw [show algebraMap A As (s : A) = Localization.mk (s : A) 1 from rfl,
        LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
      exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [hsm]
    exact IsLocalizedModule.map_apply S (LocalizedModule.mkLinearMap S (Fin r → A))
      (Algebra.linearMap A As) ψ (f x)
  rw [LinearMap.smul_apply, smul_eq_mul, hmapψ, show ψ (f x) = φ x from congrArg (fun l => l x) hψ]
  apply (IsLocalization.map_units As (sAll * s)).mul_left_cancel
  have hΦs : algebraMap A As (s : A) * Φ (LocalizedModule.mk x s) =
      Φ (LocalizedModule.mk x 1) := by
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    rw [show algebraMap A As (s : A) = Localization.mk (s : A) 1 from rfl,
      LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def]⟩
  calc
    algebraMap A As ((sAll * s : S) : A) *
        (IsLocalization.mk' As 1 sAll * IsLocalization.mk' As (φ x) s)
        = (algebraMap A As (sAll : A) * IsLocalization.mk' As 1 sAll) *
          (algebraMap A As (s : A) * IsLocalization.mk' As (φ x) s) := by
          rw [Submonoid.coe_mul, map_mul]; ring
    _ = 1 * algebraMap A As (φ x) := by
          rw [IsLocalization.mk'_spec', map_one, IsLocalization.mk'_spec']
    _ = algebraMap A As (sAll : A) * Φ (LocalizedModule.mk x 1) := by rw [one_mul, hφ_eq x]
    _ = algebraMap A As (sAll : A) * (algebraMap A As (s : A) * Φ (LocalizedModule.mk x s)) := by
          rw [hΦs]
    _ = algebraMap A As ((sAll * s : S) : A) * Φ (LocalizedModule.mk x s) := by
          simp only [sAll, Submonoid.coe_mul, map_mul]; ring

lemma ext_localized_step_core {A : Type} [CommRing A]
    (S : Submonoid A) (r k : ℕ) (K M : Type)
    [AddCommGroup K] [Module A K] [AddCommGroup M] [Module A M]
    (f : K →ₗ[A] (Fin r → A)) (g : (Fin r → A) →ₗ[A] M)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : LinearMap.range f = LinearMap.ker g)
    (hKS : Subsingleton (Abelian.Ext.{0} (of.{0} (Localization S) (LocalizedModule S K))
      (of.{0} (Localization S) (Localization S)) (k + 1))) :
    Subsingleton (Abelian.Ext.{0} (of.{0} (Localization S) (LocalizedModule S M))
      (of.{0} (Localization S) (Localization S)) (k + 2)) := by
  let fS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S K)
    (LocalizedModule.mkLinearMap S (Fin r → A)) (Localization S) f
  let gS := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S (Fin r → A))
    (LocalizedModule.mkLinearMap S M) (Localization S) g
  have hfS_inj : Function.Injective fS := localizedMap_inj S f hf
  have hgS_surj : Function.Surjective gS := localizedMap_surj S g hg
  have hkerS : LinearMap.range fS = LinearMap.ker gS := localizedMap_range_eq_ker S f g hker
  let SAs := mkSES fS gS (by
    ext z
    have hz : fS z ∈ LinearMap.ker gS := by rw [← hkerS]; exact ⟨z, rfl⟩
    exact hz)
  have hSAs : SAs.ShortExact := mkSES_shortExact fS gS hfS_inj hgS_surj hkerS
  haveI : Projective SAs.X₂ :=
    ModuleCat.projective_of_free ((Pi.basisFun (Localization S) (Fin r)).map
      (localizedFinFreeEquiv S r).symm)
  exact (ext_dimShift_succ_subsingleton hSAs (of.{0} (Localization S) (Localization S))
    (k + 1) (Nat.succ_pos k)).mpr hKS

lemma ext_localized_vanish {A : Type} [CommRing A] [IsNoetherianRing A]
    (S : Submonoid A) :
    ∀ (k : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      Subsingleton (Abelian.Ext.{0} (of.{0} A M) (of.{0} A A) (k + 1)) →
      Subsingleton (Abelian.Ext.{0} (of.{0} (Localization S) (LocalizedModule S M))
        (of.{0} (Localization S) (Localization S)) (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro M _ _ _ hM
    obtain ⟨r, u, hu⟩ := Module.Finite.exists_fin (R := A) (M := M)
    let g : (Fin r → A) →ₗ[A] M := Fintype.linearCombination A u
    have hg : Function.Surjective g := by
      intro m
      have hm : m ∈ Submodule.span A (Set.range u) := hu ▸ trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      rcases hm with ⟨c, rfl⟩
      exact ⟨c, by simp [g, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
    let K := LinearMap.ker g
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    exact ext1_localized_vanish_core S r K M K.subtype g Subtype.val_injective hg (by simp [K]) hM
  | succ k ih =>
    intro M _ _ _ hM
    obtain ⟨r, u, hu⟩ := Module.Finite.exists_fin (R := A) (M := M)
    let g : (Fin r → A) →ₗ[A] M := Fintype.linearCombination A u
    have hg : Function.Surjective g := by
      intro m
      have hm : m ∈ Submodule.span A (Set.range u) := hu ▸ trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      rcases hm with ⟨c, rfl⟩
      exact ⟨c, by simp [g, Fintype.linearCombination_apply, Finsupp.sum_fintype]⟩
    let K := LinearMap.ker g
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let SA := mkSES K.subtype g (by ext x; exact x.2)
    have hSA : SA.ShortExact := mkSES_shortExact K.subtype g Subtype.val_injective hg (by simp [K])
    haveI : Projective SA.X₂ := ModuleCat.projective_of_free (Pi.basisFun A (Fin r))
    have hK : Subsingleton (Abelian.Ext.{0} (of.{0} A K) (of.{0} A A) (k + 1)) :=
      (ext_dimShift_succ_subsingleton hSA (of.{0} A A) (k + 1) (Nat.succ_pos k)).mp hM
    have hKS := ih K hK
    exact ext_localized_step_core S r k K M K.subtype g Subtype.val_injective hg (by simp [K]) hKS

lemma gorensteinLocal_localization {A : Type} [CommRing A] [IsGorensteinLocalRing A]
    (q : Ideal A) [q.IsPrime] :
    IsGorensteinLocalRing (Localization.AtPrime q) := by
  let Aq := Localization.AtPrime q
  haveI : IsNoetherianRing Aq := IsLocalization.isNoetherianRing q.primeCompl Aq inferInstance
  obtain ⟨n, hn1, hvanish⟩ := gorensteinLocal_ext_fg_vanish (A := A)
  have hresEquiv : LocalizedModule q.primeCompl (A ⧸ q) ≃ₗ[Aq] ResidueField Aq := by
    let f0 : A →ₗ[A] ResidueField Aq :=
      { toFun := fun a => IsLocalRing.residue Aq (algebraMap A Aq a)
        map_add' := fun a b => by simp
        map_smul' := fun r a => by
          simp only [smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
            IsScalarTower.algebraMap_apply A Aq (ResidueField Aq)]
          rfl }
    let f : (A ⧸ q) →ₗ[A] ResidueField Aq :=
      Submodule.liftQ q f0 (by
        intro a ha
        rw [LinearMap.mem_ker]
        change IsLocalRing.residue Aq (algebraMap A Aq a) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Aq q a).mpr ha)
    have hunit : ∀ s : q.primeCompl, IsUnit ((algebraMap A (Module.End A (ResidueField Aq))) (s : A)) := fun s => by
      rw [Module.End.isUnit_iff]
      have hs_unit : IsUnit (IsLocalRing.residue Aq (algebraMap A Aq (s : A))) :=
        (IsLocalization.map_units Aq s).map (IsLocalRing.residue Aq)
      constructor
      · intro x y hxy
        simp only [Module.algebraMap_end_apply, Algebra.smul_def] at hxy
        exact hs_unit.mul_left_cancel hxy
      · intro y
        obtain ⟨u, hu⟩ := hs_unit.exists_right_inv
        refine ⟨u * y, ?_⟩
        simp only [Module.algebraMap_end_apply, Algebra.smul_def]
        change IsLocalRing.residue Aq (algebraMap A Aq (s : A)) * (u * y) = y
        rw [← mul_assoc, hu, one_mul]
    let fwd : LocalizedModule q.primeCompl (A ⧸ q) →ₗ[Aq] ResidueField Aq :=
      (IsLocalizedModule.lift q.primeCompl (LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) f hunit)
        |>.extendScalarsOfIsLocalization q.primeCompl Aq
    let g0 : Aq →ₗ[Aq] LocalizedModule q.primeCompl (A ⧸ q) :=
      LinearMap.toSpanSingleton Aq _ (LocalizedModule.mk (Ideal.Quotient.mk q 1) 1)
    have hg0_ker : IsLocalRing.maximalIdeal Aq ≤ LinearMap.ker g0 := by
      intro z hz
      rw [LinearMap.mem_ker]
      obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      have haq : a ∈ q := by
        have h1 : algebraMap A Aq a = algebraMap A Aq (s : A) * IsLocalization.mk' Aq a s :=
          (IsLocalization.mk'_spec' Aq a s).symm
        have hmem : algebraMap A Aq a ∈ IsLocalRing.maximalIdeal Aq :=
          h1 ▸ Ideal.mul_mem_left _ _ hz
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Aq q a).mp hmem
      rw [LinearMap.toSpanSingleton_apply, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
      have ha0 : a • Ideal.Quotient.mk q 1 = 0 := by
        change Ideal.Quotient.mk q (a * 1) = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact haq
      rw [ha0, LocalizedModule.zero_mk]
    let bwd : ResidueField Aq →ₗ[Aq] LocalizedModule q.primeCompl (A ⧸ q) :=
      Submodule.liftQ (IsLocalRing.maximalIdeal Aq) g0 hg0_ker
    refine LinearEquiv.ofLinear fwd bwd ?_ ?_
    · ext z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl w
      change fwd (bwd (IsLocalRing.residue Aq (IsLocalization.mk' Aq a s))) =
        IsLocalRing.residue Aq (IsLocalization.mk' Aq a s)
      have hb : bwd (IsLocalRing.residue Aq (IsLocalization.mk' Aq a s)) =
          (IsLocalization.mk' Aq a s) • LocalizedModule.mk (Ideal.Quotient.mk q 1) 1 := rfl
      rw [hb, map_smul]
      have hf1 : fwd (LocalizedModule.mk (Ideal.Quotient.mk q 1) 1) = 1 := by
        have h := IsLocalizedModule.lift_apply q.primeCompl
          (LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) f hunit (Ideal.Quotient.mk q 1)
        change (IsLocalizedModule.lift q.primeCompl
          (LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) f hunit)
          ((LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) (Ideal.Quotient.mk q 1)) = 1
        rw [h]
        change IsLocalRing.residue Aq (algebraMap A Aq 1) = 1
        rw [map_one, map_one]
      rw [hf1, Algebra.smul_def, mul_one]; rfl
    · ext x
      refine LocalizedModule.induction_on (fun y s => ?_) x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hfw : fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) s) =
          IsLocalRing.residue Aq (IsLocalization.mk' Aq a s) := by
        have hs_unit : IsUnit (IsLocalRing.residue Aq (algebraMap A Aq (s : A))) :=
          (IsLocalization.map_units Aq s).map (IsLocalRing.residue Aq)
        apply hs_unit.mul_left_cancel
        rw [← map_mul, IsLocalization.mk'_spec']
        have hsm : IsLocalRing.residue Aq (algebraMap A Aq (s : A)) *
            fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) s) =
            fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) 1) := by
          have : (algebraMap A Aq (s : A)) • fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) s) =
              fwd (LocalizedModule.mk (Ideal.Quotient.mk q a) 1) := by
            rw [← map_smul]
            congr 1
            rw [show algebraMap A Aq (s : A) = Localization.mk (s : A) 1 from rfl,
              LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
            exact ⟨1, by simp [Submonoid.smul_def]⟩
          exact this
        rw [hsm]
        exact IsLocalizedModule.lift_apply q.primeCompl
          (LocalizedModule.mkLinearMap q.primeCompl (A ⧸ q)) f hunit (Ideal.Quotient.mk q a)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hfw]
      change g0 (IsLocalization.mk' Aq a s) = _
      rw [LinearMap.toSpanSingleton_apply, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
      have ha1 : a • Ideal.Quotient.mk q 1 = Ideal.Quotient.mk q a := by
        change Ideal.Quotient.mk q (a * 1) = Ideal.Quotient.mk q a; rw [mul_one]
      rw [ha1, mul_one]
  refine ⟨n, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have h1 := hvanish (A ⧸ q) (k + 1) hi
  have h2 := ext_localized_vanish q.primeCompl k (A ⧸ q) h1
  exact ext_subsingleton_of_iso_left hresEquiv (of.{0} Aq Aq) (k + 1) h2

/-! ### Module 4: RingEquiv transport, Rees's Lemma, Frobenius duality, and polynomial ring over local Gorenstein -/

lemma ext_vanish_of_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    ∀ (k : ℕ) (MA MB : Type) [AddCommGroup MA] [Module A MA] [AddCommGroup MB] [Module B MB]
      (φ : MA ≃+ MB) (_hφ : ∀ (a : A) (x : MA), φ (a • x) = e a • φ x),
      Subsingleton (Abelian.Ext.{0} (of.{0} A MA) (of.{0} A A) (k + 1)) →
      Subsingleton (Abelian.Ext.{0} (of.{0} B MB) (of.{0} B B) (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro MA MB _ _ _ _ φ hφ hMA
    let gB : (MB →₀ B) →ₗ[B] MB := Finsupp.linearCombination B id
    have hgB : Function.Surjective gB := fun y =>
      ⟨Finsupp.single y 1, by simp [gB]⟩
    let gA : (MB →₀ A) →ₗ[A] MA := Finsupp.linearCombination A (fun y => φ.symm y)
    have hgA : Function.Surjective gA := fun x =>
      ⟨Finsupp.single (φ x) 1, by simp [gA]⟩
    let KB := LinearMap.ker gB
    let KA := LinearMap.ker gA
    let eF : (MB →₀ A) ≃+ (MB →₀ B) :=
      { toFun := fun c => c.mapRange e (map_zero e)
        invFun := fun c => c.mapRange e.symm (map_zero e.symm)
        left_inv := fun c => by ext y; simp
        right_inv := fun c => by ext y; simp
        map_add' := fun c₁ c₂ => by ext y; simp }
    have heF_smul : ∀ (a : A) (c : MB →₀ A), eF (a • c) = e a • eF c := fun a c => by
      ext y; simp [eF]
    have hcomm : ∀ c : MB →₀ A, gB (eF c) = φ (gA c) := fun c => by
      induction c using Finsupp.induction_linear with
      | zero => simp [eF]
      | add c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | single y a =>
        have h1 : eF (Finsupp.single y a) = Finsupp.single y (e a) := by
          ext z; by_cases hz : z = y <;> simp [eF, hz]
        rw [h1]
        simp [gB, gA, hφ]
    haveI : Projective (of.{0} A (MB →₀ A)) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis MB A (MB →₀ A))
    haveI : Projective (of.{0} B (MB →₀ B)) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis MB B (MB →₀ B))
    have hliftA := (ext1_subsingleton_iff (Y := A) KA.subtype gA Subtype.val_injective hgA
      (by simp [KA])).mp hMA
    rw [ext1_subsingleton_iff (Y := B) KB.subtype gB Subtype.val_injective hgB (by simp [KB])]
    intro ψB
    let φK : KA →ₗ[A] A :=
      { toFun := fun x => e.symm (ψB ⟨eF x.1, by
          rw [LinearMap.mem_ker, hcomm, x.2, map_zero]⟩)
        map_add' := fun x₁ x₂ => by
          have hadd : (⟨eF (x₁.1 + x₂.1), by rw [LinearMap.mem_ker, hcomm, map_add, x₁.2, x₂.2, add_zero, map_zero]⟩ : KB) =
              ⟨eF x₁.1, by rw [LinearMap.mem_ker, hcomm, x₁.2, map_zero]⟩ +
              ⟨eF x₂.1, by rw [LinearMap.mem_ker, hcomm, x₂.2, map_zero]⟩ :=
            Subtype.ext (map_add eF x₁.1 x₂.1)
          change e.symm (ψB ⟨eF (x₁.1 + x₂.1), _⟩) = e.symm (ψB _) + e.symm (ψB _)
          rw [hadd, map_add, map_add]
        map_smul' := fun r x => by
          have h1 : (⟨eF (r • x.1), by rw [LinearMap.mem_ker, hcomm, map_smul, x.2, smul_zero, map_zero]⟩ : KB) =
              e r • ⟨eF x.1, by rw [LinearMap.mem_ker, hcomm, x.2, map_zero]⟩ :=
            Subtype.ext (heF_smul r x.1)
          change e.symm (ψB ⟨eF (r • x.1), _⟩) = r * e.symm (ψB ⟨eF x.1, _⟩)
          rw [h1, map_smul, smul_eq_mul, map_mul, e.symm_apply_apply] }
    obtain ⟨ΨA, hΨA⟩ := hliftA φK
    let ΨB : (MB →₀ B) →ₗ[B] B :=
      { toFun := fun c => e (ΨA (eF.symm c))
        map_add' := fun c₁ c₂ => by simp [map_add]
        map_smul' := fun b c => by
          have h1 : eF.symm (b • c) = e.symm b • eF.symm c := by
            apply eF.injective
            rw [eF.apply_symm_apply, heF_smul, eF.apply_symm_apply, e.apply_symm_apply]
          simp only [h1, map_smul, smul_eq_mul, map_mul, e.apply_symm_apply, RingHom.id_apply] }
    refine ⟨ΨB, ?_⟩
    ext ⟨c, hc⟩
    have hcA : eF.symm c ∈ KA := by
      rw [LinearMap.mem_ker]
      apply φ.injective
      rw [← hcomm, eF.apply_symm_apply, hc, map_zero]
    have hval := congrArg (fun l => l ⟨eF.symm c, hcA⟩) hΨA
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hval ⊢
    change e (ΨA (eF.symm c)) = ψB ⟨c, hc⟩
    rw [hval]
    have hsub : (⟨eF (eF.symm c), by rw [LinearMap.mem_ker, hcomm, hcA, map_zero]⟩ : KB) = ⟨c, hc⟩ :=
      Subtype.ext (eF.apply_symm_apply c)
    change e (e.symm (ψB ⟨eF (eF.symm c), _⟩)) = ψB ⟨c, hc⟩
    rw [hsub, e.apply_symm_apply]
  | succ k ih =>
    intro MA MB _ _ _ _ φ hφ hMA
    let gB : (MB →₀ B) →ₗ[B] MB := Finsupp.linearCombination B id
    have hgB : Function.Surjective gB := fun y => ⟨Finsupp.single y 1, by simp [gB]⟩
    let gA : (MB →₀ A) →ₗ[A] MA := Finsupp.linearCombination A (fun y => φ.symm y)
    have hgA : Function.Surjective gA := fun x => ⟨Finsupp.single (φ x) 1, by simp [gA]⟩
    let KB := LinearMap.ker gB
    let KA := LinearMap.ker gA
    let eF : (MB →₀ A) ≃+ (MB →₀ B) :=
      { toFun := fun c => c.mapRange e (map_zero e)
        invFun := fun c => c.mapRange e.symm (map_zero e.symm)
        left_inv := fun c => by ext y; simp
        right_inv := fun c => by ext y; simp
        map_add' := fun c₁ c₂ => by ext y; simp }
    have heF_smul : ∀ (a : A) (c : MB →₀ A), eF (a • c) = e a • eF c := fun a c => by
      ext y; simp [eF]
    have hcomm : ∀ c : MB →₀ A, gB (eF c) = φ (gA c) := fun c => by
      induction c using Finsupp.induction_linear with
      | zero => simp [eF]
      | add c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | single y a =>
        have h1 : eF (Finsupp.single y a) = Finsupp.single y (e a) := by
          ext z; by_cases hz : z = y <;> simp [eF, hz]
        rw [h1]; simp [gB, gA, hφ]
    let eK : KA ≃+ KB :=
      { toFun := fun x => ⟨eF x.1, by rw [LinearMap.mem_ker, hcomm, x.2, map_zero]⟩
        invFun := fun y => ⟨eF.symm y.1, by
          rw [LinearMap.mem_ker]; apply φ.injective
          rw [← hcomm, eF.apply_symm_apply, y.2, map_zero]⟩
        left_inv := fun x => Subtype.ext (eF.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eF.apply_symm_apply y.1)
        map_add' := fun x₁ x₂ => Subtype.ext (map_add eF x₁.1 x₂.1) }
    have heK_smul : ∀ (a : A) (x : KA), eK (a • x) = e a • eK x := fun a x =>
      Subtype.ext (heF_smul a x.1)
    let SA := mkSES KA.subtype gA (by ext x; exact x.2)
    have hSA : SA.ShortExact := mkSES_shortExact KA.subtype gA Subtype.val_injective hgA (by simp [KA])
    haveI : Projective SA.X₂ :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis MB A (MB →₀ A))
    have hKA := (ext_dimShift_succ_subsingleton hSA (of.{0} A A) (k + 1) (Nat.succ_pos k)).mp hMA
    have hKB := ih KA KB eK heK_smul hKA
    let SB := mkSES KB.subtype gB (by ext x; exact x.2)
    have hSB : SB.ShortExact := mkSES_shortExact KB.subtype gB Subtype.val_injective hgB (by simp [KB])
    haveI : Projective SB.X₂ :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis MB B (MB →₀ B))
    exact (ext_dimShift_succ_subsingleton hSB (of.{0} B B) (k + 1) (Nat.succ_pos k)).mpr hKB

lemma isGorensteinLocalRing_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    [IsGorensteinLocalRing A] (e : A ≃+* B) : IsGorensteinLocalRing B := by
  haveI : Nontrivial B := ⟨⟨e 0, e 1, fun h => zero_ne_one (e.injective h)⟩⟩
  haveI : IsLocalRing B := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun b => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e.symm b) with h | h
    · left; simpa using h.map e.toRingHom
    · right; simpa [map_sub, map_one] using h.map e.toRingHom
  haveI : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  have hm_map : ∀ a : A, a ∈ IsLocalRing.maximalIdeal A ↔ e a ∈ IsLocalRing.maximalIdeal B := by
    intro a
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    constructor <;> intro h hu
    · exact h (by simpa using hu.map e.symm.toRingHom)
    · exact h (hu.map e.toRingHom)
  let fwdR : ResidueField A →+* ResidueField B :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal A)
      ((IsLocalRing.residue B).comp e.toRingHom) (fun a ha => by
        change IsLocalRing.residue B (e a) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (hm_map a).mp ha)
  let bwdR : ResidueField B →+* ResidueField A :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal B)
      ((IsLocalRing.residue A).comp e.symm.toRingHom) (fun b hb => by
        change IsLocalRing.residue A (e.symm b) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (hm_map (e.symm b)).mpr (by simpa using hb))
  let φ : ResidueField A ≃+ ResidueField B :=
    { toFun := fwdR
      invFun := bwdR
      left_inv := fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change bwdR (IsLocalRing.residue B (e a)) = IsLocalRing.residue A a
        change IsLocalRing.residue A (e.symm (e a)) = IsLocalRing.residue A a
        simp
      right_inv := fun y => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change fwdR (IsLocalRing.residue A (e.symm b)) = IsLocalRing.residue B b
        change IsLocalRing.residue B (e (e.symm b)) = IsLocalRing.residue B b
        simp
      map_add' := map_add fwdR }
  have hφ_smul : ∀ (r : A) (x : ResidueField A), φ (r • x) = e r • φ x := fun r x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change fwdR (IsLocalRing.residue A (r * a)) =
      IsLocalRing.residue B (e r) * fwdR (IsLocalRing.residue A a)
    change IsLocalRing.residue B (e (r * a)) =
      IsLocalRing.residue B (e r) * IsLocalRing.residue B (e a)
    rw [map_mul, map_mul]
  obtain ⟨n, hn⟩ := IsGorensteinLocalRing.injDim_le_infity (R := A)
  refine ⟨max n 1, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact ext_vanish_of_ringEquiv e k (ResidueField A) (ResidueField B) φ hφ_smul
    (hn (k + 1) (by omega))

lemma ext_free_quot_vanish {B C : Type} [CommRing B] [CommRing C] [Algebra B C]
    (fB : B) (hf : ∀ b : B, fB * b = 0 → b = 0)
    (hsurj : Function.Surjective (algebraMap B C))
    (hker_alg : RingHom.ker (algebraMap B C) = Ideal.span {fB}) (ι : Type) :
    ∀ j : ℕ, 2 ≤ j →
      Subsingleton (Abelian.Ext.{0} (of.{0} B (ι →₀ C)) (of.{0} B B) j) := by
  intro j hj
  let μ : (ι →₀ B) →ₗ[B] (ι →₀ B) := fB • LinearMap.id
  let π : (ι →₀ B) →ₗ[B] (ι →₀ C) :=
    { toFun := fun c => c.mapRange (algebraMap B C) (map_zero _)
      map_add' := fun c₁ c₂ => by ext i; simp [map_add]
      map_smul' := fun r c => by
        ext i
        change algebraMap B C (r * c i) = r • algebraMap B C (c i)
        rw [Algebra.smul_def, map_mul] }
  have hμ_inj : Function.Injective μ := by
    intro c₁ c₂ h
    ext i
    have hi : fB * (c₁ i - c₂ i) = 0 := by
      have := congrArg (fun (z : ι →₀ B) => z i) h
      simp only [μ, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul] at this
      rw [mul_sub, this, sub_self]
    exact sub_eq_zero.mp (hf _ hi)
  have hπ_surj : Function.Surjective π := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add y₁ y₂ h₁ h₂ =>
      rcases h₁ with ⟨x₁, rfl⟩; rcases h₂ with ⟨x₂, rfl⟩
      exact ⟨x₁ + x₂, map_add π x₁ x₂⟩
    | single i c =>
      obtain ⟨b, rfl⟩ := hsurj c
      refine ⟨Finsupp.single i b, ?_⟩
      ext z; by_cases hz : z = i <;> simp [π, hz]
  have hker : LinearMap.range μ = LinearMap.ker π := by
    ext c
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨d, rfl⟩
      ext i
      change algebraMap B C (fB * d i) = 0
      have hmem : fB * d i ∈ RingHom.ker (algebraMap B C) := by
        rw [hker_alg]; exact Ideal.mul_mem_right (d i) _ (Ideal.subset_span (Set.mem_singleton fB))
      exact hmem
    · intro hc
      have hdiv : ∀ i : ι, ∃ b : B, fB * b = c i := fun i => by
        have hi : c i ∈ RingHom.ker (algebraMap B C) := by
          change algebraMap B C (c i) = 0
          exact congrArg (fun (z : ι →₀ C) => z i) hc
        rw [hker_alg, Ideal.mem_span_singleton] at hi
        rcases hi with ⟨b, hb⟩
        exact ⟨b, hb.symm⟩
      classical
      let d : ι →₀ B :=
        { support := c.support
          toFun := fun i => if h : c i = 0 then 0 else Classical.choose (hdiv i)
          mem_support_toFun := fun i => by
            constructor
            · intro hi h0
              have hci : c i ≠ 0 := Finsupp.mem_support_iff.mp hi
              rw [dif_neg hci] at h0
              have hspec := Classical.choose_spec (hdiv i)
              rw [h0, mul_zero] at hspec
              exact hci hspec.symm
            · intro hne
              exact Decidable.byContradiction fun hi =>
                hne (dif_pos (Finsupp.not_mem_support_iff.mp hi)) }
      refine ⟨d, ?_⟩
      ext i
      change fB * d i = c i
      dsimp only [d, Finsupp.coe_mk]
      split_ifs with hci
      · rw [mul_zero, hci]
      · exact Classical.choose_spec (hdiv i)
  let S := mkSES μ π (by
    apply LinearMap.ext; intro c
    have : μ c ∈ LinearMap.ker π := by rw [← hker]; exact ⟨c, rfl⟩
    exact this)
  have hS : S.ShortExact := mkSES_shortExact μ π hμ_inj hπ_surj hker
  haveI : Projective S.X₁ :=
    ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis ι B (ι →₀ B))
  haveI : Projective S.X₂ :=
    ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis ι B (ι →₀ B))
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : Abelian.Ext.{0} S.X₃ (of.{0} B B) (m + 2), z = 0 := fun z => by
    have hproj2 : (Abelian.Ext.mk₀ S.g).comp z (zero_add (m + 2)) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨w, hw⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS (of.{0} B B) z hproj2
      (show 1 + (m + 1) = m + 2 by omega)
    have hw0 : w = 0 := Abelian.Ext.eq_zero_of_projective w
    rw [← hw, hw0, Abelian.Ext.comp_zero]
  rw [hz x, hz y]

lemma rees_ext_vanish {B C : Type} [CommRing B] [CommRing C] [Algebra B C]
    (fB : B) (hf : ∀ b : B, fB * b = 0 → b = 0)
    (hsurj : Function.Surjective (algebraMap B C))
    (hker_alg : RingHom.ker (algebraMap B C) = Ideal.span {fB}) :
    ∀ (k : ℕ) (N : Type) [AddCommGroup N] [Module C N] [Module B N] [IsScalarTower B C N],
      Subsingleton (Abelian.Ext.{0} (of.{0} C N) (of.{0} C C) (k + 1)) →
      Subsingleton (Abelian.Ext.{0} (of.{0} B N) (of.{0} B B) (k + 2)) := by
  intro k
  let μB : B →ₗ[B] B := fB • LinearMap.id
  let πB : B →ₗ[B] C := Algebra.linearMap B C
  have hμB_inj : Function.Injective μB := fun a b h => by
    have : fB * (a - b) = 0 := by
      have h' : fB * a = fB * b := h
      rw [mul_sub, h', sub_self]
    exact sub_eq_zero.mp (hf _ this)
  have hπB_surj : Function.Surjective πB := hsurj
  have hkerB : LinearMap.range μB = LinearMap.ker πB := by
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      have hmem : fB * x ∈ RingHom.ker (algebraMap B C) := by
        rw [hker_alg]; exact Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_singleton fB))
      exact hmem
    · intro hb
      have hmem : b ∈ RingHom.ker (algebraMap B C) := hb
      rw [hker_alg, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
  let SB := mkSES μB πB (by
    apply LinearMap.ext; intro b
    have : μB b ∈ LinearMap.ker πB := by rw [← hkerB]; exact ⟨b, rfl⟩
    exact this)
  have hSB : SB.ShortExact := mkSES_shortExact μB πB hμB_inj hπB_surj hkerB
  have hfB_zero : algebraMap B C fB = 0 := by
    have : fB ∈ RingHom.ker (algebraMap B C) := by
      rw [hker_alg]; exact Ideal.subset_span (Set.mem_singleton fB)
    exact this
  have hd_surj : ∀ (M : Type) [AddCommGroup M] [Module C M] [Module B M] [IsScalarTower B C M]
      (e : Abelian.Ext.{0} (of.{0} B M) (of.{0} B B) 1),
      ∃ φ : M →ₗ[B] C,
        (Abelian.Ext.mk₀ (ofHom (R := B) φ)).comp hSB.extClass (zero_add 1) = e := by
    intro M _ _ _ _ e
    have hcomp0 : e.comp (Abelian.Ext.mk₀ SB.f) (add_zero 1) = 0 := by
      have hcomm := ext_smul_comm fB (of.{0} B M) (of.{0} B B) 1 e
      have hLHS : e.comp (Abelian.Ext.mk₀ SB.f) (add_zero 1) =
          e.comp (Abelian.Ext.mk₀ (ofHom (fB • (LinearMap.id : B →ₗ[B] B)))) (add_zero 1) := rfl
      rw [hLHS, ← hcomm]
      have hμM : fB • (LinearMap.id : M →ₗ[B] M) = 0 := by
        ext x
        simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply]
        rw [← algebraMap_smul C fB x, hfB_zero, zero_smul]
      rw [hμM]
      have h0 : ofHom (R := B) (0 : M →ₗ[B] M) = 0 := rfl
      rw [h0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
    obtain ⟨α, hα⟩ := Abelian.Ext.covariant_sequence_exact₁ (of.{0} B M) hSB e hcomp0 (zero_add 1)
    obtain ⟨fhom, rfl⟩ := (Abelian.Ext.mk₀_bijective (of.{0} B M) (of.{0} B C)).surjective α
    exact ⟨fhom.hom, hα⟩
  induction k with
  | zero =>
    intro N _ _ _ _ hN
    let F := N →₀ C
    let gC : F →ₗ[C] N := Finsupp.linearCombination C id
    have hgC : Function.Surjective gC := fun x =>
      ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    let K := LinearMap.ker gC
    haveI : Projective (of.{0} C F) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis N C F)
    have hliftC := (ext1_subsingleton_iff (Y := C) K.subtype gC Subtype.val_injective hgC
      (by ext y; simp [K])).mp hN
    let fB' : K →ₗ[B] F :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let gB' : F →ₗ[B] N := gC.restrictScalars B
    let SN := mkSES fB' gB' (by ext x; exact x.2)
    have hSN : SN.ShortExact := mkSES_shortExact fB' gB' Subtype.val_injective hgC (by
      ext y; simp [fB', gB', K])
    have hF2 : Subsingleton (Abelian.Ext.{0} (of.{0} B F) (of.{0} B B) 2) :=
      ext_free_quot_vanish fB hf hsurj hker_alg N 2 le_rfl
    refine ⟨fun x y => ?_⟩
    have hz : ∀ z : Abelian.Ext.{0} (of.{0} B N) (of.{0} B B) 2, z = 0 := fun z => by
      have hg0 : (Abelian.Ext.mk₀ SN.g).comp z (zero_add 2) = 0 :=
        hF2.elim _ _
      obtain ⟨e, he⟩ := Abelian.Ext.contravariant_sequence_exact₃ hSN (of.{0} B B) z hg0
        (show 1 + 1 = 2 from rfl)
      obtain ⟨φB, hφB⟩ := hd_surj K e
      let φC : K →ₗ[C] C :=
        { toFun := φB
          map_add' := map_add φB
          map_smul' := fun c x => by
            obtain ⟨b, rfl⟩ := hsurj c
            rw [RingHom.id_apply, algebraMap_smul, algebraMap_smul, map_smul] }
      obtain ⟨ψC, hψC⟩ := hliftC φC
      let ψB : F →ₗ[B] C := ψC.restrictScalars B
      have hψf : ψB.comp fB' = φB := by
        ext x; exact congrArg (fun l => l x) hψC
      let e' : Abelian.Ext.{0} (of.{0} B F) (of.{0} B B) 1 :=
        (Abelian.Ext.mk₀ (ofHom (R := B) ψB)).comp hSB.extClass (zero_add 1)
      have he_eq : (Abelian.Ext.mk₀ SN.f).comp e' (zero_add 1) = e := by
        rw [← hφB]
        dsimp only [e']
        rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ SN.f) (Abelian.Ext.mk₀ (ofHom (R := B) ψB))
          hSB.extClass (zero_add 0) (zero_add 1) (zero_add 1)]
        have hcomp : (Abelian.Ext.mk₀ SN.f).comp (Abelian.Ext.mk₀ (ofHom (R := B) ψB)) (zero_add 0) =
            Abelian.Ext.mk₀ (ofHom (R := B) φB) := by
          rw [Abelian.Ext.mk₀_comp_mk₀]
          congr 1
          exact ModuleCat.hom_ext hψf
        rw [hcomp]
      rw [← he, ← he_eq]
      exact hSN.extClass_comp_assoc e'
    rw [hz x, hz y]
  | succ k ih =>
    intro N _ _ _ _ hN
    let F := N →₀ C
    let gC : F →ₗ[C] N := Finsupp.linearCombination C id
    have hgC : Function.Surjective gC := fun x =>
      ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    let K := LinearMap.ker gC
    let SC := mkSES K.subtype gC (by ext x; exact x.2)
    have hSC : SC.ShortExact := mkSES_shortExact K.subtype gC Subtype.val_injective hgC (by ext y; simp [K])
    haveI : Projective SC.X₂ :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis N C F)
    have hKC := (ext_dimShift_succ_subsingleton hSC (of.{0} C C) (k + 1) (Nat.succ_pos k)).mp hN
    have hKB : Subsingleton (Abelian.Ext.{0} (of.{0} B K) (of.{0} B B) (k + 2)) := ih K hKC
    let fB' : K →ₗ[B] F :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let gB' : F →ₗ[B] N := gC.restrictScalars B
    let SN := mkSES fB' gB' (by ext x; exact x.2)
    have hSN : SN.ShortExact := mkSES_shortExact fB' gB' Subtype.val_injective hgC (by
      ext y; simp [fB', gB', K])
    have hF3 : Subsingleton (Abelian.Ext.{0} (of.{0} B F) (of.{0} B B) (k + 3)) :=
      ext_free_quot_vanish fB hf hsurj hker_alg N (k + 3) (by omega)
    refine ⟨fun x y => ?_⟩
    have hz : ∀ z : Abelian.Ext.{0} (of.{0} B N) (of.{0} B B) (k + 3), z = 0 := fun z => by
      have hg0 : (Abelian.Ext.mk₀ SN.g).comp z (zero_add (k + 3)) = 0 := hF3.elim _ _
      obtain ⟨w, hw⟩ := Abelian.Ext.contravariant_sequence_exact₃ hSN (of.{0} B B) z hg0
        (show 1 + (k + 2) = k + 3 by omega)
      have hw0 : w = 0 := hKB.elim w 0
      rw [← hw, hw0, Abelian.Ext.comp_zero]
    rw [hz x, hz y]

end B65
end

section
open IsLocalRing ModuleCat CategoryTheory
namespace B71
open IsLocalRing ModuleCat CategoryTheory Abelian DerivedCategory
/-! ### Module 1: Ext & Depth machinery -/

section ExtDepth

variable {R : Type} [CommRing R]

lemma smul_id_natural_cochain (r : R)
    {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) :
    (r • 𝟙 K) ≫ f = f ≫ (r • 𝟙 L) := by
  ext n x
  change f.f n (r • x) = r • f.f n x
  exact map_smul (f.f n).hom r x

lemma ext_comp_smul_eq_smul_comp (r : R)
    {X Y : ModuleCat.{0} R} {n : ℕ} (α : Abelian.Ext.{0} X Y n) :
    α.comp (Abelian.Ext.mk₀ (r • 𝟙 Y)) (add_zero n) =
      (Abelian.Ext.mk₀ (r • 𝟙 X)).comp α (zero_add n) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  apply Abelian.Ext.ext
  rw [Abelian.Ext.comp_hom, Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, Abelian.Ext.mk₀_hom,
    ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
  let W := HomologicalComplex.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ)
  let τ : (Q : CochainComplex (ModuleCat.{0} R) ℤ ⥤ DerivedCategory (ModuleCat.{0} R)) ⟶ Q :=
    { app := fun K => Q.map (r • 𝟙 K)
      naturality := fun {K L} f => by
        rw [← Q.map_comp, ← Q.map_comp, smul_id_natural_cochain] }
  let η : (𝟭 (DerivedCategory (ModuleCat.{0} R))) ⟶ 𝟭 _ :=
    Localization.liftNatTrans Q W Q Q (𝟭 _) (𝟭 _) τ
  have hη : ∀ K, η.app (Q.obj K) = Q.map (r • 𝟙 K) := fun K => by
    simp [η, τ]
  have h_single : ∀ Z : ModuleCat.{0} R,
      (singleFunctor (ModuleCat.{0} R) 0).map (r • 𝟙 Z) =
        η.app ((singleFunctor (ModuleCat.{0} R) 0).obj Z) := by
    intro Z
    let e := ((SingleFunctors.evaluation _ _ 0).mapIso (singleFunctorsPostcompQIso (ModuleCat.{0} R))).app Z
    have hnat : η.app ((singleFunctor (ModuleCat.{0} R) 0).obj Z) ≫ e.hom =
        e.hom ≫ η.app (Q.obj (((CochainComplex.singleFunctors (ModuleCat.{0} R)).functor 0).obj Z)) :=
      (η.naturality e.hom).symm
    have h1 : (singleFunctor (ModuleCat.{0} R) 0).map (r • 𝟙 Z) ≫ e.hom =
        e.hom ≫ Q.map (((CochainComplex.singleFunctors (ModuleCat.{0} R)).functor 0).map (r • 𝟙 Z)) :=
      ((SingleFunctors.evaluation _ _ 0).mapIso (singleFunctorsPostcompQIso (ModuleCat.{0} R))).hom.naturality (r • 𝟙 Z)
    have h2 : ((CochainComplex.singleFunctors (ModuleCat.{0} R)).functor 0).map (r • 𝟙 Z) =
        r • 𝟙 (((CochainComplex.singleFunctors (ModuleCat.{0} R)).functor 0).obj Z) := by
      apply HomologicalComplex.hom_ext
      intro i
      by_cases hi : i = 0
      · subst hi
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp [CochainComplex.singleFunctors, HomologicalComplex.single]
      · apply Limits.IsZero.eq_of_src
        exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Z i hi
    rw [h2, ← hη] at h1
    rw [← cancel_mono e.hom]
    exact h1.trans hnat.symm
  have h_shift : ∀ (D : DerivedCategory (ModuleCat.{0} R)) (m : ℤ),
      (η.app D)⟦m⟧' = η.app (D⟦m⟧) := by
    intro D m
    have hEq : (whiskerRight η (shiftFunctor (DerivedCategory (ModuleCat.{0} R)) m)) =
        (whiskerLeft (shiftFunctor (DerivedCategory (ModuleCat.{0} R)) m) η) := by
      apply Localization.natTrans_ext Q W
      intro K
      dsimp
      rw [hη]
      have hcomm := (Q.commShiftIso m).hom.naturality (r • 𝟙 K)
      have hnat2 := η.naturality ((Q.commShiftIso m).hom.app K)
      dsimp at hcomm hnat2
      have hKshift : (r • 𝟙 K)⟦m⟧' = r • 𝟙 (K⟦m⟧) := by
        apply HomologicalComplex.hom_ext
        intro i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl
      rw [hKshift, ← hη (K⟦m⟧)] at hcomm
      rw [← cancel_epi ((Q.commShiftIso m).hom.app K)]
      exact hcomm.symm.trans hnat2.symm
    exact congr_arg (fun t => t.app D) hEq
  rw [h_single X, h_single Y, h_shift]
  exact η.naturality α.hom

lemma subsingleton_ext_of_retract {X A B : ModuleCat.{0} R} {n : ℕ}
    (i : A ⟶ B) (p : B ⟶ A) (hip : i ≫ p = 𝟙 A)
    [Subsingleton (Abelian.Ext.{0} X B n)] :
    Subsingleton (Abelian.Ext.{0} X A n) := by
  refine ⟨fun α β => ?_⟩
  have h0 : ∀ γ : Abelian.Ext.{0} X A n, γ = 0 := by
    intro γ
    have h1 : γ.comp (Abelian.Ext.mk₀ i) (add_zero n) = 0 := Subsingleton.elim _ _
    have h2 : (γ.comp (Abelian.Ext.mk₀ i) (add_zero n)).comp (Abelian.Ext.mk₀ p) (add_zero n) = γ := by
      rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hip,
        Abelian.Ext.comp_mk₀_id]
    rw [h1, Abelian.Ext.zero_comp] at h2
    exact h2.symm
  rw [h0 α, h0 β]

lemma le_moduleDepth_iff {N M : ModuleCat.{0} R} {k : ℕ} :
    (k : ℕ∞) ≤ moduleDepth N M ↔ ∀ i : ℕ, i < k → Subsingleton (Abelian.Ext.{0} N M i) := by
  constructor
  · intro hk i hi
    unfold moduleDepth at hk
    refine Classical.byContradiction fun hnot => ?_
    have hle : ∀ n ∈ {n : ℕ∞ | ∀ j : ℕ, (j : ℕ∞) < n → Subsingleton (Abelian.Ext.{0} N M j)},
        n ≤ (i : ℕ∞) := by
      intro n hn
      refine Classical.byContradiction fun hgt => ?_
      exact hnot (hn i (lt_of_not_ge hgt))
    have hsup : sSup {n : ℕ∞ | ∀ j : ℕ, (j : ℕ∞) < n → Subsingleton (Abelian.Ext.{0} N M j)} ≤ i :=
      sSup_le hle
    have hki : (k : ℕ∞) ≤ (i : ℕ∞) := hk.trans hsup
    exact Nat.not_lt.mpr (Nat.cast_le.mp hki) hi
  · intro h
    refine le_sSup ?_
    intro i hi
    exact h i (Nat.cast_lt.mp hi)

noncomputable abbrev mulShortComplex {M : Type} [AddCommGroup M] [Module R M] (x : R) :
    ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (x • (LinearMap.id : M →ₗ[R] M)))
    (ModuleCat.ofHom (Submodule.mkQ (Ideal.span {x} • (⊤ : Submodule R M))))
    (by
      apply ModuleCat.hom_ext
      ext m
      change Submodule.Quotient.mk (x • m) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) trivial)

lemma mem_span_singleton_smul_top {M : Type} [AddCommGroup M] [Module R M]
    (x : R) (m : M) :
    m ∈ Ideal.span {x} • (⊤ : Submodule R M) ↔ ∃ y : M, x • y = m := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr n _
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      exact ⟨c • n, by rw [smul_smul]⟩
    · rintro a b ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
      exact ⟨y₁ + y₂, by rw [smul_add]⟩
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) trivial

lemma mulShortComplex_shortExact {M : Type} [AddCommGroup M] [Module R M]
    {x : R} (hx : IsSMulRegular M x) :
    (mulShortComplex (M := M) x).ShortExact := by
  haveI : Mono (mulShortComplex (M := M) x).f := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    exact hx hab
  haveI : Epi (mulShortComplex (M := M) x).g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective _
  refine { exact := ?_ }
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  ext m
  dsimp [mulShortComplex]
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ModuleCat.hom_ofHom,
    LinearMap.smul_apply, LinearMap.id_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact (mem_span_singleton_smul_top x m).symm

lemma depth_quotient_ge_of_isSMulRegular [IsLocalRing R]
    {M : Type} [AddCommGroup M] [Module R M] {x : R} (hx : IsSMulRegular M x) {k : ℕ}
    (hk : ((k + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M)) :
    (k : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M)))) := by
  rw [IsLocalRing.depth, Ideal.depth, le_moduleDepth_iff] at hk ⊢
  intro i hi
  have hS := mulShortComplex_shortExact hx
  haveI : Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) (ModuleCat.of R M) i) :=
    hk i (Nat.lt_succ_of_lt hi)
  haveI : Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) (ModuleCat.of R M) (i + 1)) :=
    hk (i + 1) (Nat.succ_lt_succ hi)
  refine ⟨fun α β => ?_⟩
  have h0 : ∀ γ : Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
      (ModuleCat.of R (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M)))) i, γ = 0 := by
    intro γ
    have hδ : γ.comp hS.extClass rfl = 0 := Subsingleton.elim _ _
    obtain ⟨γ₂, hγ₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS γ rfl hδ
    have hγ₂0 : γ₂ = 0 := Subsingleton.elim _ _
    rw [← hγ₂, hγ₂0, Abelian.Ext.zero_comp]
  rw [h0 α, h0 β]

lemma subsingleton_ext_of_isSMulRegular_step [IsLocalRing R]
    {M : Type} [AddCommGroup M] [Module R M] {x : R}
    (hxm : x ∈ IsLocalRing.maximalIdeal R) (hx : IsSMulRegular M x) {k : ℕ}
    (hk : ∀ i : ℕ, i < k →
      Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
        (ModuleCat.of R (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M)))) i)) :
    ∀ i : ℕ, i < k + 1 →
      Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
        (ModuleCat.of R M) i) := by
  intro i hi
  cases i with
  | zero =>
    refine ⟨fun α β => ?_⟩
    apply Abelian.Ext.homEquiv₀.injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxr : x • Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r = 0 := by
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (x * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact (IsLocalRing.maximalIdeal R).mul_mem_right r hxm
    have h0 : x • (Abelian.Ext.homEquiv₀ α) (Ideal.Quotient.mk _ r) = 0 := by
      rw [← map_smul, hxr, map_zero]
    have h1 : x • (Abelian.Ext.homEquiv₀ β) (Ideal.Quotient.mk _ r) = 0 := by
      rw [← map_smul, hxr, map_zero]
    exact hx (h0.trans h1.symm)
  | succ n =>
    have hS := mulShortComplex_shortExact hx
    haveI : Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
        (ModuleCat.of R (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M)))) n) :=
      hk n (Nat.lt_of_succ_lt_succ hi)
    refine ⟨fun α β => ?_⟩
    have h0 : ∀ γ : Abelian.Ext.{0} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
        (ModuleCat.of R M) (n + 1), γ = 0 := by
      intro γ
      have hmul : γ.comp (Abelian.Ext.mk₀ (x • 𝟙 (ModuleCat.of R M))) (add_zero (n + 1)) = 0 := by
        rw [ext_comp_smul_eq_smul_comp x γ]
        have hx0 : x • 𝟙 (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) = 0 := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro y
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (x * r) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact (IsLocalRing.maximalIdeal R).mul_mem_right r hxm
        rw [hx0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
      have hS_f : (mulShortComplex (M := M) x).f = x • 𝟙 (ModuleCat.of R M) := by
        apply ModuleCat.hom_ext; ext m; rfl
      have hmul' : γ.comp (Abelian.Ext.mk₀ (mulShortComplex (M := M) x).f) (add_zero (n + 1)) = 0 := by
        rwa [hS_f]
      obtain ⟨γ₃, hγ₃⟩ := Abelian.Ext.covariant_sequence_exact₁
        (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) hS γ hmul' rfl
      have hγ₃0 : γ₃ = 0 := Subsingleton.elim _ _
      rw [← hγ₃, hγ₃0, Abelian.Ext.zero_comp]
    rw [h0 α, h0 β]

def IsWeakRegSeq {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    List R → Prop
  | [] => True
  | x :: xs => IsSMulRegular M x ∧ IsWeakRegSeq (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M))) xs

lemma isWeakRegSeq_congr {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (e : M₁ ≃ₗ[R] M₂) :
    ∀ {xs : List R}, IsWeakRegSeq M₁ xs ↔ IsWeakRegSeq M₂ xs
  | [] => Iff.rfl
  | x :: xs => by
    let eQ : (M₁ ⧸ (Ideal.span {x} • (⊤ : Submodule R M₁))) ≃ₗ[R]
        (M₂ ⧸ (Ideal.span {x} • (⊤ : Submodule R M₂))) :=
      Submodule.Quotient.equiv _ _ e (by
        ext m
        simp only [Submodule.mem_map, mem_span_singleton_smul_top]
        constructor
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨e y, (map_smul e x y).symm⟩
        · rintro ⟨y, rfl⟩
          exact ⟨x • e.symm y, ⟨e.symm y, rfl⟩, by rw [map_smul, e.apply_symm_apply]⟩)
    constructor
    · rintro ⟨hx, hxs⟩
      have hx2 : IsSMulRegular M₂ x := by
        intro a b hab
        dsimp at hab
        have h1 : x • e.symm a = x • e.symm b := by
          rw [← map_smul, ← map_smul, hab]
        exact e.symm.injective (hx h1)
      exact ⟨hx2, (isWeakRegSeq_congr eQ).mp hxs⟩
    · rintro ⟨hx, hxs⟩
      have hx1 : IsSMulRegular M₁ x := by
        intro a b hab
        dsimp at hab
        have h1 : x • e a = x • e b := by
          rw [← map_smul, ← map_smul, hab]
        exact e.injective (hx h1)
      exact ⟨hx1, (isWeakRegSeq_congr eQ).mpr hxs⟩

lemma algebra_smul_quot_mk {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal B) (a : A) (b : B) :
    a • Ideal.Quotient.mk I b = Ideal.Quotient.mk I (algebraMap A B a * b) := by
  rw [← Algebra.smul_def]
  rfl

lemma ofList_cons {R : Type} [CommRing R] (a : R) (l : List R) :
    Ideal.ofList (a :: l) = Ideal.span {a} ⊔ Ideal.ofList l := by
  rw [Ideal.ofList, Ideal.ofList, ← Ideal.span_union]
  congr 1
  ext r
  simp [List.mem_cons]

/-- Quotient isomorphism: `(B ⧸ I) ⧸ (span {x} • ⊤) ≃ₗ[A] B ⧸ (I ⊔ span {algebraMap A B x})`. -/
noncomputable def quotAlgebraModIso {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal B) (x : A) :
    ((B ⧸ I) ⧸ (Ideal.span {x} • (⊤ : Submodule A (B ⧸ I)))) ≃ₗ[A]
      (B ⧸ (I ⊔ Ideal.span {algebraMap A B x})) := by
  let f : (B ⧸ I) →ₗ[A] (B ⧸ (I ⊔ Ideal.span {algebraMap A B x})) :=
    { toFun := Ideal.Quotient.factor le_sup_left
      map_add' := map_add _
      map_smul' := fun a y => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        dsimp
        rw [algebra_smul_quot_mk, algebra_smul_quot_mk]
        rfl }
  have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective le_sup_left
  have hf_ker : LinearMap.ker f = Ideal.span {x} • (⊤ : Submodule A (B ⧸ I)) := by
    ext y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [LinearMap.mem_ker, mem_span_singleton_smul_top]
    change Ideal.Quotient.mk (I ⊔ Ideal.span {algebraMap A B x}) b = 0 ↔
      ∃ y' : B ⧸ I, x • y' = Ideal.Quotient.mk I b
    rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
    constructor
    · rintro ⟨i, hi, z, hz, rfl⟩
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      refine ⟨Ideal.Quotient.mk I c, ?_⟩
      rw [algebra_smul_quot_mk, Ideal.Quotient.eq]
      have : algebraMap A B x * c - (i + algebraMap A B x * c) = -i := by ring
      rw [this]
      exact I.neg_mem hi
    · rintro ⟨y', hy'⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y'
      rw [algebra_smul_quot_mk, Ideal.Quotient.eq] at hy'
      refine ⟨b - algebraMap A B x * c, I.neg_mem_iff.mp (by simpa using hy'),
        algebraMap A B x * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩, by ring⟩
  exact (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective f hf_surj)

/-- Elementary characterization of `IsWeakRegSeq` on `B ⧸ I` for an `A`-algebra `B`. -/
lemma isWeakRegSeq_algebra_quot_iff {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (xs : List A) :
    ∀ (I : Ideal B),
      IsWeakRegSeq (R := A) (B ⧸ I) xs ↔
        ∀ (k : ℕ) (hk : k < xs.length) (b : B),
          algebraMap A B (xs[k]'hk) * b ∈ I ⊔ Ideal.ofList ((xs.take k).map (algebraMap A B)) →
            b ∈ I ⊔ Ideal.ofList ((xs.take k).map (algebraMap A B)) := by
  induction xs with
  | nil =>
    intro I
    simp [IsWeakRegSeq]
  | cons x xs ih =>
    intro I
    have hstep : IsSMulRegular (R := A) (B ⧸ I) x ↔
        ∀ b : B, algebraMap A B x * b ∈ I → b ∈ I := by
      constructor
      · intro hreg b hb
        have h0 : x • Ideal.Quotient.mk I b = x • (0 : B ⧸ I) := by
          rw [smul_zero, algebra_smul_quot_mk]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hb
        exact (Ideal.Quotient.eq_zero_iff_mem).mp (hreg h0)
      · intro h a₁ a₂ ha
        obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective a₁
        obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective a₂
        dsimp at ha
        rw [algebra_smul_quot_mk, algebra_smul_quot_mk, Ideal.Quotient.eq, ← mul_sub] at ha
        rw [Ideal.Quotient.eq]
        exact h (b₁ - b₂) ha
    have htail : IsWeakRegSeq (R := A) ((B ⧸ I) ⧸ (Ideal.span {x} • (⊤ : Submodule A (B ⧸ I)))) xs ↔
        IsWeakRegSeq (R := A) (B ⧸ (I ⊔ Ideal.span {algebraMap A B x})) xs :=
      isWeakRegSeq_congr (quotAlgebraModIso I x)
    rw [IsWeakRegSeq, hstep, htail, ih]
    constructor
    · rintro ⟨h0, htl⟩ k hk b hb
      cases k with
      | zero =>
        simpa [Ideal.ofList] using h0 b (by simpa [Ideal.ofList] using hb)
      | succ k =>
        have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
        have hJ : I ⊔ Ideal.ofList (((x :: xs).take (k + 1)).map (algebraMap A B)) =
            (I ⊔ Ideal.span {algebraMap A B x}) ⊔ Ideal.ofList ((xs.take k).map (algebraMap A B)) := by
          rw [List.take_succ_cons, List.map_cons, ofList_cons, sup_assoc]
        rw [hJ] at hb ⊢
        exact htl k hk' b hb
    · intro hall
      refine ⟨fun b hb => ?_, fun k hk b hb => ?_⟩
      · simpa [Ideal.ofList] using hall 0 (Nat.zero_lt_succ _) b (by simpa [Ideal.ofList] using hb)
      · have hJ : I ⊔ Ideal.ofList (((x :: xs).take (k + 1)).map (algebraMap A B)) =
            (I ⊔ Ideal.span {algebraMap A B x}) ⊔ Ideal.ofList ((xs.take k).map (algebraMap A B)) := by
          rw [List.take_succ_cons, List.map_cons, ofList_cons, sup_assoc]
        have := hall (k + 1) (Nat.succ_lt_succ hk) b (by rwa [hJ])
        rwa [hJ] at this

lemma depth_ge_of_isWeakRegSeq [IsLocalRing R]
    {M : Type} [AddCommGroup M] [Module R M] {xs : List R}
    (hxm : ∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal R)
    (hreg : IsWeakRegSeq M xs) :
    (xs.length : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) := by
  induction xs generalizing M with
  | nil => simp
  | cons x xs ih =>
    rcases hreg with ⟨hx, hxs⟩
    have hih := ih (fun y hy => hxm y (List.mem_cons_of_mem x hy)) hxs
    rw [IsLocalRing.depth, Ideal.depth, le_moduleDepth_iff] at hih ⊢
    exact subsingleton_ext_of_isSMulRegular_step (hxm x List.mem_cons_self) hx hih

end ExtDepth

/-! ### Module 2: Krull's Principal Ideal Theorem & Krull's Height Theorem -/

section KrullHeight

lemma isLocalization_atPrime_eq_maximalIdeal {R : Type} [CommRing R] (p : Ideal R)
    [p.IsPrime] (P : Ideal (Localization.AtPrime p)) [P.IsPrime]
    (h : P.comap (algebraMap R (Localization.AtPrime p)) = p) :
    P = IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  have h1 : IsLocalization.orderIsoOfPrime p.primeCompl (Localization.AtPrime p) ⟨P, ‹_›⟩ =
      IsLocalization.orderIsoOfPrime p.primeCompl (Localization.AtPrime p)
        ⟨IsLocalRing.maximalIdeal (Localization.AtPrime p),
          (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩ := by
    apply Subtype.ext
    change P.comap (algebraMap R _) = (IsLocalRing.maximalIdeal _).comap (algebraMap R _)
    rw [h, IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime p) p]
  exact congr_arg Subtype.val
    ((IsLocalization.orderIsoOfPrime p.primeCompl (Localization.AtPrime p)).injective h1)

lemma isMaximal_of_comap_isMaximal {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) {P : Ideal S}
    (hmax : (P.comap f).IsMaximal) : P.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    apply hmax.ne_top
    rw [Ideal.eq_top_iff_one]
    change f 1 ∈ P
    rwa [map_one]
  · intro J x hPJ hxP hxJ
    have hlt : P.comap f < J.comap f := by
      refine lt_of_le_of_ne (Ideal.comap_mono hPJ) ?_
      intro heq
      obtain ⟨r, rfl⟩ := hf x
      have hr : r ∈ J.comap f := hxJ
      rw [← heq] at hr
      exact hxP hr
    have htop : J.comap f = ⊤ := hmax.out.2 (J.comap f) hlt
    have h1 : (1 : R) ∈ J.comap f := htop.symm ▸ trivial
    simpa [Ideal.mem_comap] using h1

/-- Krull's Principal Ideal Theorem in a Noetherian local domain. -/
lemma kpit_local_domain {R : Type} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsDomain R] {x : R}
    (hxm : x ∈ IsLocalRing.maximalIdeal R)
    (huniq : ∀ P : Ideal R, P.IsPrime → x ∈ P → P = IsLocalRing.maximalIdeal R) :
    (IsLocalRing.maximalIdeal R).primeHeight ≤ 1 := by
  have hbot : ∀ q : Ideal R, q.IsPrime → q < IsLocalRing.maximalIdeal R → q = ⊥ := by
    intro q hq hqlt
    haveI : q.IsPrime := hq
    have hxnq : x ∉ q := fun hxq => hqlt.ne (huniq q hq hxq)
    have hkrull0 : Ring.KrullDimLE 0 (R ⧸ Ideal.span {x}) := by
      refine Ring.KrullDimLE.mk₀ (fun P hP => ?_)
      have hP' : (P.comap (Ideal.Quotient.mk (Ideal.span {x}))).IsPrime := hP.comap _
      have hxP : x ∈ P.comap (Ideal.Quotient.mk (Ideal.span {x})) := by
        rw [Ideal.mem_comap]
        have h0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton x))
        rw [h0]
        exact P.zero_mem
      have heq : P.comap (Ideal.Quotient.mk (Ideal.span {x})) = IsLocalRing.maximalIdeal R :=
        huniq _ hP' hxP
      exact isMaximal_of_comap_isMaximal _ Ideal.Quotient.mk_surjective
        (heq ▸ IsLocalRing.maximalIdeal.isMaximal R)
    haveI : IsArtinianRing (R ⧸ Ideal.span {x}) :=
      IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    let L := Localization.AtPrime q
    let φ : R →+* L := algebraMap R L
    let symPow : ℕ → Ideal R := fun n => (Ideal.map φ (q ^ n)).comap φ
    have hsym_anti : Antitone symPow := fun m n hmn =>
      Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right hmn))
    let π := Ideal.Quotient.mk (Ideal.span {x})
    let f : ℕ →o (Ideal (R ⧸ Ideal.span {x}))ᵒᵈ :=
      ⟨fun n => OrderDual.toDual (Ideal.map π (symPow n)),
       fun m n hmn => Ideal.map_mono (hsym_anti hmn)⟩
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
    have hstab : Ideal.map π (symPow n) = Ideal.map π (symPow (n + 1)) :=
      OrderDual.ofDual_inj.mp (congr_arg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n)))
    have hle : symPow n ≤ symPow (n + 1) ⊔ Ideal.span {x} • symPow n := by
      intro a ha
      have hπa : π a ∈ Ideal.map π (symPow (n + 1)) := by
        rw [← hstab]; exact Ideal.mem_map_of_mem π ha
      rw [Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at hπa
      obtain ⟨b, hb, hba⟩ := hπa
      have hsub : a - b ∈ Ideal.span {x} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hba, sub_self]
      rw [Ideal.mem_span_singleton] at hsub
      obtain ⟨r, hr⟩ := hsub
      have hxr : x * r ∈ symPow n := by
        rw [← hr]; exact (symPow n).sub_mem ha (hsym_anti (Nat.le_succ n) hb)
      have hr_mem : r ∈ symPow n := by
        change φ r ∈ Ideal.map φ (q ^ n)
        obtain ⟨u, hu⟩ := IsLocalization.map_units L (⟨x, hxnq⟩ : q.primeCompl)
        have h1 : φ x * φ r ∈ Ideal.map φ (q ^ n) := by rw [← map_mul]; exact hxr
        have h2 : (↑u⁻¹ : L) * (φ x * φ r) ∈ Ideal.map φ (q ^ n) :=
          (Ideal.map φ (q ^ n)).mul_mem_left _ h1
        rwa [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2
      have haeq : a = b + x * r := by rw [← hr]; ring
      rw [haeq]
      exact Submodule.add_mem_sup hb
        (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) hr_mem)
    have hle_eq : symPow n ≤ symPow (n + 1) := by
      have hxjac : Ideal.span {x} ≤ Ideal.jacobson ⊥ := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]
        exact hxm
      exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (symPow n))
        hxjac hle
    have hL : Ideal.map φ (q ^ n) ≤ Ideal.map φ (q ^ (n + 1)) := by
      have h1 : Ideal.map φ (symPow n) = Ideal.map φ (q ^ n) :=
        IsLocalization.map_comap q.primeCompl L (Ideal.map φ (q ^ n))
      have h2 : Ideal.map φ (symPow (n + 1)) = Ideal.map φ (q ^ (n + 1)) :=
        IsLocalization.map_comap q.primeCompl L (Ideal.map φ (q ^ (n + 1)))
      rw [← h1, ← h2]
      exact Ideal.map_mono hle_eq
    have hL' : Ideal.map φ (q ^ n) ≤ IsLocalRing.maximalIdeal L • Ideal.map φ (q ^ n) := by
      refine hL.trans ?_
      rw [pow_succ', Ideal.map_mul, smul_eq_mul]
      refine Ideal.mul_mono_left ?_
      rw [Ideal.map_le_iff_le_comap, IsLocalization.AtPrime.comap_maximalIdeal L q]
    have hLbot : Ideal.map φ (q ^ n) = ⊥ := by
      haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing q.primeCompl L ‹_›
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal L)
        (Ideal.map φ (q ^ n)) (IsNoetherian.noetherian _) hL'
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hφinj : Function.Injective φ :=
      IsLocalization.injective (M := q.primeCompl) L
        (le_nonZeroDivisors_of_noZeroDivisors (fun h => h q.zero_mem))
    have hqnbot : q ^ n = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      have : φ a = 0 := by
        have hmem : φ a ∈ Ideal.map φ (q ^ n) := Ideal.mem_map_of_mem φ ha
        rwa [hLbot, Ideal.mem_bot] at hmem
      exact Ideal.mem_bot.mpr (hφinj (this.trans (map_zero φ).symm))
    exact eq_bot_iff.mpr (fun a ha => by
      have : a ^ n = 0 := Ideal.mem_bot.mp (hqnbot ▸ Ideal.pow_mem_pow ha n)
      exact Ideal.mem_bot.mpr (pow_eq_zero this))
  rw [Ideal.primeHeight, Order.height_le_iff]
  intro p hp
  refine Classical.byContradiction fun hnot => ?_
  have hgt : 1 < p.length := by
    have : (1 : ℕ∞) < p.length := lt_of_not_ge hnot
    exact_mod_cast this
  have h0 : p 0 < p ⟨1, by omega⟩ :=
    p.strictMono (show (0 : Fin (p.length + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
  have h1 : p ⟨1, by omega⟩ < p ⟨p.length, by omega⟩ :=
    p.strictMono (show (⟨1, by omega⟩ : Fin (p.length + 1)) < ⟨p.length, by omega⟩ by
      simp [Fin.lt_def]; omega)
  have hlast_le : (p ⟨p.length, by omega⟩).asIdeal ≤ IsLocalRing.maximalIdeal R := hp
  have h1' : (p ⟨1, by omega⟩).asIdeal < IsLocalRing.maximalIdeal R :=
    lt_of_lt_of_le h1 hlast_le
  have hq1 : (p ⟨1, by omega⟩).asIdeal = ⊥ := hbot _ (p ⟨1, by omega⟩).isPrime h1'
  have h0' : (p 0).asIdeal < (p ⟨1, by omega⟩).asIdeal := h0
  rw [hq1] at h0'
  exact not_lt_bot h0'

/-- General Krull's Principal Ideal Theorem in any Noetherian ring. -/
lemma kpit {R : Type} [CommRing R] [IsNoetherianRing R]
    {x : R} {p : Ideal R} (hp : p ∈ (Ideal.span {x}).minimalPrimes) :
    @Ideal.primeHeight R _ p hp.1.1 ≤ 1 := by
  haveI : p.IsPrime := hp.1.1
  rw [Ideal.primeHeight, Order.height_le_iff]
  intro c hc
  refine Classical.byContradiction fun hnot => ?_
  have hlen : 2 ≤ c.length := by
    have : (1 : ℕ∞) < c.length := lt_of_not_ge hnot
    have : 1 < c.length := by exact_mod_cast this
    omega
  let q₀ : Ideal R := (c 0).asIdeal
  haveI : q₀.IsPrime := (c 0).isPrime
  have hclast_le : (c ⟨c.length, by omega⟩).asIdeal ≤ p := hc
  have hq₀p : q₀ ≤ p :=
    le_trans (show (c 0).asIdeal ≤ (c ⟨c.length, by omega⟩).asIdeal from
      c.monotone (Fin.zero_le ⟨c.length, by omega⟩)) hclast_le
  let S := R ⧸ q₀
  haveI : IsDomain S := Ideal.Quotient.isDomain q₀
  haveI : IsNoetherianRing S := inferInstance
  let pS : Ideal S := p.map (Ideal.Quotient.mk q₀)
  have hpS_prime : pS.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rwa [Ideal.mk_ker])
  haveI : pS.IsPrime := hpS_prime
  let L := Localization.AtPrime pS
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing pS.primeCompl L ‹_›
  haveI : IsDomain L := IsLocalization.isDomain_localization
    (le_nonZeroDivisors_of_noZeroDivisors (fun h => h pS.zero_mem))
  let ψ : R →+* L := (algebraMap S L).comp (Ideal.Quotient.mk q₀)
  have hxm : ψ x ∈ IsLocalRing.maximalIdeal L := by
    change Ideal.Quotient.mk q₀ x ∈ (IsLocalRing.maximalIdeal L).comap (algebraMap S L)
    rw [IsLocalization.AtPrime.comap_maximalIdeal L pS]
    exact Ideal.mem_map_of_mem _ (hp.1.2 (Ideal.subset_span (Set.mem_singleton x)))
  have huniq : ∀ P : Ideal L, P.IsPrime → ψ x ∈ P → P = IsLocalRing.maximalIdeal L := by
    intro P hP hxP
    haveI : P.IsPrime := hP
    have hP_le : P ≤ IsLocalRing.maximalIdeal L := IsLocalRing.le_maximalIdeal hP.ne_top
    have hcomap_prime : (P.comap ψ).IsPrime := hP.comap ψ
    have hcomap_le : P.comap ψ ≤ p := by
      intro r hr
      have h1 : algebraMap S L (Ideal.Quotient.mk q₀ r) ∈ IsLocalRing.maximalIdeal L := hP_le hr
      have h2 : Ideal.Quotient.mk q₀ r ∈ pS := by
        rw [← IsLocalization.AtPrime.comap_maximalIdeal L pS]
        exact h1
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h2
      obtain ⟨r', hr', heq⟩ := h2
      have hsub : r - r' ∈ q₀ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, heq, sub_self]
      have : r = r' + (r - r') := by ring
      rw [this]
      exact p.add_mem hr' (hq₀p hsub)
    have hx_comap : Ideal.span {x} ≤ P.comap ψ := by
      rw [Ideal.span_singleton_le_iff_mem]; exact hxP
    have hcomap_eq : P.comap ψ = p := le_antisymm hcomap_le (hp.2 ⟨hcomap_prime, hx_comap⟩ hcomap_le)
    have hS_eq : P.comap (algebraMap S L) = pS := by
      apply le_antisymm
      · intro s hs
        rw [← IsLocalization.AtPrime.comap_maximalIdeal L pS]
        exact hP_le hs
      · rw [Ideal.map_le_iff_le_comap]
        exact hcomap_eq.symm.le
    exact isLocalization_atPrime_eq_maximalIdeal pS P hS_eq
  have hht1 : (IsLocalRing.maximalIdeal L).primeHeight ≤ 1 := kpit_local_domain hxm huniq
  let mapP : (i : Fin (c.length + 1)) → Ideal L := fun i =>
    ((c i).asIdeal.map (Ideal.Quotient.mk q₀)).map (algebraMap S L)
  have hstrict : ∀ {i j : Fin (c.length + 1)}, i < j → mapP i < mapP j := by
    intro i j hij
    have hc0i : q₀ ≤ (c i).asIdeal := c.monotone (Fin.zero_le i)
    have hc0j : q₀ ≤ (c j).asIdeal := c.monotone (Fin.zero_le j)
    have hcip : (c i).asIdeal ≤ p :=
      le_trans (show (c i).asIdeal ≤ (c ⟨c.length, by omega⟩).asIdeal from
        c.monotone (Fin.le_last i)) hclast_le
    have hcjp : (c j).asIdeal ≤ p :=
      le_trans (show (c j).asIdeal ≤ (c ⟨c.length, by omega⟩).asIdeal from
        c.monotone (Fin.le_last j)) hclast_le
    have hSi_prime : ((c i).asIdeal.map (Ideal.Quotient.mk q₀)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have hSj_prime : ((c j).asIdeal.map (Ideal.Quotient.mk q₀)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have hdisj_i : Disjoint (pS.primeCompl : Set S) ((c i).asIdeal.map (Ideal.Quotient.mk q₀)) := by
      rw [Set.disjoint_left]; intro s hs1 hs2; exact hs1 (Ideal.map_mono hcip hs2)
    have hdisj_j : Disjoint (pS.primeCompl : Set S) ((c j).asIdeal.map (Ideal.Quotient.mk q₀)) := by
      rw [Set.disjoint_left]; intro s hs1 hs2; exact hs1 (Ideal.map_mono hcjp hs2)
    have hlt_S : (c i).asIdeal.map (Ideal.Quotient.mk q₀) < (c j).asIdeal.map (Ideal.Quotient.mk q₀) := by
      refine lt_of_le_of_ne (Ideal.map_mono (c.strictMono hij).le) ?_
      intro heq
      have hcij : (c i).asIdeal = (c j).asIdeal := by
        have hi := Ideal.comap_map_of_surjective (Ideal.Quotient.mk q₀) Ideal.Quotient.mk_surjective (c i).asIdeal
        have hj := Ideal.comap_map_of_surjective (Ideal.Quotient.mk q₀) Ideal.Quotient.mk_surjective (c j).asIdeal
        have hker : Ideal.comap (Ideal.Quotient.mk q₀) ⊥ = q₀ := Ideal.mk_ker
        rw [hker, sup_eq_left.mpr hc0i] at hi
        rw [hker, sup_eq_left.mpr hc0j] at hj
        rw [← hi, ← hj, heq]
      exact (c.strictMono hij).ne (PrimeSpectrum.ext hcij)
    refine lt_of_le_of_ne (Ideal.map_mono hlt_S.le) ?_
    intro heq
    have hi := IsLocalization.comap_map_of_isPrime_disjoint pS.primeCompl L _ hSi_prime hdisj_i
    have hj := IsLocalization.comap_map_of_isPrime_disjoint pS.primeCompl L _ hSj_prime hdisj_j
    dsimp [mapP] at heq
    exact hlt_S.ne (by rw [← hi, ← hj, heq])
  have hprime_map : ∀ i : Fin (c.length + 1), (mapP i).IsPrime := by
    intro i
    have hc0i : q₀ ≤ (c i).asIdeal := c.monotone (Fin.zero_le i)
    have hcip : (c i).asIdeal ≤ p :=
      le_trans (show (c i).asIdeal ≤ (c ⟨c.length, by omega⟩).asIdeal from
        c.monotone (Fin.le_last i)) hclast_le
    have hSi_prime : ((c i).asIdeal.map (Ideal.Quotient.mk q₀)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have hdisj_i : Disjoint (pS.primeCompl : Set S) ((c i).asIdeal.map (Ideal.Quotient.mk q₀)) := by
      rw [Set.disjoint_left]; intro s hs1 hs2; exact hs1 (Ideal.map_mono hcip hs2)
    exact IsLocalization.isPrime_of_isPrime_disjoint pS.primeCompl L _ hSi_prime hdisj_i
  have hlast_le_m : mapP ⟨c.length, by omega⟩ ≤ IsLocalRing.maximalIdeal L :=
    IsLocalRing.le_maximalIdeal (hprime_map ⟨c.length, by omega⟩).ne_top
  let chain2 : LTSeries (PrimeSpectrum L) :=
    { length := 2
      toFun := fun k => match k with
        | ⟨0, _⟩ => ⟨mapP 0, hprime_map 0⟩
        | ⟨1, _⟩ => ⟨mapP ⟨1, by omega⟩, hprime_map ⟨1, by omega⟩⟩
        | ⟨2, _⟩ => ⟨mapP ⟨c.length, by omega⟩, hprime_map ⟨c.length, by omega⟩⟩
      step := fun k => by
        fin_cases k
        · exact hstrict (show (0 : Fin (c.length + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
        · exact hstrict (show (⟨1, by omega⟩ : Fin (c.length + 1)) < ⟨c.length, by omega⟩ by
            simp [Fin.lt_def]; omega) }
  have hchain2_le : (chain2.length : ℕ∞) ≤ (IsLocalRing.maximalIdeal L).primeHeight := by
    rw [Ideal.primeHeight]
    exact Order.length_le_height hlast_le_m
  have h21 : (2 : ℕ∞) ≤ 1 := hchain2_le.trans hht1
  norm_num at h21

/-- Krull's Height Theorem in any Noetherian ring. -/
lemma kht_finset (n : ℕ) :
    ∀ {R' : Type} [CommRing R'] [IsNoetherianRing R']
      (s : Finset R') (_ : s.card ≤ n) (p : Ideal R') (hp : p ∈ (Ideal.span (s : Set R')).minimalPrimes),
      @Ideal.primeHeight R' _ p hp.1.1 ≤ n := by
  induction n with
  | zero =>
    intro R' _ _ s hs p hp
    haveI : p.IsPrime := hp.1.1
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    subst hs0
    have hpmin : p ∈ minimalPrimes R' := by
      simpa [Ideal.span_empty, minimalPrimes] using hp
    rw [Ideal.primeHeight_eq_zero_iff.mpr hpmin]
    exact le_rfl
  | succ n ih =>
    intro R' _ _ s hs p hp
    classical
    haveI : p.IsPrime := hp.1.1
    let L := Localization.AtPrime p
    haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L ‹_›
    let φ : R' →+* L := algebraMap R' L
    have hht_eq : p.primeHeight = (IsLocalRing.maximalIdeal L).primeHeight := by
      have h1 : ringKrullDim L = p.height := IsLocalization.AtPrime.ringKrullDim_eq_height p L
      rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim, Ideal.height_eq_primeHeight] at h1
      exact (WithBot.coe_eq_coe.mp h1).symm
    rw [hht_eq, Ideal.primeHeight, Order.height_le_iff]
    intro c hc
    by_cases hlen0 : c.length = 0
    · simp [hlen0]
    have hprev_lt : (c ⟨c.length - 1, by omega⟩).asIdeal < IsLocalRing.maximalIdeal L := by
      have hlt := c.strictMono (show (⟨c.length - 1, by omega⟩ : Fin (c.length + 1)) < ⟨c.length, by omega⟩ by
        simp [Fin.lt_def]; omega)
      have hlast_le : (c ⟨c.length, by omega⟩).asIdeal ≤ IsLocalRing.maximalIdeal L := hc
      exact lt_of_lt_of_le hlt hlast_le
    let S_pr : Set (Ideal L) :=
      { q : Ideal L | q.IsPrime ∧ (c ⟨c.length - 1, by omega⟩).asIdeal ≤ q ∧ q < IsLocalRing.maximalIdeal L }
    have hS_ne : S_pr.Nonempty :=
      ⟨(c ⟨c.length - 1, by omega⟩).asIdeal, (c ⟨c.length - 1, by omega⟩).isPrime, le_rfl, hprev_lt⟩
    obtain ⟨(q : Ideal L), ⟨hq_prime, hprev_le_q, hq_lt⟩, hq_max⟩ :=
      set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing L› S_pr hS_ne
    haveI : q.IsPrime := hq_prime
    have huniq_s : ∀ P : Ideal L, P.IsPrime → Ideal.span ((s.image φ : Finset L) : Set L) ≤ P →
        P = IsLocalRing.maximalIdeal L := by
      intro P hP hsP
      haveI : P.IsPrime := hP
      have hP_le : P ≤ IsLocalRing.maximalIdeal L := IsLocalRing.le_maximalIdeal hP.ne_top
      have hcomap_le : P.comap φ ≤ p := by
        intro r hr
        have hmem : r ∈ (IsLocalRing.maximalIdeal L).comap φ := hP_le hr
        rwa [IsLocalization.AtPrime.comap_maximalIdeal L p] at hmem
      have hs_comap : Ideal.span (s : Set R') ≤ P.comap φ := by
        rw [Ideal.span_le]
        intro a ha
        exact hsP (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ ha)))
      have heq : P.comap φ = p := le_antisymm hcomap_le (hp.2 ⟨hP.comap φ, hs_comap⟩ hcomap_le)
      exact isLocalization_atPrime_eq_maximalIdeal p P heq
    have hex_x : ∃ x ∈ s.image φ, x ∉ q := by
      refine Classical.byContradiction fun hall => ?_
      push_neg at hall
      have hs_le_q : Ideal.span ((s.image φ : Finset L) : Set L) ≤ q := by
        rw [Ideal.span_le]
        intro a ha
        exact hall a (Finset.mem_coe.mp ha)
      exact hq_lt.ne (huniq_s q hq_prime hs_le_q)
    obtain ⟨x, hx_mem, hx_nq⟩ := hex_x
    have hrad_qx : ∀ P : Ideal L, P.IsPrime → q ⊔ Ideal.span {x} ≤ P → P = IsLocalRing.maximalIdeal L := by
      intro P hP hle
      have hP_le : P ≤ IsLocalRing.maximalIdeal L := IsLocalRing.le_maximalIdeal hP.ne_top
      refine Classical.byContradiction fun hne => ?_
      have hP_lt : P < IsLocalRing.maximalIdeal L := lt_of_le_of_ne hP_le hne
      have hq_le_P : q ≤ P := le_sup_left.trans hle
      have hq_lt_P : q < P := lt_of_le_of_ne hq_le_P (fun heq =>
        hx_nq (heq ▸ (le_sup_right.trans hle) (Ideal.subset_span (Set.mem_singleton x))))
      exact hq_max P ⟨hP, hprev_le_q.trans hq_le_P, hP_lt⟩ hq_lt_P
    have hmem_rad : ∀ y ∈ (s.image φ).erase x, ∃ k : ℕ, y ^ k ∈ q ⊔ Ideal.span {x} := by
      intro y hy
      have hy_m : y ∈ IsLocalRing.maximalIdeal L := by
        have hys : y ∈ s.image φ := Finset.mem_of_mem_erase hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hys
        change a ∈ (IsLocalRing.maximalIdeal L).comap φ
        rw [IsLocalization.AtPrime.comap_maximalIdeal L p]
        exact hp.1.2 (Ideal.subset_span ha)
      have hy_rad : y ∈ (q ⊔ Ideal.span {x}).radical := by
        rw [Ideal.radical_eq_sInf]
        simp only [Ideal.mem_sInf, Set.mem_setOf_eq]
        rintro P ⟨hle, hP⟩
        rw [hrad_qx P hP hle]
        exact hy_m
      exact hy_rad
    choose k hk using hmem_rad
    have hex_a : ∀ y : (s.image φ).erase x, ∃ a ∈ q, ∃ b : L, (y : L) ^ k y.1 y.2 = a + b * x := by
      intro y
      have hmem := hk y.1 y.2
      rw [Submodule.mem_sup] at hmem
      obtain ⟨a, ha, z, hz, hyz⟩ := hmem
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a, ha, b, by rw [← hyz, mul_comm]⟩
    choose a ha_q b hb using hex_a
    let t : Finset L := Finset.univ.image (fun y : (s.image φ).erase x => a y)
    have ht_card : t.card ≤ n := by
      have h1 : t.card ≤ Fintype.card ((s.image φ).erase x) := Finset.card_image_le
      rw [Fintype.card_coe, Finset.card_erase_of_mem hx_mem] at h1
      have h2 : (s.image φ).card ≤ s.card := Finset.card_image_le
      omega
    have ht_le_q : Ideal.span (t : Set L) ≤ q := by
      rw [Ideal.span_le]
      intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨y, _, rfl⟩ := hz
      exact ha_q y
    have hq_min : q ∈ (Ideal.span (t : Set L)).minimalPrimes := by
      let J := Ideal.span (t : Set L)
      let π := Ideal.Quotient.mk J
      have hm_min_quot : (IsLocalRing.maximalIdeal L).map π ∈ (Ideal.span {π x}).minimalPrimes := by
        have hm_prime : ((IsLocalRing.maximalIdeal L).map π).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact ht_le_q.trans hq_lt.le)
        refine ⟨⟨hm_prime, ?_⟩, ?_⟩
        · rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_map_of_mem π (by
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx_mem
            change r ∈ (IsLocalRing.maximalIdeal L).comap φ
            rw [IsLocalization.AtPrime.comap_maximalIdeal L p]
            exact hp.1.2 (Ideal.subset_span hr))
        · rintro P ⟨hP_prime, hxP⟩ _
          have hP_comap_prime : (P.comap π).IsPrime := hP_prime.comap π
          have hs_le : Ideal.span ((s.image φ : Finset L) : Set L) ≤ P.comap π := by
            rw [Ideal.span_le]
            intro y hy
            by_cases hyx : y = x
            · subst hyx
              exact hxP (Ideal.subset_span (Set.mem_singleton _))
            · have hy_er : y ∈ (s.image φ).erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_coe.mp hy⟩
              have ha_mem : a ⟨y, hy_er⟩ ∈ J := Ideal.subset_span (Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨⟨y, hy_er⟩, Finset.mem_univ _, rfl⟩))
              have hpow : y ^ k y hy_er ∈ P.comap π := by
                rw [hb ⟨y, hy_er⟩, Ideal.mem_comap, map_add, map_mul]
                have ha0 : π (a ⟨y, hy_er⟩) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr ha_mem
                rw [ha0, zero_add]
                exact P.mul_mem_left _ (hxP (Ideal.subset_span (Set.mem_singleton _)))
              exact hP_comap_prime.mem_of_pow_mem _ hpow
          have hcomap_eq : P.comap π = IsLocalRing.maximalIdeal L := huniq_s _ hP_comap_prime hs_le
          rw [← hcomap_eq]
          exact Ideal.map_comap_le
      have hht1 := kpit hm_min_quot
      refine ⟨⟨hq_prime, ht_le_q⟩, ?_⟩
      rintro q' ⟨hq'_prime, ht_le_q'⟩ hq'_le_q
      refine Classical.byContradiction fun hne => ?_
      have hlt1 : q' < q := lt_of_le_of_ne hq'_le_q (fun h => hne h.symm.le)
      have hq'_map_p : (q'.map π).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
      have hq_map_p : (q.map π).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
      have hm_map_p : ((IsLocalRing.maximalIdeal L).map π).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact ht_le_q.trans hq_lt.le)
      have hkerJ : Ideal.comap π ⊥ = J := Ideal.mk_ker
      have hlt1_map : q'.map π < q.map π := by
        refine lt_of_le_of_ne (Ideal.map_mono hlt1.le) ?_
        intro heq
        have h1 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective q'
        have h2 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective q
        rw [hkerJ, sup_eq_left.mpr ht_le_q'] at h1
        rw [hkerJ, sup_eq_left.mpr ht_le_q] at h2
        exact hlt1.ne (by rw [← h1, ← h2, heq])
      have hlt2_map : q.map π < (IsLocalRing.maximalIdeal L).map π := by
        refine lt_of_le_of_ne (Ideal.map_mono hq_lt.le) ?_
        intro heq
        have h1 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective q
        have h2 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective (IsLocalRing.maximalIdeal L)
        rw [hkerJ, sup_eq_left.mpr ht_le_q] at h1
        rw [hkerJ, sup_eq_left.mpr (ht_le_q.trans hq_lt.le)] at h2
        exact hq_lt.ne (by rw [← h1, ← h2, heq])
      let ch2 : LTSeries (PrimeSpectrum (L ⧸ J)) :=
        { length := 2
          toFun := fun i => match i with
            | ⟨0, _⟩ => ⟨q'.map π, hq'_map_p⟩
            | ⟨1, _⟩ => ⟨q.map π, hq_map_p⟩
            | ⟨2, _⟩ => ⟨(IsLocalRing.maximalIdeal L).map π, hm_map_p⟩
          step := fun i => by fin_cases i; exact hlt1_map; exact hlt2_map }
      have h2le : (2 : ℕ∞) ≤ ((IsLocalRing.maximalIdeal L).map π).primeHeight := by
        rw [Ideal.primeHeight]
        exact Order.length_le_height (p := ch2) le_rfl
      have h21 : (2 : ℕ∞) ≤ 1 := h2le.trans hht1
      norm_num at h21
    have hq_ht : q.primeHeight ≤ n := ih t ht_card q hq_min
    have hprev_ht : ((c.length - 1 : ℕ) : ℕ∞) ≤ (c ⟨c.length - 1, by omega⟩).asIdeal.primeHeight := by
      let c' : LTSeries (PrimeSpectrum L) :=
        { length := c.length - 1
          toFun := fun i => c ⟨i.1, by omega⟩
          step := fun i => c.strictMono (show (⟨i.1, by omega⟩ : Fin (c.length + 1)) < ⟨i.1 + 1, by omega⟩ by
            simp [Fin.lt_def]) }
      rw [Ideal.primeHeight]
      exact Order.length_le_height (p := c') le_rfl
    have hle_n : ((c.length - 1 : ℕ) : ℕ∞) ≤ n :=
      hprev_ht.trans ((Ideal.primeHeight_mono hprev_le_q).trans hq_ht)
    have hle_nat : c.length - 1 ≤ n := by exact_mod_cast hle_n
    have hle_succ : c.length ≤ n + 1 := by omega
    exact_mod_cast hle_succ

lemma finiteRingKrullDim_of_isNoetherianLocal (R : Type) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] : FiniteRingKrullDim R := by
  rw [finiteRingKrullDim_iff_ne_bot_and_top]
  refine ⟨?_, ?_⟩
  · exact (ringKrullDim_nonneg_of_nontrivial.trans_lt' (WithBot.bot_lt_coe 0)).ne'
  · obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
    have hs' : Ideal.span (s : Set R) = IsLocalRing.maximalIdeal R := hs
    haveI : (IsLocalRing.maximalIdeal R).IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
    have hm_min : IsLocalRing.maximalIdeal R ∈ (Ideal.span (s : Set R)).minimalPrimes := by
      rw [hs']
      exact (Ideal.minimalPrimes_eq_subsingleton_self (I := IsLocalRing.maximalIdeal R)).symm ▸
        Set.mem_singleton _
    have hle : (IsLocalRing.maximalIdeal R).primeHeight ≤ s.card :=
      kht_finset s.card s le_rfl (IsLocalRing.maximalIdeal R) hm_min
    rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim]
    intro htop
    have htop' : (IsLocalRing.maximalIdeal R).primeHeight = ⊤ := WithBot.coe_eq_coe.mp htop
    rw [htop'] at hle
    exact (ENat.coe_lt_top s.card).not_le hle

lemma exists_nat_ringKrullDim_of_isNoetherianLocal (R : Type) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    ∃ d : ℕ, ringKrullDim R = (d : ℕ∞) := by
  haveI := finiteRingKrullDim_of_isNoetherianLocal R
  have hne_bot : ringKrullDim R ≠ ⊥ :=
    (ringKrullDim_nonneg_of_nontrivial.trans_lt' (WithBot.bot_lt_coe 0)).ne'
  have hne_top : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  cases h : ringKrullDim R with
  | bot => exact absurd h hne_bot
  | coe x =>
    cases x with
    | top => exact absurd h hne_top
    | coe d => exact ⟨d, rfl⟩

end KrullHeight

/-! ### Module 3: Associated Primes, Depth ≤ dim(R/p), and SOP Regularity -/

section AssocDepth

lemma associatedPrimes_finite_of_fg {R M : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (associatedPrimes R M).Finite := by
  classical
  let S : Set (Submodule R M) := { N | (associatedPrimes R N).Finite }
  have hS_ne : S.Nonempty := ⟨⊥, by
    show (associatedPrimes R (⊥ : Submodule R M)).Finite
    haveI : Subsingleton (⊥ : Submodule R M) := inferInstance
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.finite_empty⟩
  obtain ⟨N, hN, hNmax⟩ := set_has_maximal_iff_noetherian.mpr (isNoetherian_of_isNoetherianRing_of_finite R M) S hS_ne
  have hNtop : N = ⊤ := by
    refine Classical.byContradiction fun hne => ?_
    haveI : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_of_lt_top N (lt_top_iff_ne_top.mpr hne)
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R (M ⧸ N)
    rw [AssociatePrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap] at hp
    obtain ⟨hp_prime, f, hf_inj⟩ := hp
    let K : Submodule R (M ⧸ N) := LinearMap.range f
    let N' : Submodule R M := K.comap N.mkQ
    have hNN' : N ≤ N' := by
      intro x hx
      show N.mkQ x ∈ K
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx]
      exact K.zero_mem
    have hlt : N < N' := by
      refine lt_of_le_of_ne hNN' ?_
      intro heq
      have h1 : f (Ideal.Quotient.mk p 1) ≠ 0 := by
        intro h0
        have := hf_inj (h0.trans (map_zero f).symm)
        rw [Ideal.Quotient.eq_zero_iff_mem] at this
        exact hp_prime.ne_top ((Ideal.eq_top_iff_one p).mpr this)
      obtain ⟨m, hm⟩ := Submodule.mkQ_surjective N (f (Ideal.Quotient.mk p 1))
      have hmN' : m ∈ N' := by
        show N.mkQ m ∈ K
        rw [hm]
        exact LinearMap.mem_range_self f _
      rw [← heq] at hmN'
      have : N.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hmN'
      exact h1 (hm.symm.trans this)
    let i : N →ₗ[R] N' := Submodule.inclusion hNN'
    have hi_inj : Function.Injective i := Submodule.inclusion_injective hNN'
    let e : (R ⧸ p) ≃ₗ[R] K := LinearEquiv.ofInjective f hf_inj
    let proj : N' →ₗ[R] K :=
      { toFun := fun x => ⟨N.mkQ x.1, x.2⟩
        map_add' := fun x y => Subtype.ext (map_add N.mkQ x.1 y.1)
        map_smul' := fun r x => Subtype.ext (LinearMap.map_smul N.mkQ r x.1) }
    let g : N' →ₗ[R] (R ⧸ p) := e.symm.toLinearMap.comp proj
    have hexact : Function.Exact i g := by
      intro x
      constructor
      · intro hx
        have h0 : (⟨N.mkQ x.1, x.2⟩ : K) = 0 := e.symm.injective (hx.trans (map_zero e.symm).symm)
        have h1 : N.mkQ x.1 = 0 := congr_arg Subtype.val h0
        have hxN : x.1 ∈ N := (Submodule.Quotient.mk_eq_zero N).mp h1
        exact ⟨⟨x.1, hxN⟩, Subtype.ext rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩
        show e.symm ⟨N.mkQ y, _⟩ = 0
        have h0 : (⟨N.mkQ y, hNN' hy⟩ : K) = 0 :=
          Subtype.ext ((Submodule.Quotient.mk_eq_zero N).mpr hy)
        rw [h0, map_zero]
    have hsub : associatedPrimes R N' ⊆ associatedPrimes R N ∪ associatedPrimes R (R ⧸ p) :=
      associatedPrimes.subset_union_of_exact hi_inj hexact
    have hRp : associatedPrimes R (R ⧸ p) = {p} := by
      have hprim : p.IsPrimary := hp_prime.isPrimary
      rw [associatedPrimes.eq_singleton_of_isPrimary hprim, hp_prime.radical]
    have hN'_fin : (associatedPrimes R N').Finite :=
      (hN.union (hRp ▸ Set.finite_singleton p)).subset hsub
    exact hNmax N' hN'_fin hlt
  have heq : associatedPrimes R (⊤ : Submodule R M) = associatedPrimes R M :=
    LinearEquiv.AssociatedPrimes.eq (Submodule.topEquiv (R := R) (M := M))
  rwa [← heq, ← hNtop]

/-- Key depth bound: for any Noetherian local ring `R`, f.g. `R`-module `M`, and `p ∈ Ass(M)`,
    `depth(M) ≤ dim(R / p)`. -/
lemma depth_le_ringKrullDim_quotient_aux (r : ℕ) :
    ∀ {R M : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [AddCommGroup M] [Module R M] [Module.Finite R M]
      (p : Ideal R) (_ : p ∈ associatedPrimes R M)
      (_ : ringKrullDim (R ⧸ p) = (r : ℕ∞)),
      (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro R M _ _ _ _ _ _ p hp hdim
    classical
    have hp_prime : p.IsPrime := hp.isPrime
    haveI : p.IsPrime := hp_prime
    cases r with
    | zero =>
      have hp_max : p = IsLocalRing.maximalIdeal R := by
        refine Classical.byContradiction fun hne => ?_
        have hlt : p < IsLocalRing.maximalIdeal R :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp_prime.ne_top) hne
        let π := Ideal.Quotient.mk p
        haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
        have hbot_p : (⊥ : Ideal (R ⧸ p)).IsPrime := Ideal.bot_prime
        have hm_p : ((IsLocalRing.maximalIdeal R).map π).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact hlt.le)
        have hlt_map : (⊥ : Ideal (R ⧸ p)) < (IsLocalRing.maximalIdeal R).map π := by
          rw [bot_lt_iff_ne_bot]
          intro hbot
          have h1 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective (IsLocalRing.maximalIdeal R)
          rw [hbot] at h1
          have hker : (⊥ : Ideal (R ⧸ p)).comap π = p := Ideal.mk_ker
          rw [hker, sup_eq_left.mpr hlt.le] at h1
          exact hlt.ne h1
        let ch1 : LTSeries (PrimeSpectrum (R ⧸ p)) :=
          { length := 1
            toFun := fun i => match i with
              | ⟨0, _⟩ => ⟨⊥, hbot_p⟩
              | ⟨1, _⟩ => ⟨(IsLocalRing.maximalIdeal R).map π, hm_p⟩
            step := fun i => by fin_cases i; exact hlt_map }
        have h1le : (1 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
          rw [ringKrullDim, Order.krullDim_eq_iSup_length]
          exact WithBot.coe_le_coe.mpr
            (le_iSup (fun l : LTSeries (PrimeSpectrum (R ⧸ p)) => (l.length : ℕ∞)) ch1)
        rw [hdim] at h1le
        have h10 : (1 : ℕ∞) ≤ 0 := WithBot.coe_le_coe.mp h1le
        norm_num at h10
      have hnot1 : ¬ ((1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) := by
        intro h1
        rw [IsLocalRing.depth, Ideal.depth, le_moduleDepth_iff] at h1
        haveI := h1 0 Nat.zero_lt_one
        rw [hp_max, AssociatePrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap] at hp
        obtain ⟨_, f, hf_inj⟩ := hp
        have hzero : ModuleCat.ofHom f =
            (0 : ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R) ⟶ ModuleCat.of R M) :=
          Abelian.Ext.homEquiv₀.symm.injective (Subsingleton.elim _ _)
        have hf1 : f (Ideal.Quotient.mk _ 1) = 0 := by
          have := congr_arg (fun g => g (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1)) hzero
          simpa using this
        have h10 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1 = 0 :=
          hf_inj (hf1.trans (map_zero f).symm)
        rw [Ideal.Quotient.eq_zero_iff_mem] at h10
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h10)
      have hdepth0 : IsLocalRing.depth (ModuleCat.of R M) = 0 := by
        refine Classical.byContradiction fun hne => ?_
        exact hnot1 (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))
      rw [hdepth0, hdim]
      simp
    | succ r =>
      by_cases hd0 : IsLocalRing.depth (ModuleCat.of R M) = 0
      · rw [hd0, hdim]; exact WithBot.coe_le_coe.mpr (zero_le _)
      have hd1 : ((1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) :=
        Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hd0)
      have hm_not_ass : IsLocalRing.maximalIdeal R ∉ associatedPrimes R M := by
        intro hm
        rw [IsLocalRing.depth, Ideal.depth, le_moduleDepth_iff] at hd1
        haveI := hd1 0 Nat.zero_lt_one
        rw [AssociatePrimes.mem_iff, isAssociatedPrime_iff_exists_injective_linearMap] at hm
        obtain ⟨_, f, hf_inj⟩ := hm
        have hzero : ModuleCat.ofHom f =
            (0 : ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R) ⟶ ModuleCat.of R M) :=
          Abelian.Ext.homEquiv₀.symm.injective (Subsingleton.elim _ _)
        have hf1 : f (Ideal.Quotient.mk _ 1) = 0 := by
          have := congr_arg (fun g => g (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1)) hzero
          simpa using this
        have h10 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1 = 0 :=
          hf_inj (hf1.trans (map_zero f).symm)
        rw [Ideal.Quotient.eq_zero_iff_mem] at h10
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h10)
      have hfin := associatedPrimes_finite_of_fg (R := R) (M := M)
      have hnot_sub : ¬ (IsLocalRing.maximalIdeal R : Set R) ⊆ ⋃ q ∈ hfin.toFinset, (q : Set R) := by
        refine (Ideal.subset_union_prime ⊥ ⊥ ?_).not.mpr ?_
        · intro q hq _ _
          exact (hfin.mem_toFinset.mp hq).isPrime
        · push_neg
          intro q hq hmq
          have hqass : q ∈ associatedPrimes R M := hfin.mem_toFinset.mp hq
          have hqm : q = IsLocalRing.maximalIdeal R :=
            le_antisymm (IsLocalRing.le_maximalIdeal hqass.isPrime.ne_top) hmq
          exact hm_not_ass (hqm ▸ hqass)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨y, hym, hyn⟩ := hnot_sub
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, not_exists] at hyn
      have hy_reg : IsSMulRegular M y := by
        intro a b hab
        dsimp at hab
        refine Classical.byContradiction fun hne => ?_
        have hsub0 : y • (a - b) = 0 := by rw [smul_sub, hab, sub_self]
        have hmem : y ∈ ⋃ q ∈ associatedPrimes R M, (q : Set R) := by
          rw [biUnion_associatedPrimes_eq_zero_divisors]
          exact ⟨a - b, sub_ne_zero.mpr hne, hsub0⟩
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨q, hq, hyq⟩ := hmem
        exact hyn q hq hyq
      have hynp : y ∉ p := hyn p hp
      let N : Submodule R M :=
        { carrier := { m : M | ∀ a ∈ p, a • m = 0 }
          add_mem' := fun {m₁ m₂} h₁ h₂ a ha => by rw [smul_add, h₁ a ha, h₂ a ha, add_zero]
          zero_mem' := fun a _ => smul_zero a
          smul_mem' := fun c m hm a ha => by rw [smul_comm, hm a ha, smul_zero] }
      have hN_nontriv : Nontrivial N := by
        obtain ⟨_, x, hx⟩ := hp
        have hx0 : x ≠ 0 := by
          intro h0; subst h0
          apply hp_prime.ne_top
          rw [hx]; ext a; simp
        have hxN : x ∈ N := by
          intro a ha
          rw [hx, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at ha
          exact ha
        exact ⟨⟨x, hxN⟩, 0, fun h => hx0 (congr_arg Subtype.val h)⟩
      have hN_fg : N.FG := (isNoetherian_of_isNoetherianRing_of_finite R M).noetherian N
      have hN_ne_yN : N ≠ Ideal.span {y} • N := by
        intro heq
        have hNbot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {y}) N hN_fg
          heq.le (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]; exact hym)
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hN_nontriv
        rw [hNbot] at ha hb
        exact hab (Subtype.ext (ha.trans hb.symm))
      have hex_m0 : ∃ m₀ ∈ N, m₀ ∉ Ideal.span {y} • (⊤ : Submodule R M) := by
        refine Classical.byContradiction fun hall => ?_
        push_neg at hall
        apply hN_ne_yN
        apply le_antisymm _ Submodule.smul_le_right
        intro m hm
        obtain ⟨z, rfl⟩ := (mem_span_singleton_smul_top y m).mp (hall m hm)
        have hzN : z ∈ N := by
          intro a ha
          apply hy_reg
          dsimp
          rw [smul_zero, smul_comm]
          exact hm a ha
        exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton y)) hzN
      obtain ⟨m₀, hm₀N, hm₀_not_yM⟩ := hex_m0
      let M' := M ⧸ (Ideal.span {y} • (⊤ : Submodule R M))
      let m₀' : M' := Submodule.Quotient.mk m₀
      have hm₀'_ne : m₀' ≠ 0 := fun h0 => hm₀_not_yM ((Submodule.Quotient.mk_eq_zero _).mp h0)
      obtain ⟨p₁, hp₁, hle_p₁⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R m₀' hm₀'_ne
      have hp₁_prime : p₁.IsPrime := hp₁.isPrime
      haveI : p₁.IsPrime := hp₁_prime
      have hp_lt_p₁ : p < p₁ := by
        have hp_le : p ≤ p₁ := fun a ha => hle_p₁ (by
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          change Submodule.Quotient.mk (a • m₀) = 0
          rw [hm₀N a ha, Submodule.Quotient.mk_zero])
        have hy_mem : y ∈ p₁ := hle_p₁ (by
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          change Submodule.Quotient.mk (y • m₀) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton y)) trivial)
        exact lt_of_le_of_ne hp_le (fun h => hynp (h ▸ hy_mem))
      have hdim_p₁_lt : ringKrullDim (R ⧸ p₁) + 1 ≤ ringKrullDim (R ⧸ p) := by
        let π := Ideal.Quotient.mk p
        haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
        have hy_nzd : π y ∈ nonZeroDivisors (R ⧸ p) := by
          rw [mem_nonZeroDivisors_iff_ne_zero]
          intro h0
          exact hynp ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
        let f : R ⧸ p →+* R ⧸ p₁ := Ideal.Quotient.factor hp_lt_p₁.le
        have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hp_lt_p₁.le
        have hf_y : f (π y) = 0 := by
          change Ideal.Quotient.mk p₁ y = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact hle_p₁ (by
            rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
            change Submodule.Quotient.mk (y • m₀) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton y)) trivial)
        exact ringKrullDim_succ_le_of_surjective f hf_surj hy_nzd hf_y
      haveI : Nontrivial (R ⧸ p₁) := Ideal.Quotient.nontrivial hp₁_prime.ne_top
      haveI : IsLocalRing (R ⧸ p₁) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p₁) Ideal.Quotient.mk_surjective
      obtain ⟨r₁, hr₁⟩ := exists_nat_ringKrullDim_of_isNoetherianLocal (R ⧸ p₁)
      have hr₁_le : r₁ ≤ r := by
        rw [hr₁, hdim] at hdim_p₁_lt
        have : ((r₁ + 1 : ℕ) : WithBot ℕ∞) ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
          simpa using hdim_p₁_lt
        have : r₁ + 1 ≤ r + 1 := by exact_mod_cast this
        omega
      have hM'_bound : (IsLocalRing.depth (ModuleCat.of R M') : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p₁) :=
        ih r₁ (Nat.lt_succ_of_le hr₁_le) p₁ hp₁ hr₁
      rw [hdim]
      refine Classical.byContradiction fun hnot => ?_
      have hgt : (((r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) < IsLocalRing.depth (ModuleCat.of R M) :=
        lt_of_not_ge hnot
      have hgt' : ((r + 1 : ℕ) : ℕ∞) < IsLocalRing.depth (ModuleCat.of R M) :=
        WithBot.coe_lt_coe.mp hgt
      have hge2 : (((r + 1) + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) :=
        Order.add_one_le_of_lt hgt'
      have hM'_ge : ((r + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M') :=
        depth_quotient_ge_of_isSMulRegular hy_reg hge2
      have hcontra : (((r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((r₁ : ℕ∞) : WithBot ℕ∞) :=
        (WithBot.coe_le_coe.mpr hM'_ge).trans (hr₁ ▸ hM'_bound)
      have hcontra' : r + 1 ≤ r₁ := by exact_mod_cast hcontra
      omega

lemma depth_le_ringKrullDim_quotient {R M : Type} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p : Ideal R) (hp : p ∈ associatedPrimes R M) :
    (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  haveI : p.IsPrime := hp.isPrime
  haveI : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial hp.isPrime.ne_top
  haveI : IsLocalRing (R ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  obtain ⟨r, hr⟩ := exists_nat_ringKrullDim_of_isNoetherianLocal (R ⧸ p)
  exact depth_le_ringKrullDim_quotient_aux r p hp hr

lemma depth_le_ringKrullDim {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) ≤ ringKrullDim R := by
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R R
  exact (depth_le_ringKrullDim_quotient p hp).trans (ringKrullDim_quotient_le p)

/-- Every system of parameters of a Cohen-Macaulay module is a weakly regular sequence. -/
lemma isWeakRegSeq_of_sop {B : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (xs : List B) :
    ∀ {M : Type} [AddCommGroup M] [Module B M] [Module.Finite B M] [Nontrivial M]
      (_ : ∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal B)
      (_ : (xs.length : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of B M))
      (_ : ∀ P : Ideal B, P.IsPrime → (⊤ : Submodule B M).annihilator ≤ P →
            (∀ x ∈ xs, x ∈ P) → P = IsLocalRing.maximalIdeal B),
      IsWeakRegSeq M xs := by
  induction xs with
  | nil =>
    intro M _ _ _ _ _ _ _
    trivial
  | cons x xs ih =>
    intro M _ _ _ _ hxm hdepth huniq
    classical
    have hxm0 : x ∈ IsLocalRing.maximalIdeal B := hxm x List.mem_cons_self
    have hx_reg : IsSMulRegular M x := by
      intro a b hab
      dsimp at hab
      refine Classical.byContradiction fun hne => ?_
      have hsub0 : x • (a - b) = 0 := by rw [smul_sub, hab, sub_self]
      have hmem : x ∈ ⋃ p ∈ associatedPrimes B M, (p : Set B) := by
        rw [biUnion_associatedPrimes_eq_zero_divisors]
        exact ⟨a - b, sub_ne_zero.mpr hne, hsub0⟩
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨p, hp, hxp⟩ := hmem
      haveI : p.IsPrime := hp.isPrime
      haveI : Nontrivial (B ⧸ p) := Ideal.Quotient.nontrivial hp.isPrime.ne_top
      haveI : IsLocalRing (B ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
      let π := Ideal.Quotient.mk p
      let t : Finset (B ⧸ p) := (xs.map π).toFinset
      have hm_min : IsLocalRing.maximalIdeal (B ⧸ p) ∈ (Ideal.span (t : Set (B ⧸ p))).minimalPrimes := by
        have hm_p : (IsLocalRing.maximalIdeal (B ⧸ p)).IsPrime :=
          (IsLocalRing.maximalIdeal.isMaximal (B ⧸ p)).isPrime
        refine ⟨⟨hm_p, ?_⟩, ?_⟩
        · rw [Ideal.span_le]
          intro z hz
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          change π y ∈ IsLocalRing.maximalIdeal (B ⧸ p)
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          obtain ⟨u, hu⟩ := hu
          obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ p)
          have h1 : π (b' * y) = 1 := by
            rw [map_mul, hb', ← hu, Units.inv_mul]
          have hsub : 1 - b' * y ∈ p := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
          have h1m : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
            have hby : b' * y ∈ IsLocalRing.maximalIdeal B :=
              (IsLocalRing.maximalIdeal B).mul_mem_left b' (hxm y (List.mem_cons_of_mem x hy))
            have hpm : p ≤ IsLocalRing.maximalIdeal B := IsLocalRing.le_maximalIdeal hp.isPrime.ne_top
            have := (IsLocalRing.maximalIdeal B).add_mem (hpm hsub) hby
            rw [sub_add_cancel] at this
            exact this
          exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h1m)
        · rintro Q ⟨hQ_prime, htQ⟩ _
          have hQp_prime : (Q.comap π).IsPrime := hQ_prime.comap π
          have hann_le : (⊤ : Submodule B M).annihilator ≤ Q.comap π := by
            have hp_le_Q : p ≤ Q.comap π := by
              intro a ha
              rw [Ideal.mem_comap]
              have : π a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr ha
              rw [this]; exact Q.zero_mem
            exact hp.annihilator_le.trans hp_le_Q
          have hxs_Q : ∀ z ∈ x :: xs, z ∈ Q.comap π := by
            intro z hz
            rcases List.mem_cons.mp hz with hzx | hz'
            · rw [hzx, Ideal.mem_comap]
              have : π x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hxp
              rw [this]; exact Q.zero_mem
            · exact htQ (Ideal.subset_span (Finset.mem_coe.mpr (List.mem_toFinset.mpr
                (List.mem_map_of_mem (f := π) hz'))))
          have hcomap_eq : Q.comap π = IsLocalRing.maximalIdeal B := huniq _ hQp_prime hann_le hxs_Q
          have hQ_max : Q.IsMaximal :=
            isMaximal_of_comap_isMaximal π Ideal.Quotient.mk_surjective
              (hcomap_eq ▸ IsLocalRing.maximalIdeal.isMaximal B)
          rw [IsLocalRing.eq_maximalIdeal hQ_max]
      have hdim_le : (IsLocalRing.maximalIdeal (B ⧸ p)).primeHeight ≤ xs.length := by
        have h1 := kht_finset t.card t le_rfl (IsLocalRing.maximalIdeal (B ⧸ p)) hm_min
        have h2 : t.card ≤ xs.length := by
          calc t.card = (xs.map π).toFinset.card := rfl
            _ ≤ (xs.map π).length := List.toFinset_card_le _
            _ = xs.length := List.length_map _
        exact h1.trans (Nat.cast_le.mpr h2)
      have hdepth_le : (IsLocalRing.depth (ModuleCat.of B M) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ p) :=
        depth_le_ringKrullDim_quotient p hp
      rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim] at hdepth_le
      have hcontra : (((xs.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((xs.length : ℕ∞) : WithBot ℕ∞) :=
        (WithBot.coe_le_coe.mpr hdepth).trans (hdepth_le.trans (WithBot.coe_le_coe.mpr hdim_le))
      have hcontra' : xs.length + 1 ≤ xs.length := by exact_mod_cast hcontra
      omega
    refine ⟨hx_reg, ?_⟩
    let M' := M ⧸ (Ideal.span {x} • (⊤ : Submodule B M))
    haveI : Nontrivial M' := by
      refine Submodule.Quotient.nontrivial_of_lt_top _ (lt_top_iff_ne_top.mpr ?_)
      intro htop
      have hbot : (⊤ : Submodule B M) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) ⊤
          (Module.Finite.fg_top) htop.symm.le
          (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]; exact hxm0)
      obtain ⟨m₁, m₂, hmne⟩ := exists_pair_ne M
      have h1 : m₁ ∈ (⊥ : Submodule B M) := hbot ▸ trivial
      have h2 : m₂ ∈ (⊥ : Submodule B M) := hbot ▸ trivial
      exact hmne (h1.trans h2.symm)
    have hdepth' : (xs.length : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of B M') :=
      depth_quotient_ge_of_isSMulRegular hx_reg (by simpa using hdepth)
    refine ih (M := M') (fun y hy => hxm y (List.mem_cons_of_mem x hy)) hdepth' ?_
    intro P hP hann hxsP
    refine huniq P hP ?_ ?_
    · refine le_trans ?_ hann
      intro a ha
      rw [Submodule.mem_annihilator] at ha ⊢
      intro y _
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change Submodule.Quotient.mk (a • m) = 0
      rw [ha m trivial, Submodule.Quotient.mk_zero]
    · intro z hz
      rcases List.mem_cons.mp hz with hzx | hz'
      · rw [hzx]
        apply hann
        rw [Submodule.mem_annihilator]
        intro y _
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change Submodule.Quotient.mk (x • m) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) trivial
      · exact hxsP z hz'

end AssocDepth


lemma exists_sop_of_isNoetherianLocal (A : Type) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] {d : ℕ} (hd : ringKrullDim A = (d : ℕ∞)) :
    ∃ xs : List A, xs.length = d ∧
      (∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal A) ∧
      (∀ P : Ideal A, P.IsPrime → Ideal.ofList xs ≤ P → P = IsLocalRing.maximalIdeal A) := by
  classical
  have hmA_ht : (IsLocalRing.maximalIdeal A).height = d := by
    have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [hd] at h1
    exact WithBot.coe_eq_coe.mp h1
  obtain ⟨J, hJm, hJrank, hJht⟩ :=
    exists_spanRank_le_and_le_height_of_le_height (IsLocalRing.maximalIdeal A) d hmA_ht.ge
  have hex_s : ∃ s : Finset A, s.card ≤ d ∧ Ideal.span (s : Set A) = J := by
    obtain ⟨s, hs_card, hs_span⟩ := Submodule.exists_span_set_card_eq_spanRank (M := A) J
    have hs_fin : s.Finite := by
      rw [← Cardinal.lt_aleph0_iff_set_finite, hs_card]
      exact lt_of_le_of_lt hJrank (Cardinal.nat_lt_aleph0 d)
    refine ⟨hs_fin.toFinset, ?_, by simpa using hs_span⟩
    have hc : (hs_fin.toFinset.card : Cardinal) ≤ d := by
      have heq : (hs_fin.toFinset.card : Cardinal) = Cardinal.mk s := by
        rw [← Cardinal.mk_coe_finset]
        exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun x => Set.Finite.mem_toFinset hs_fin))
      rw [heq, hs_card]
      exact hJrank
    exact_mod_cast hc
  obtain ⟨sA, hsA_card, hsA_span⟩ := hex_s
  let xs : List A := sA.toList
  have hxs_mem : ∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal A := fun x hx =>
    hJm (hsA_span ▸ Ideal.subset_span (Finset.mem_toList.mp hx))
  have hxs_span : Ideal.ofList xs = J := by
    rw [← hsA_span]
    apply le_antisymm
    · rw [Ideal.ofList, Ideal.span_le]
      intro a ha
      exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_toList.mp ha))
    · rw [Ideal.span_le]
      intro a ha
      exact Ideal.subset_span (Finset.mem_toList.mpr ha)
  have hJ_uniq : ∀ P : Ideal A, P.IsPrime → J ≤ P → P = IsLocalRing.maximalIdeal A := by
    intro P hP hJP
    haveI : P.IsPrime := hP
    haveI : FiniteRingKrullDim A := finiteRingKrullDim_of_isNoetherianLocal A
    have hP_ht : P.primeHeight = ringKrullDim A := by
      apply le_antisymm Ideal.primeHeight_le_ringKrullDim
      rw [hd]
      exact WithBot.coe_le_coe.mpr (hJht.trans (by
        rw [← Ideal.height_eq_primeHeight]
        exact Ideal.height_mono hJP))
    exact (Ideal.primeHeight_eq_ringKrullDim_iff).mp hP_ht
  have hxs_len : xs.length = d := by
    have hle : xs.length ≤ d := by simpa [xs] using hsA_card
    have hm_min : IsLocalRing.maximalIdeal A ∈ (Ideal.span (sA : Set A)).minimalPrimes := by
      rw [hsA_span]
      refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, hJm⟩, ?_⟩
      rintro P ⟨hP, hJP⟩ _
      rw [hJ_uniq P hP hJP]
    have hge : (d : ℕ∞) ≤ sA.card := by
      rw [← hmA_ht, Ideal.height_eq_primeHeight]
      exact kht_finset sA.card sA le_rfl (IsLocalRing.maximalIdeal A) hm_min
    have hge_nat : d ≤ xs.length := by
      have : d ≤ sA.card := by exact_mod_cast hge
      simpa [xs] using this
    omega
  exact ⟨xs, hxs_len, hxs_mem, fun P hP hle => hJ_uniq P hP (hxs_span ▸ hle)⟩


lemma height_one_prime_isPrincipal_of_ufd {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {q₁ : Ideal A} [q₁.IsPrime]
    (hpos : ⊥ < q₁) (hmin : ∀ r : Ideal A, r.IsPrime → ⊥ < r → r ≤ q₁ → r = q₁) :
    ∃ a : A, q₁ = Ideal.span {a} := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hpos)
  obtain ⟨fs, hfs_prime, hfs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors x hx0
  have hprod_mem : fs.prod ∈ q₁ := by
    obtain ⟨u, hu⟩ := hfs_assoc
    have : fs.prod = x * (u⁻¹ : Aˣ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact q₁.mul_mem_right _ hx
  have hmem_factor : ∀ (s : Multiset A), s.prod ∈ q₁ → ∃ a ∈ s, a ∈ q₁ := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro h1
      rw [Multiset.prod_zero] at h1
      exact absurd (Ideal.eq_top_of_isUnit_mem q₁ h1 isUnit_one) (Ideal.IsPrime.ne_top inferInstance)
    | @cons a s ih =>
      intro hprod
      rw [Multiset.prod_cons] at hprod
      rcases Ideal.IsPrime.mem_or_mem inferInstance hprod with ha | hs
      · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
      · obtain ⟨b, hbs, hbq⟩ := ih hs
        exact ⟨b, Multiset.mem_cons_of_mem hbs, hbq⟩
  obtain ⟨a, ha_fs, ha_q1⟩ := hmem_factor fs hprod_mem
  have ha_prime : Prime a := hfs_prime a ha_fs
  have hspan_prime : (Ideal.span {a}).IsPrime :=
    (Ideal.span_singleton_prime ha_prime.ne_zero).mpr ha_prime
  have hspan_pos : ⊥ < Ideal.span {a} := by
    rw [bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact ha_prime.ne_zero
  have hspan_le : Ideal.span {a} ≤ q₁ := (Ideal.span_singleton_le_iff_mem q₁).mpr ha_q1
  exact ⟨a, (hmin (Ideal.span {a}) hspan_prime hspan_pos hspan_le).symm⟩


end B71
end

section

open IsLocalRing ModuleCat CategoryTheory
open scoped Pointwise

namespace S2

attribute [local instance] Classical.propDecidable

lemma isDomain_of_isRegularLocalRing (B : Type) [CommRing B] [IsRegularLocalRing B] :
    IsDomain B :=
  B43.isDomain_of_isRegularLocalRing_aux (Module.finrank (ResidueField B) (CotangentSpace B)) rfl

private lemma hasFinFreeRes_lift_of_regular_zero
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {x : B} (hxm : x ∈ maximalIdeal B)
    (L : Type) [AddCommGroup L] [Module B L] [Module.Finite B L]
    (hxL : IsSMulRegular L x) {chi : ℤ}
    (hres : B81.HasFinFreeRes (B ⧸ Ideal.span {x}) (B81.ModSpan x L) 0 chi) :
    B81.HasFinFreeRes B L 0 chi := by
    cases hres with
    | base _ r e =>
      let Bbar := B ⧸ Ideal.span {x}
      let mkx : B →+* Bbar := Ideal.Quotient.mk (Ideal.span {x})
      let qL : L →ₗ[B] B81.ModSpan x L := Submodule.mkQ (Ideal.span {x} • (⊤ : Submodule B L))
      have hlift : ∀ i : Fin r, ∃ v : L, qL v = e.symm (Pi.single i (1 : Bbar)) :=
        fun i => Submodule.mkQ_surjective _ _
      choose v hv using hlift
      let φ : (Fin r → B) →ₗ[B] L := Fintype.linearCombination B v
      have hφ_apply : ∀ c : Fin r → B, φ c = ∑ i : Fin r, c i • v i := fun c => by
        simp [φ, Fintype.linearCombination_apply, Finsupp.sum_fintype]
      have hqφ : ∀ c : Fin r → B, e (qL (φ c)) = fun i => mkx (c i) := fun c => by
        rw [hφ_apply, map_sum, map_sum]
        ext j
        simp only [Finset.sum_apply]
        have hterm : ∀ i : Fin r,
            e (qL (c i • v i)) j = mkx (c i) * (Pi.single i (1 : Bbar) : Fin r → Bbar) j := fun i => by
          rw [map_smul, hv i, ← algebraMap_smul Bbar (c i) (e.symm (Pi.single i (1 : Bbar))),
            map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
          rfl
        simp_rw [hterm, Pi.single_apply]
        simp
      have hφ_surj : Function.Surjective φ := by
        rw [← LinearMap.range_eq_top, ← top_le_iff]
        refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal B)
          Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
        intro y _
        have hc : ∀ i : Fin r, ∃ a : B, mkx a = e (qL y) i :=
          fun i => Ideal.Quotient.mk_surjective _
        choose c hc using hc
        have hdiff_q : qL (y - φ c) = 0 := by
          apply e.injective
          rw [map_sub, map_sub, hqφ c, map_zero]
          ext i
          simp [hc i]
        have hdiff_mem : y - φ c ∈ Ideal.span {x} • (⊤ : Submodule B L) :=
          (Submodule.Quotient.mk_eq_zero _).mp hdiff_q
        have hspan_le : Ideal.span {x} ≤ maximalIdeal B :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
        have hy_eq : y = φ c + (y - φ c) := by abel
        rw [hy_eq]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self φ c)
          (Submodule.smul_mono_left hspan_le hdiff_mem)
      have hN_bot : LinearMap.ker φ = ⊥ := by
        let N := LinearMap.ker φ
        have hN_le : N ≤ maximalIdeal B • N := by
          intro c hc
          have hqc : e (qL (φ c)) = 0 := by rw [LinearMap.mem_ker.mp hc, map_zero, map_zero]
          rw [hqφ c] at hqc
          have hdiv : ∀ i : Fin r, ∃ d : B, c i = x * d := fun i => by
            have hi : mkx (c i) = 0 := congrFun hqc i
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi
            exact hi
          choose d hd using hdiv
          have hcd : c = x • d := funext hd
          have hφd : d ∈ N := by
            rw [LinearMap.mem_ker]
            apply hxL
            change x • φ d = x • 0
            rw [← map_smul, ← hcd, LinearMap.mem_ker.mp hc, smul_zero]
          rw [hcd]
          exact Submodule.smul_mem_smul hxm hφd
        exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal B) N
          (IsNoetherian.noetherian N) hN_le (IsLocalRing.maximalIdeal_le_jacobson ⊥)
      exact B81.HasFinFreeRes.base L r
        (LinearEquiv.ofBijective φ ⟨LinearMap.ker_eq_bot.mp hN_bot, hφ_surj⟩).symm

private lemma hasFinFreeRes_lift_of_regular_step
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {x : B} (hxm : x ∈ maximalIdeal B) (hxB : IsSMulRegular B x)
    (L : Type) [AddCommGroup L] [Module B L] [Module.Finite B L]
    (hxL : IsSMulRegular L x) {k : ℕ} {chi : ℤ}
    (ih : ∀ (N : Type) [AddCommGroup N] [Module B N] [Module.Finite B N],
      IsSMulRegular N x → ∀ {chi' : ℤ},
      B81.HasFinFreeRes (B ⧸ Ideal.span {x}) (B81.ModSpan x N) k chi' →
      B81.HasFinFreeRes B N k chi')
    (hres : B81.HasFinFreeRes (B ⧸ Ideal.span {x}) (B81.ModSpan x L) (k + 1) chi) :
    B81.HasFinFreeRes B L (k + 1) chi := by
    cases hres with
    | step _ _ chi' r fbar hfbar hkbar =>
      let Bbar := B ⧸ Ideal.span {x}
      let mkx : B →+* Bbar := Ideal.Quotient.mk (Ideal.span {x})
      let qL : L →ₗ[B] B81.ModSpan x L := Submodule.mkQ (Ideal.span {x} • (⊤ : Submodule B L))
      have hlift : ∀ i : Fin r, ∃ v : L, qL v = fbar (Pi.single i (1 : Bbar)) :=
        fun i => Submodule.mkQ_surjective _ _
      choose v hv using hlift
      let φ : (Fin r → B) →ₗ[B] L := Fintype.linearCombination B v
      have hφ_apply : ∀ c : Fin r → B, φ c = ∑ i : Fin r, c i • v i := fun c => by
        simp [φ, Fintype.linearCombination_apply, Finsupp.sum_fintype]
      have hqφ : ∀ c : Fin r → B, qL (φ c) = fbar (fun i => mkx (c i)) := fun c => by
        rw [hφ_apply, map_sum]
        have hsum : (fun i : Fin r => mkx (c i)) =
            ∑ i : Fin r, mkx (c i) • (Pi.single i (1 : Bbar) : Fin r → Bbar) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hsum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hv i, map_smul, ← algebraMap_smul Bbar (c i)]
        rfl
      have hφ_surj : Function.Surjective φ := by
        rw [← LinearMap.range_eq_top, ← top_le_iff]
        refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal B)
          Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
        intro y _
        obtain ⟨cbar, hcbar⟩ := hfbar (qL y)
        have hc : ∀ i : Fin r, ∃ a : B, mkx a = cbar i :=
          fun i => Ideal.Quotient.mk_surjective _
        choose c hc using hc
        have hceq : (fun i => mkx (c i)) = cbar := funext hc
        have hdiff_q : qL (y - φ c) = 0 := by
          rw [map_sub, hqφ c, hceq, hcbar, sub_self]
        have hdiff_mem : y - φ c ∈ Ideal.span {x} • (⊤ : Submodule B L) :=
          (Submodule.Quotient.mk_eq_zero _).mp hdiff_q
        have hspan_le : Ideal.span {x} ≤ maximalIdeal B :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
        have hy_eq : y = φ c + (y - φ c) := by abel
        rw [hy_eq]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self φ c)
          (Submodule.smul_mono_left hspan_le hdiff_mem)
      let N := LinearMap.ker φ
      haveI : Module.Finite B N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
      have hxF : IsSMulRegular (Fin r → B) x := fun u w huw => by
        ext i; exact hxB (congrFun huw i)
      have hxN : IsSMulRegular N x := IsSMulRegular.submodule N x hxF
      let α₀ : N →ₗ[B] LinearMap.ker fbar :=
        { toFun := fun u => ⟨fun i => mkx (u.1 i), by
            rw [LinearMap.mem_ker, ← hqφ u.1, LinearMap.mem_ker.mp u.2, map_zero]⟩
          map_add' := fun u₁ u₂ => Subtype.ext (by ext i; simp)
          map_smul' := fun r₀ u => Subtype.ext (by ext i; exact map_mul mkx r₀ (u.1 i)) }
      have hα₀_ker : Ideal.span {x} • (⊤ : Submodule B N) ≤ LinearMap.ker α₀ := by
        intro u hu
        rw [B81.mem_span_singleton_smul_top] at hu
        obtain ⟨w, rfl⟩ := hu
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        ext i
        change mkx (x * w.1 i) = 0
        have hx0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [map_mul, hx0, zero_mul]
      let αR : B81.ModSpan x N →ₗ[B] LinearMap.ker fbar := Submodule.liftQ _ α₀ hα₀_ker
      have hαR_bij : Function.Bijective αR := by
        constructor
        · intro z₁ z₂ h12
          obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
          obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
          rw [Submodule.Quotient.eq, B81.mem_span_singleton_smul_top]
          have hdiv : ∀ i : Fin r, ∃ d : B, (u₁ - u₂).1 i = x * d := fun i => by
            have hi : mkx (u₁.1 i) = mkx (u₂.1 i) := congrFun (congrArg Subtype.val h12) i
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
              Ideal.mem_span_singleton] at hi
            exact hi
          choose d hd using hdiv
          have hud : (u₁ - u₂).1 = x • d := funext hd
          have hdN : d ∈ N := by
            rw [LinearMap.mem_ker]
            apply hxL
            change x • φ d = x • 0
            rw [← map_smul, ← hud, LinearMap.mem_ker.mp (u₁ - u₂).2, smul_zero]
          exact ⟨⟨d, hdN⟩, Subtype.ext hud.symm⟩
        · rintro ⟨cbar, hcbar⟩
          have hc : ∀ i : Fin r, ∃ a : B, mkx a = cbar i :=
            fun i => Ideal.Quotient.mk_surjective _
          choose c hc using hc
          have hceq : (fun i => mkx (c i)) = cbar := funext hc
          have hqc0 : qL (φ c) = 0 := by rw [hqφ c, hceq, LinearMap.mem_ker.mp hcbar]
          have hcmem : φ c ∈ Ideal.span {x} • (⊤ : Submodule B L) :=
            (Submodule.Quotient.mk_eq_zero _).mp hqc0
          rw [B81.mem_span_singleton_smul_top] at hcmem
          obtain ⟨y, hy⟩ := hcmem
          obtain ⟨g, rfl⟩ := hφ_surj y
          have huN : c - x • g ∈ N := by
            rw [LinearMap.mem_ker, map_sub, map_smul, hy, sub_self]
          refine ⟨Submodule.Quotient.mk ⟨c - x • g, huN⟩, ?_⟩
          apply Subtype.ext
          ext i
          change mkx (c i - x * g i) = cbar i
          have hx0 : mkx x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [map_sub, map_mul, hx0, zero_mul, sub_zero, hc i]
      have hkbar' : B81.HasFinFreeRes Bbar (B81.ModSpan x N) k chi' := by
        let α : B81.ModSpan x N →ₗ[Bbar] LinearMap.ker fbar :=
          B81.linearMapExtendQuot (Ideal.span {x}) αR
        have hα_bij : Function.Bijective α := hαR_bij
        exact B81.hasFinFreeRes_of_equiv hkbar (LinearEquiv.ofBijective α hα_bij)
      have hkN : B81.HasFinFreeRes B N k chi' := ih N hxN hkbar'
      exact B81.HasFinFreeRes.step L k chi' r φ hφ_surj hkN

/-- Lift a finite free resolution from `L / xL` over `B / (x)` to `L` over `B` when `x ∈ m_B`
    is regular on both `B` and `L`. -/
lemma hasFinFreeRes_lift_of_regular :
    ∀ (k : ℕ) {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
      {x : B} (_ : x ∈ maximalIdeal B) (_ : IsSMulRegular B x)
      (L : Type) [AddCommGroup L] [Module B L] [Module.Finite B L]
      (_ : IsSMulRegular L x) {chi : ℤ},
      B81.HasFinFreeRes (B ⧸ Ideal.span {x}) (B81.ModSpan x L) k chi →
      B81.HasFinFreeRes B L k chi
  | 0, _, _, _, _, _, hxm, _, L, _, _, _, hxL, _, hres =>
    hasFinFreeRes_lift_of_regular_zero hxm L hxL hres
  | k + 1, _, _, _, _, _, hxm, hxB, L, _, _, _, hxL, _, hres =>
    hasFinFreeRes_lift_of_regular_step hxm hxB L hxL
      (fun N _ _ _ hxN _ hr => hasFinFreeRes_lift_of_regular k hxm hxB N hxN hr) hres

/-- Auslander-Buchsbaum-Serre (forward): over a regular local ring `B` of dimension `d`,
    every finitely generated `B`-module `M` has a finite free resolution of length `d`. -/
lemma regularLocal_hasFinFreeRes :
    ∀ (d : ℕ) {B : Type} [CommRing B] [IsRegularLocalRing B],
      Module.finrank (ResidueField B) (CotangentSpace B) = d →
      ∀ (M : Type) [AddCommGroup M] [Module B M] [Module.Finite B M],
        ∃ chi : ℤ, B81.HasFinFreeRes B M d chi
  | 0, B, _, _, hcot, M, _, _, _ => by
    have hfield : IsField B := (IsLocalRing.finrank_cotangentSpace_eq_zero_iff).mp hcot
    letI : Field B := hfield.toField
    let b := Module.finBasis B M
    exact ⟨Module.finrank B M, B81.HasFinFreeRes.base M (Module.finrank B M) b.equivFun⟩
  | d + 1, B, _, _, hcot, M, _, _, _ => by
    haveI : IsDomain B := isDomain_of_isRegularLocalRing B
    have hdimB : ringKrullDim B = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.reg, hcot]
    obtain ⟨x, hxm, hx_sq, hx_min⟩ :=
      B43.exists_mem_maximal_not_sq_not_minimalPrimes hcot hdimB
    have hx0 : x ≠ 0 := fun h0 => hx_sq (h0 ▸ Submodule.zero_mem _)
    have hxB : IsSMulRegular B x := fun _ _ h => mul_left_cancel₀ hx0 h
    let I : Ideal B := Ideal.span {x}
    have hI_le : I ≤ maximalIdeal B := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
    letI : IsLocalRing (B ⧸ I) := B43.quotient_isLocalRing_of_le_maximalIdeal I hI_le
    obtain ⟨hregBbar, hcotBbar⟩ :=
      B43.isRegularLocalRing_quotient_of_not_mem_sq hcot hxm hx_sq hx_min
    letI : IsRegularLocalRing (B ⧸ I) := hregBbar
    obtain ⟨m, f, hf_surj⟩ := Module.Finite.exists_fin' B M
    let K := LinearMap.ker f
    haveI : Module.Finite B K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have hxF : IsSMulRegular (Fin m → B) x := fun u w huw => by
      ext i; exact hxB (congrFun huw i)
    have hxK : IsSMulRegular K x := IsSMulRegular.submodule K x hxF
    haveI : Module.Finite B (B81.ModSpan x K) :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    haveI : Module.Finite (B ⧸ I) (B81.ModSpan x K) :=
      Module.Finite.of_restrictScalars_finite B (B ⧸ I) (B81.ModSpan x K)
    obtain ⟨chi, hres_bar⟩ := regularLocal_hasFinFreeRes d hcotBbar (B81.ModSpan x K)
    have hresK : B81.HasFinFreeRes B K d chi :=
      hasFinFreeRes_lift_of_regular d hxm hxB K hxK hres_bar
    exact ⟨(m : ℤ) - chi, B81.HasFinFreeRes.step M d chi m f hf_surj hresK⟩

end S2
end

section

open IsLocalRing ModuleCat CategoryTheory Abelian

namespace S3

attribute [local instance] Classical.propDecidable

noncomputable def localization_at_maximal_ringEquiv {A : Type} [CommRing A] [IsLocalRing A]
    (m : Ideal A) [m.IsPrime] (hm : m.IsMaximal) :
    Localization.AtPrime m ≃+* A := by
  have hm_eq : m = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal hm
  have hunits : ∀ x : m.primeCompl, IsUnit (x : A) := fun x => by
    have hx : (x : A) ∉ IsLocalRing.maximalIdeal A := hm_eq ▸ x.2
    exact IsLocalRing.not_mem_maximalIdeal.mp hx
  haveI : IsLocalization m.primeCompl A :=
    { map_units' := fun x => by simpa using hunits x
      surj' := fun a => ⟨⟨a, 1⟩, by simp⟩
      exists_of_eq := fun {x y} h => ⟨1, by simpa using h⟩ }
  exact (IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) A).toRingEquiv

lemma isGorensteinLocalRing_of_isGorensteinRing_local (A : Type) [CommRing A]
    [IsLocalRing A] [IsGorensteinRing A] :
    IsGorensteinLocalRing A := by
  let m := IsLocalRing.maximalIdeal A
  have hm : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
  haveI : m.IsPrime := hm.isPrime
  haveI : IsGorensteinLocalRing (Localization.AtPrime m) :=
    IsGorensteinRing.localization_maximal_isGorensteinLocalRing m hm
  exact B65.isGorensteinLocalRing_of_ringEquiv (localization_at_maximal_ringEquiv m hm)

/-- Converse of Rees's Lemma: `Ext^{k+2}_B(N, B) = 0 → Ext^{k+1}_C(N, C) = 0`
    when `C = B ⧸ (fB)` and `fB` is `B`-regular. -/
lemma rees_ext_vanish_converse {B C : Type} [CommRing B] [CommRing C] [Algebra B C]
    (fB : B) (hf : ∀ b : B, fB * b = 0 → b = 0)
    (hsurj : Function.Surjective (algebraMap B C))
    (hker_alg : RingHom.ker (algebraMap B C) = Ideal.span {fB}) :
    ∀ (k : ℕ) (N : Type) [AddCommGroup N] [Module C N] [Module B N] [IsScalarTower B C N],
      Subsingleton (Abelian.Ext.{0} (of.{0} B N) (of.{0} B B) (k + 2)) →
      Subsingleton (Abelian.Ext.{0} (of.{0} C N) (of.{0} C C) (k + 1)) := by
  intro k
  let μB : B →ₗ[B] B := fB • LinearMap.id
  let πB : B →ₗ[B] C := Algebra.linearMap B C
  have hμB_inj : Function.Injective μB := fun a b h => by
    have : fB * (a - b) = 0 := by
      have h' : fB * a = fB * b := h
      rw [mul_sub, h', sub_self]
    exact sub_eq_zero.mp (hf _ this)
  have hkerB : LinearMap.range μB = LinearMap.ker πB := by
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      have hmem : fB * x ∈ RingHom.ker (algebraMap B C) := by
        rw [hker_alg]; exact Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_singleton fB))
      exact hmem
    · intro hb
      have hmem : b ∈ RingHom.ker (algebraMap B C) := hb
      rw [hker_alg, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
  let SB := B65.mkSES μB πB (by
    apply LinearMap.ext; intro b
    have : μB b ∈ LinearMap.ker πB := by rw [← hkerB]; exact ⟨b, rfl⟩
    exact this)
  have hSB : SB.ShortExact := B65.mkSES_shortExact μB πB hμB_inj hsurj hkerB
  have hfB_zero : algebraMap B C fB = 0 := by
    have : fB ∈ RingHom.ker (algebraMap B C) := by
      rw [hker_alg]; exact Ideal.subset_span (Set.mem_singleton fB)
    exact this
  have hd_surj : ∀ (M : Type) [AddCommGroup M] [Module C M] [Module B M] [IsScalarTower B C M]
      (e : Abelian.Ext.{0} (of.{0} B M) (of.{0} B B) 1),
      ∃ φ : M →ₗ[B] C,
        (Abelian.Ext.mk₀ (ofHom (R := B) φ)).comp hSB.extClass (zero_add 1) = e := by
    intro M _ _ _ _ e
    have hcomp0 : e.comp (Abelian.Ext.mk₀ SB.f) (add_zero 1) = 0 := by
      have hcomm := B65.ext_smul_comm fB (of.{0} B M) (of.{0} B B) 1 e
      have hLHS : e.comp (Abelian.Ext.mk₀ SB.f) (add_zero 1) =
          e.comp (Abelian.Ext.mk₀ (ofHom (fB • (LinearMap.id : B →ₗ[B] B)))) (add_zero 1) := rfl
      rw [hLHS, ← hcomm]
      have hμM : fB • (LinearMap.id : M →ₗ[B] M) = 0 := by
        ext x
        simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply]
        rw [← algebraMap_smul C fB x, hfB_zero, zero_smul]
      rw [hμM]
      have h0 : ofHom (R := B) (0 : M →ₗ[B] M) = 0 := rfl
      rw [h0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
    obtain ⟨α, hα⟩ := Abelian.Ext.covariant_sequence_exact₁ (of.{0} B M) hSB e hcomp0 (zero_add 1)
    obtain ⟨fhom, rfl⟩ := (Abelian.Ext.mk₀_bijective (of.{0} B M) (of.{0} B C)).surjective α
    exact ⟨fhom.hom, hα⟩
  have hd_zero : ∀ (M : Type) [AddCommGroup M] [Module C M] [Module B M] [IsScalarTower B C M]
      (φ : M →ₗ[B] C),
      (Abelian.Ext.mk₀ (ofHom (R := B) φ)).comp hSB.extClass (zero_add 1) = 0 → φ = 0 := by
    intro M _ _ _ _ φ h0
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ (of.{0} B M) hSB
      (Abelian.Ext.mk₀ (ofHom (R := B) φ)) (zero_add 1) h0
    let θ : M →ₗ[B] B := (Abelian.Ext.homEquiv₀ x₂).hom
    have hθ0 : θ = 0 := by
      ext m
      apply hf
      change fB * θ m = 0
      rw [← smul_eq_mul, ← map_smul, ← algebraMap_smul C fB m, hfB_zero, zero_smul, map_zero]
    have hx₂0 : x₂ = 0 := by
      rw [← Abelian.Ext.mk₀_homEquiv₀_apply x₂]
      have : Abelian.Ext.homEquiv₀ x₂ = ofHom (R := B) θ := rfl
      rw [this, hθ0]
      have h0hom : ofHom (R := B) (0 : M →ₗ[B] B) = 0 := rfl
      rw [h0hom, Abelian.Ext.mk₀_zero]
    rw [hx₂0, Abelian.Ext.zero_comp] at hx₂
    have hhom0 : ofHom (R := B) φ = 0 :=
      (Abelian.Ext.mk₀_bijective (of.{0} B M) (of.{0} B C)).1
        (by rw [← hx₂, Abelian.Ext.mk₀_zero])
    exact congrArg ModuleCat.Hom.hom hhom0
  induction k with
  | zero =>
    intro N _ _ _ _ hN2
    let F := N →₀ C
    let gC : F →ₗ[C] N := Finsupp.linearCombination C id
    have hgC : Function.Surjective gC := fun x =>
      ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    let K := LinearMap.ker gC
    haveI : Projective (of.{0} C F) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis N C F)
    rw [B65.ext1_subsingleton_iff (Y := C) K.subtype gC Subtype.val_injective hgC
      (by ext y; simp [K])]
    intro φC
    let fB' : K →ₗ[B] F :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let gB' : F →ₗ[B] N := gC.restrictScalars B
    let SN := B65.mkSES fB' gB' (by ext x; exact x.2)
    have hSN : SN.ShortExact := B65.mkSES_shortExact fB' gB' Subtype.val_injective hgC (by
      ext y; simp [fB', gB', K])
    let φB : K →ₗ[B] C := φC.restrictScalars B
    let e : Abelian.Ext.{0} (of.{0} B K) (of.{0} B B) 1 :=
      (Abelian.Ext.mk₀ (ofHom (R := B) φB)).comp hSB.extClass (zero_add 1)
    have he0 : hSN.extClass.comp e (add_comm 1 1) = 0 := hN2.elim _ _
    obtain ⟨e', he'⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSN (of.{0} B B) e (add_comm 1 1) he0
    obtain ⟨ψB, hψB⟩ := hd_surj F e'
    let ψC : F →ₗ[C] C :=
      { toFun := ψB
        map_add' := map_add ψB
        map_smul' := fun c x => by
          obtain ⟨b, rfl⟩ := hsurj c
          rw [RingHom.id_apply, algebraMap_smul, algebraMap_smul, map_smul] }
    refine ⟨ψC, ?_⟩
    have hcomp_eq : (Abelian.Ext.mk₀ (ofHom (R := B) (ψB.comp fB' - φB))).comp
        hSB.extClass (zero_add 1) = 0 := by
      apply add_right_cancel
        (b := (Abelian.Ext.mk₀ (ofHom (R := B) φB)).comp hSB.extClass (zero_add 1))
      rw [zero_add, ← CategoryTheory.Abelian.Ext.add_comp, ← CategoryTheory.Abelian.Ext.mk₀_add]
      have hadd : ofHom (R := B) (ψB.comp fB' - φB) + ofHom (R := B) φB =
          ofHom (R := B) fB' ≫ ofHom (R := B) ψB := by
        ext x; exact sub_add_cancel (ψB (fB' x)) (φB x)
      have hfSN : Abelian.Ext.mk₀ (ofHom (R := B) fB') = Abelian.Ext.mk₀ SN.f := rfl
      rw [hadd, ← CategoryTheory.Abelian.Ext.mk₀_comp_mk₀_assoc, hfSN, hψB, he']
    have hdiff0 := hd_zero K (ψB.comp fB' - φB) hcomp_eq
    ext x
    exact sub_eq_zero.mp (congrArg (fun l => l x) hdiff0)
  | succ k ih =>
    intro N _ _ _ _ hN
    let F := N →₀ C
    let gC : F →ₗ[C] N := Finsupp.linearCombination C id
    have hgC : Function.Surjective gC := fun x =>
      ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    let K := LinearMap.ker gC
    let SC := B65.mkSES K.subtype gC (by ext x; exact x.2)
    have hSC : SC.ShortExact := B65.mkSES_shortExact K.subtype gC Subtype.val_injective hgC
      (by ext y; simp [K])
    haveI : Projective SC.X₂ :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Basis N C F)
    let fB' : K →ₗ[B] F :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let gB' : F →ₗ[B] N := gC.restrictScalars B
    let SN := B65.mkSES fB' gB' (by ext x; exact x.2)
    have hSN : SN.ShortExact := B65.mkSES_shortExact fB' gB' Subtype.val_injective hgC
      (by ext y; simp [fB', gB', K])
    have hF2 : Subsingleton (Abelian.Ext.{0} (of.{0} B F) (of.{0} B B) (k + 2)) :=
      B65.ext_free_quot_vanish fB hf hsurj hker_alg N (k + 2) (by omega)
    have hKB : Subsingleton (Abelian.Ext.{0} (of.{0} B K) (of.{0} B B) (k + 2)) := by
      refine ⟨fun a b => ?_⟩
      suffices hz : ∀ z : Abelian.Ext.{0} (of.{0} B K) (of.{0} B B) (k + 2), z = 0 by
        rw [hz a, hz b]
      intro z
      have hz0 : hSN.extClass.comp z (show 1 + (k + 2) = k + 3 by omega) = 0 := hN.elim _ _
      obtain ⟨w, hw⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSN (of.{0} B B) z
        (show 1 + (k + 2) = k + 3 by omega) hz0
      have hw0 : w = 0 := hF2.elim w 0
      rw [← hw, hw0, Abelian.Ext.comp_zero]
    have hKC : Subsingleton (Abelian.Ext.{0} (of.{0} C K) (of.{0} C C) (k + 1)) := ih K hKB
    exact (B65.ext_dimShift_succ_subsingleton hSC (of.{0} C C) (k + 1) (Nat.succ_pos k)).mpr hKC

/-- Quotient of a Gorenstein local ring by a regular element in its maximal ideal is Gorenstein local. -/
lemma gorensteinLocal_quotient_regular {A : Type} [CommRing A] [IsGorensteinLocalRing A]
    {x : A} (hxm : x ∈ maximalIdeal A) (hx : IsSMulRegular A x) :
    letI : IsLocalRing (A ⧸ Ideal.span {x}) :=
      B43.quotient_isLocalRing_of_le_maximalIdeal (Ideal.span {x})
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm))
    IsGorensteinLocalRing (A ⧸ Ideal.span {x}) := by
  let I := Ideal.span {x}
  have hI_le : I ≤ maximalIdeal A := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
  let C := A ⧸ I
  letI : IsLocalRing C := B43.quotient_isLocalRing_of_le_maximalIdeal I hI_le
  haveI : IsNoetherianRing C :=
    isNoetherianRing_of_surjective A C (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨n, hn1, hvanish⟩ := B65.gorensteinLocal_ext_fg_vanish (A := A)
  refine ⟨n, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hsurj_k : Function.Surjective (Algebra.linearMap A (ResidueField C)) :=
    (Ideal.Quotient.mk_surjective).comp (Ideal.Quotient.mk_surjective)
  haveI : Module.Finite A (ResidueField C) :=
    Module.Finite.of_surjective (Algebra.linearMap A (ResidueField C)) hsurj_k
  have hA_van : Subsingleton (Abelian.Ext.{0} (of.{0} A (ResidueField C)) (of.{0} A A) (k + 2)) :=
    hvanish (ResidueField C) (k + 2) (by omega)
  exact rees_ext_vanish_converse (B := A) (C := C) x
    (fun b hb => hx (by change x * b = x * 0; rw [hb, mul_zero]))
    Ideal.Quotient.mk_surjective Ideal.mk_ker k (ResidueField C) hA_van

/-- Bass's zero-depth lemma: a Gorenstein local ring `R` of depth 0 (`∃ a ≠ 0, m_R · a = 0`)
    has `Ext^i_R(M, R) = 0` for all `i ≥ 1` and all f.g. `R`-modules `M`, and has Krull dimension 0. -/
lemma gorensteinLocal_zero_depth_selfInjective_and_dim_zero {R : Type} [CommRing R]
    [IsGorensteinLocalRing R] {a : R} (ha0 : a ≠ 0)
    (ha_ann : ∀ x ∈ maximalIdeal R, x * a = 0) :
    (∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (i : ℕ), 1 ≤ i →
      Subsingleton (Abelian.Ext.{0} (of.{0} R M) (of.{0} R R) i)) ∧
    (∀ P : Ideal R, P.IsPrime → P = maximalIdeal R) := by
  let mR := maximalIdeal R
  let ιa : ResidueField R →ₗ[R] R :=
    Submodule.liftQ mR (LinearMap.toSpanSingleton R R a) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact ha_ann x hx)
  have hιa_inj : Function.Injective ιa := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective mR z
    have hra : r * a = 0 := hz
    have hrm : r ∈ mR := by
      by_contra hr_not
      have hu : IsUnit r := IsLocalRing.not_mem_maximalIdeal.mp hr_not
      exact ha0 (hu.mul_left_cancel (by rw [hra, mul_zero]))
    exact (Submodule.Quotient.mk_eq_zero mR).mpr hrm
  let πa : R →ₗ[R] R ⧸ Ideal.span {a} := (Ideal.span {a}).mkQ
  have hker_a : LinearMap.range ιa = LinearMap.ker πa := by
    rw [Submodule.ker_mkQ]
    ext y
    simp only [LinearMap.mem_range, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective mR z
      exact ⟨r, by change r * a = a * r; exact mul_comm r a⟩
    · rintro ⟨r, rfl⟩
      exact ⟨Submodule.Quotient.mk (p := mR) r, by change r * a = a * r; exact mul_comm r a⟩
  let Sa := B65.mkSES ιa πa (by
    apply LinearMap.ext; intro z
    have : ιa z ∈ LinearMap.ker πa := by rw [← hker_a]; exact ⟨z, rfl⟩
    exact this)
  have hSa : Sa.ShortExact := B65.mkSES_shortExact ιa πa hιa_inj (Submodule.mkQ_surjective _) hker_a
  haveI : Projective Sa.X₂ := ModuleCat.projective_of_free (Basis.singleton Unit R)
  haveI : Module.Finite R (R ⧸ Ideal.span {a}) :=
    Module.Finite.of_surjective πa (Submodule.mkQ_surjective _)
  -- Step 1: downward step from m+1 to m (for m ≥ 1)
  have hdown : ∀ (m : ℕ), 1 ≤ m →
      (∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
        Subsingleton (Abelian.Ext.{0} (of.{0} R M) (of.{0} R R) (m + 1))) →
      ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
        Subsingleton (Abelian.Ext.{0} (of.{0} R M) (of.{0} R R) m) := by
    intro m hm hsucc
    obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hk_van : Subsingleton (Abelian.Ext.{0} (of.{0} R (ResidueField R)) (of.{0} R R) (m₀ + 1)) := by
      refine ⟨fun u v => ?_⟩
      suffices hz : ∀ z : Abelian.Ext.{0} (of.{0} R (ResidueField R)) (of.{0} R R) (m₀ + 1), z = 0 by
        rw [hz u, hz v]
      intro z
      have hCa := hsucc (R ⧸ Ideal.span {a})
      have hz0 : hSa.extClass.comp z (add_comm 1 (m₀ + 1)) = 0 := hCa.elim _ _
      obtain ⟨w, hw⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSa (of.{0} R R) z
        (add_comm 1 (m₀ + 1)) hz0
      have hw0 : w = 0 := Abelian.Ext.eq_zero_of_projective w
      rw [← hw, hw0, Abelian.Ext.comp_zero]
    have hprime_van : ∀ P : Ideal R, P.IsPrime → (⊥ : Ideal R) ≤ P →
        Subsingleton (Abelian.Ext.{0} (of.{0} R (R ⧸ P)) (of.{0} R R) (m₀ + 1)) := by
      intro P hP _
      by_cases hPm : P = mR
      · subst hPm; exact hk_van
      · have hlt : P < mR := lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP.ne_top) hPm
        obtain ⟨y, hym, hyP⟩ := SetLike.exists_of_lt hlt
        let μy : (R ⧸ P) →ₗ[R] (R ⧸ P) := y • LinearMap.id
        have hμy_inj : Function.Injective μy := by
          intro z₁ z₂ h12
          obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
          obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
          have hmem : y * (r₁ - r₂) ∈ P := by
            change Ideal.Quotient.mk P (y * r₁) = Ideal.Quotient.mk P (y * r₂) at h12
            rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem] at h12
            exact h12
          rcases hP.mem_or_mem hmem with hy_in | hr_in
          · exact absurd hy_in hyP
          · exact Ideal.Quotient.eq.mpr hr_in
        let Q := (R ⧸ P) ⧸ LinearMap.range μy
        let πy : (R ⧸ P) →ₗ[R] Q := (LinearMap.range μy).mkQ
        let Sy := B65.mkSES μy πy (by
          apply LinearMap.ext; intro z
          exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self μy z))
        have hSy : Sy.ShortExact := B65.mkSES_shortExact μy πy hμy_inj
          (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm
        haveI : Module.Finite R (R ⧸ P) :=
          Module.Finite.of_surjective (Submodule.mkQ P) (Submodule.mkQ_surjective P)
        haveI : Module.Finite R Q :=
          Module.Finite.of_surjective πy (Submodule.mkQ_surjective _)
        letI : Module R (Abelian.Ext.{0} (of.{0} R (R ⧸ P)) (of.{0} R R) (m₀ + 1)) :=
          B65.extRightModule (of.{0} R (R ⧸ P)) (of.{0} R R) (m₀ + 1)
        haveI : Module.Finite R (Abelian.Ext.{0} (of.{0} R (R ⧸ P)) (of.{0} R R) (m₀ + 1)) :=
          B65.ext_fg_of_noetherian (m₀ + 1) (Nat.succ_pos m₀) (R ⧸ P)
        have htop_le : (⊤ : Submodule R (Abelian.Ext.{0} (of.{0} R (R ⧸ P)) (of.{0} R R) (m₀ + 1))) ≤
            mR • (⊤ : Submodule R (Abelian.Ext.{0} (of.{0} R (R ⧸ P)) (of.{0} R R) (m₀ + 1))) := by
          intro z _
          have hQvan := hsucc Q
          have hz0 : hSy.extClass.comp z (add_comm 1 (m₀ + 1)) = 0 := hQvan.elim _ _
          obtain ⟨w, hw⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSy (of.{0} R R) z
            (add_comm 1 (m₀ + 1)) hz0
          let w' : Abelian.Ext.{0} (of.{0} R (R ⧸ P)) (of.{0} R R) (m₀ + 1) := w
          have hw' : (Abelian.Ext.mk₀ (ofHom (y • (LinearMap.id : (R ⧸ P) →ₗ[R] (R ⧸ P))))).comp
              w' (zero_add (m₀ + 1)) = z := hw
          have hcomm := B65.ext_smul_comm y (of.{0} R (R ⧸ P)) (of.{0} R R) (m₀ + 1) w'
          have hzw : z = y • w' := by
            rw [← hw']
            exact hcomm
          rw [hzw]
          exact Submodule.smul_mem_smul hym Submodule.mem_top
        have hbot : (⊤ : Submodule R (Abelian.Ext.{0} (of.{0} R (R ⧸ P)) (of.{0} R R) (m₀ + 1))) = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mR _
            Module.Finite.fg_top htop_le (IsLocalRing.maximalIdeal_le_jacobson ⊥)
        refine ⟨fun u v => ?_⟩
        have hu : u = 0 := (Submodule.eq_bot_iff _).mp hbot u Submodule.mem_top
        have hv : v = 0 := (Submodule.eq_bot_iff _).mp hbot v Submodule.mem_top
        rw [hu, hv]
    intro M _ _ _
    exact B65.prime_filtration_ext (⊥ : Ideal R) (m₀ + 1) hprime_van M
      (fun r hr m => by rw [Ideal.mem_bot.mp hr, zero_smul])
  obtain ⟨n₀, hn₀1, hvan₀⟩ := B65.gorensteinLocal_ext_fg_vanish (A := R)
  have hall1 : ∀ (d : ℕ),
      (∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
        Subsingleton (Abelian.Ext.{0} (of.{0} R M) (of.{0} R R) (d + 1))) →
      ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
        Subsingleton (Abelian.Ext.{0} (of.{0} R M) (of.{0} R R) 1) := by
    intro d
    induction d with
    | zero => exact fun h => h
    | succ d ih => exact fun h => ih (hdown (d + 1) (Nat.succ_pos d) h)
  have h1_van : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      Subsingleton (Abelian.Ext.{0} (of.{0} R M) (of.{0} R R) 1) :=
    hall1 (n₀ - 1) (fun M _ _ _ => by
      have hge : n₀ ≤ (n₀ - 1) + 1 := by omega
      exact hvan₀ M ((n₀ - 1) + 1) hge)
  have hall_pos : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (i : ℕ),
      1 ≤ i → Subsingleton (Abelian.Ext.{0} (of.{0} R M) (of.{0} R R) i) := by
    intro M _ _ _ i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    clear hi
    induction k generalizing M with
    | zero => exact h1_van M
    | succ k ih =>
      obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
      let K := LinearMap.ker f
      haveI : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
      let S := B65.mkSES K.subtype f (by apply LinearMap.ext; intro z; exact z.2)
      have hS : S.ShortExact := B65.mkSES_shortExact K.subtype f Subtype.val_injective hf (by simp [K])
      haveI : Projective S.X₂ := ModuleCat.projective_of_free (Pi.basisFun R (Fin m))
      exact (B65.ext_dimShift_succ_subsingleton hS (of.{0} R R) (k + 1) (Nat.succ_pos k)).mpr (ih K)
  refine ⟨hall_pos, fun P hP => ?_⟩
  refine Classical.byContradiction fun hPm => ?_
  have hlt : P < mR := lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP.ne_top) hPm
  obtain ⟨y, hym, hyP⟩ := SetLike.exists_of_lt hlt
  let μy : (R ⧸ P) →ₗ[R] (R ⧸ P) := y • LinearMap.id
  have hμy_inj : Function.Injective μy := by
    intro z₁ z₂ h12
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
    have hmem : y * (r₁ - r₂) ∈ P := by
      change Ideal.Quotient.mk P (y * r₁) = Ideal.Quotient.mk P (y * r₂) at h12
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem] at h12
      exact h12
    exact Ideal.Quotient.eq.mpr ((hP.mem_or_mem hmem).resolve_left hyP)
  let Q := (R ⧸ P) ⧸ LinearMap.range μy
  let πy : (R ⧸ P) →ₗ[R] Q := (LinearMap.range μy).mkQ
  let Sy := B65.mkSES μy πy (by
    apply LinearMap.ext; intro z
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self μy z))
  have hSy : Sy.ShortExact := B65.mkSES_shortExact μy πy hμy_inj
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm
  haveI : Module.Finite R (R ⧸ P) :=
    Module.Finite.of_surjective (Submodule.mkQ P) (Submodule.mkQ_surjective P)
  haveI : Module.Finite R Q :=
    Module.Finite.of_surjective πy (Submodule.mkQ_surjective _)
  let H := (R ⧸ P) →ₗ[R] R
  have hH_fg : Module.Finite R H := by
    let emb : H →ₗ[R] (R →ₗ[R] R) := LinearMap.lcomp R R P.mkQ
    have hemb_inj : Function.Injective emb := fun φ₁ φ₂ h12 => by
      apply LinearMap.ext; intro z
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective P z
      exact congrArg (fun l => l r) h12
    haveI : Module.Finite R (R →ₗ[R] R) := Module.Finite.linearMap R R R R
    exact Module.Finite.of_injective emb hemb_inj
  have hH_le : (⊤ : Submodule R H) ≤ mR • (⊤ : Submodule R H) := by
    intro φ _
    have hQ1 : Subsingleton (Abelian.Ext.{0} (of.{0} R Q) (of.{0} R R) 1) := h1_van Q
    have h0 : hSy.extClass.comp (Abelian.Ext.mk₀ (ofHom φ)) (add_zero 1) = 0 := hQ1.elim _ _
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSy (of.{0} R R)
      (Abelian.Ext.mk₀ (ofHom φ)) (add_zero 1) h0
    let ψ : H := (Abelian.Ext.homEquiv₀ x₂).hom
    have hφψ : φ = y • ψ := by
      have hmk : Abelian.Ext.mk₀ (ofHom ψ) = x₂ := Abelian.Ext.mk₀_homEquiv₀_apply x₂
      rw [← hmk, Abelian.Ext.mk₀_comp_mk₀] at hx₂
      have heq := congrArg ModuleCat.Hom.hom
        ((Abelian.Ext.mk₀_bijective (of.{0} R (R ⧸ P)) (of.{0} R R)).1 hx₂)
      apply LinearMap.ext; intro z
      have hz : φ z = ψ (y • z) := congrArg (fun l : H => l z) heq.symm
      change φ z = y * ψ z
      rw [hz, map_smul, smul_eq_mul]
    rw [hφψ]
    exact Submodule.smul_mem_smul hym Submodule.mem_top
  have hH_bot : (⊤ : Submodule R H) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mR (⊤ : Submodule R H)
      Module.Finite.fg_top hH_le (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  let φ₀ : H := Submodule.liftQ P (LinearMap.toSpanSingleton R R a) (by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact ha_ann x (le_of_lt hlt hx))
  have hφ₀0 : φ₀ = 0 := (Submodule.eq_bot_iff _).mp hH_bot φ₀ Submodule.mem_top
  have ha_eq0 : a = 0 := by
    have h1 := congrArg (fun l : H => l (Submodule.Quotient.mk (p := P) (1 : R))) hφ₀0
    change (1 : R) * a = 0 at h1
    rwa [one_mul] at h1
  exact ha0 ha_eq0

/-- Every associated prime of a Gorenstein local ring `A` is a minimal prime of `A`. -/
lemma gorensteinLocal_associatedPrimes_minimal {A : Type} [CommRing A] [IsGorensteinLocalRing A]
    {q : Ideal A} (hq : q ∈ associatedPrimes A A) :
    q ∈ minimalPrimes A := by
  haveI : q.IsPrime := hq.1
  let Aq := Localization.AtPrime q
  letI : IsGorensteinLocalRing Aq := B65.gorensteinLocal_localization q
  obtain ⟨a, ha0, ha_ann⟩ := B81.depth_zero_at_associatedPrime hq
  have huniq := (gorensteinLocal_zero_depth_selfInjective_and_dim_zero ha0 ha_ann).2
  refine ⟨⟨hq.1, bot_le⟩, ?_⟩
  rintro p ⟨hp_prime, _⟩ hpq
  haveI : p.IsPrime := hp_prime
  have hdisj : Disjoint (q.primeCompl : Set A) (p : Set A) :=
    Set.disjoint_left.mpr fun s hsq hsp => hsq (hpq hsp)
  let pAq : Ideal Aq := p.map (algebraMap A Aq)
  have hpAq_prime : pAq.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl Aq p hp_prime hdisj
  have hpAq_eq : pAq = maximalIdeal Aq := huniq pAq hpAq_prime
  have hcomap_p : pAq.comap (algebraMap A Aq) = p :=
    IsLocalization.comap_map_of_isPrime_disjoint q.primeCompl Aq p hp_prime hdisj
  have hcomap_m : (maximalIdeal Aq).comap (algebraMap A Aq) = q :=
    IsLocalization.AtPrime.comap_maximalIdeal Aq q
  rw [← hcomap_p, hpAq_eq, hcomap_m]

/-- Bass's Theorem: Every Gorenstein local ring `A` is Cohen-Macaulay (`depth A = ringKrullDim A`). -/
lemma gorensteinLocal_depth_ge_dim_aux :
    ∀ (d : ℕ) {A : Type} [CommRing A] [IsGorensteinLocalRing A],
      ringKrullDim A = ((d : ℕ) : WithBot ℕ∞) →
      ((d : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of.{0} A A)
  | 0, _, _, _, _ => zero_le _
  | d + 1, A, _, _, hdim => by
    let mA := maximalIdeal A
    have hm_not_min : ∀ Q ∈ minimalPrimes A, ¬ (mA ≤ Q) := by
      intro Q hQ hmQ
      have hEq : Q = mA := le_antisymm (IsLocalRing.le_maximalIdeal hQ.1.1.ne_top) hmQ
      have hdim0 : ringKrullDim A ≤ (0 : WithBot ℕ∞) := by
        rw [ringKrullDim, Order.krullDim]
        refine iSup_le fun s => ?_
        have hlen0 : s.length = 0 := by
          by_contra hne
          have hpos : 0 < s.length := Nat.pos_of_ne_zero hne
          have hlt : s.head < s.last :=
            s.strictMono (show (0 : Fin (s.length + 1)) < Fin.last s.length from
              Fin.mk_lt_mk.mpr hpos)
          have hlast_le : s.last.asIdeal ≤ Q := hEq ▸ IsLocalRing.le_maximalIdeal s.last.isPrime.ne_top
          have hhead_le : s.head.asIdeal ≤ Q := le_trans (show s.head.asIdeal ≤ s.last.asIdeal from hlt.le) hlast_le
          have hQ_le_head : Q ≤ s.head.asIdeal := hQ.2 ⟨s.head.isPrime, bot_le⟩ hhead_le
          exact hlt.not_le (hlast_le.trans hQ_le_head)
        simp [hlen0]
      rw [hdim] at hdim0
      have : d + 1 ≤ 0 := by exact_mod_cast hdim0
      omega
    have hfin_min : (minimalPrimes A).Finite :=
      Ideal.finite_minimalPrimes_of_isNoetherianRing A (⊥ : Ideal A)
    have hfin_ass : (associatedPrimes A A).Finite := B81.associatedPrimes_finite A A
    have hfin_all : (minimalPrimes A ∪ associatedPrimes A A).Finite := hfin_min.union hfin_ass
    have hp_all : ∀ Q ∈ hfin_all.toFinset, Q.IsPrime := by
      intro Q hQ
      rcases hfin_all.mem_toFinset.mp hQ with hmin | hass
      · exact hmin.1.1
      · exact hass.1
    have hnot_sub : ¬ ((mA : Set A) ⊆ ⋃ Q ∈ (hfin_all.toFinset : Set (Ideal A)), (Q : Set A)) := by
      rw [Ideal.subset_union_prime (0 : Ideal A) (0 : Ideal A) fun Q hQ _ _ => hp_all Q hQ]
      rintro ⟨Q, hQs, hmQ⟩
      rcases hfin_all.mem_toFinset.mp hQs with hmin | hass
      · exact hm_not_min Q hmin hmQ
      · exact hm_not_min Q (gorensteinLocal_associatedPrimes_minimal hass) hmQ
    obtain ⟨x, hxm, hx_not⟩ := Set.not_subset.mp hnot_sub
    have hx_min : ∀ Q ∈ minimalPrimes A, x ∉ Q := fun Q hQ hxQ =>
      hx_not (Set.mem_biUnion (hfin_all.mem_toFinset.mpr (Or.inl hQ)) hxQ)
    have hx_ass : ∀ Q ∈ associatedPrimes A A, x ∉ Q := fun Q hQ hxQ =>
      hx_not (Set.mem_biUnion (hfin_all.mem_toFinset.mpr (Or.inr hQ)) hxQ)
    have hx_reg : IsSMulRegular A x := by
      intro a b hab
      refine Classical.byContradiction fun hne => ?_
      have hy : a - b ≠ 0 := sub_ne_zero.mpr hne
      have hxy : x * (a - b) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hab
      let N : Submodule A A := Submodule.span A {a - b}
      haveI : Nontrivial N := ⟨⟨0, ⟨a - b, Submodule.subset_span rfl⟩,
        fun h0 => hy (congrArg Subtype.val h0).symm⟩⟩
      obtain ⟨Q, hQN⟩ := associatedPrimes.nonempty A N
      have hQA : Q ∈ associatedPrimes A A :=
        associatedPrimes.subset_of_injective (f := N.subtype) Subtype.val_injective hQN
      obtain ⟨_, z, hQz⟩ := hQN
      have hxz : x • z = 0 := by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp z.2
        apply Subtype.ext
        change x * z.1 = 0
        rw [← hr, smul_eq_mul, ← mul_assoc, mul_comm x r, mul_assoc, hxy, mul_zero]
      have hxQ : x ∈ Q := by
        rw [hQz, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact hxz
      exact hx_ass Q hQA hxQ
    let I := Ideal.span {x}
    have hI_le : I ≤ mA := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
    let C := A ⧸ I
    let mk : A →+* C := Ideal.Quotient.mk I
    letI : IsLocalRing C := B43.quotient_isLocalRing_of_le_maximalIdeal I hI_le
    letI : IsGorensteinLocalRing C := gorensteinLocal_quotient_regular hxm hx_reg
    have hm_map : mA.map mk = maximalIdeal C := B43.maximalIdeal_map_quotient I hI_le
    -- Compute ringKrullDim C = d
    have hdimC_le : ringKrullDim C ≤ (d : WithBot ℕ∞) :=
      B43.ringKrullDim_quotient_span_singleton_le x hx_min hdim.le
    obtain ⟨kC, hkC_eq, _⟩ := B43.exists_nat_ringKrullDim (R := C)
    have hkC_le_d : kC ≤ d := by
      rw [hkC_eq] at hdimC_le
      exact_mod_cast hdimC_le
    obtain ⟨ysC, N, hlenC, hmemC, hpowC⟩ := B43.exists_m_primary_list kC (R := C) hkC_eq.le
    have hlift : ∀ z ∈ maximalIdeal C, ∃ r ∈ mA, mk r = z := by
      intro z hz
      rw [← hm_map, Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective] at hz
      rcases hz with ⟨r, hr, rfl⟩
      have hr_m : r ∈ mA := by
        have : r ∈ mA ⊔ I := Ideal.mem_sup_left hr
        rwa [sup_eq_left.mpr hI_le] at this
      exact ⟨r, hr_m, rfl⟩
    let liftElem : C → A := fun z => if hz : z ∈ maximalIdeal C then (hlift z hz).choose else 0
    let ysA : List A := ysC.map liftElem
    have hmap_ofList : (Ideal.ofList ysA).map mk = Ideal.ofList ysC := by
      have haux : ∀ (l : List C), (∀ z ∈ l, z ∈ maximalIdeal C) →
          (Ideal.ofList (l.map liftElem)).map mk = Ideal.ofList l := by
        intro l
        induction l with
        | nil => intro _; simp [Ideal.ofList]
        | cons z zs ih_l =>
          intro hl
          have hzm : z ∈ maximalIdeal C := hl z List.mem_cons_self
          have hmk_z : mk (liftElem z) = z := by
            simp only [liftElem, dif_pos hzm]; exact (hlift z hzm).choose_spec.2
          rw [List.map_cons, B43.ofList_cons, B43.ofList_cons, Ideal.map_sup,
            Ideal.map_span, Set.image_singleton, hmk_z,
            ih_l (fun w hw => hl w (List.mem_cons_of_mem z hw))]
      exact haux ysC hmemC
    have hpowA : mA ^ N ≤ Ideal.ofList (x :: ysA) := by
      intro a ha
      have hmk_a : mk a ∈ maximalIdeal C ^ N := by
        rw [← hm_map, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem mk ha
      have hmk_in : mk a ∈ (Ideal.ofList ysA).map mk := by rw [hmap_ofList]; exact hpowC hmk_a
      have hcomap : a ∈ ((Ideal.ofList ysA).map mk).comap mk := hmk_in
      have hker : Ideal.comap mk ⊥ = I := Ideal.mk_ker
      rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective, hker] at hcomap
      rw [B43.ofList_cons, sup_comm]
      exact hcomap
    let sA : Finset A := (x :: ysA).toFinset
    have hsA_card : sA.card ≤ kC + 1 := by
      calc sA.card ≤ (x :: ysA).length := List.toFinset_card_le _
        _ = ysC.length + 1 := by simp [ysA]
        _ ≤ kC + 1 := Nat.add_le_add_right hlenC 1
    have hsA_span : Ideal.span (sA : Set A) = Ideal.ofList (x :: ysA) := by
      rw [Ideal.ofList]; congr 1; ext r; simp [sA]
    have hsA_le_m : Ideal.span (sA : Set A) ≤ mA := by
      rw [Ideal.span_le]
      intro r hr
      simp only [sA, Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hxm
      · rw [List.mem_map] at hr
        rcases hr with ⟨z, hz, rfl⟩
        have hzm : z ∈ maximalIdeal C := hmemC z hz
        simp only [liftElem, dif_pos hzm]
        exact (hlift z hzm).choose_spec.1
    have hminA : mA ∈ (Ideal.span (sA : Set A)).minimalPrimes := by
      refine ⟨⟨(maximalIdeal.isMaximal A).isPrime, hsA_le_m⟩, ?_⟩
      intro q ⟨hq_prime, hq_ge⟩ _ a ha
      exact hq_prime.mem_of_pow_mem N (hq_ge (hsA_span.symm ▸ hpowA (Ideal.pow_mem_pow ha N)))
    have hhtA := B43.krull_altitude_theorem (kC + 1) sA hsA_card mA hminA
    have hd_le_kC : d ≤ kC := by
      have h1 := IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim (R := A)
      rw [hdim] at h1
      have h2 : ((d + 1 : ℕ) : ℕ∞) ≤ ((kC + 1 : ℕ) : ℕ∞) := by
        have h3 : mA.primeHeight = ((d + 1 : ℕ) : ℕ∞) := WithBot.coe_inj.mp h1
        rwa [h3] at hhtA
      have h4 : d + 1 ≤ kC + 1 := by exact_mod_cast h2
      omega
    have hkC_eq_d : kC = d := le_antisymm hkC_le_d hd_le_kC
    have hdimC : ringKrullDim C = ((d : ℕ) : WithBot ℕ∞) := by rw [hkC_eq, hkC_eq_d]
    have hdepthC : ((d : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of.{0} C C) :=
      gorensteinLocal_depth_ge_dim_aux d hdimC
    obtain ⟨zsC, hzsC_len, hzsC_mem, hzsC_uniq⟩ := B71.exists_sop_of_isNoetherianLocal C hdimC
    have hwC : B71.IsWeakRegSeq C zsC :=
      B71.isWeakRegSeq_of_sop zsC hzsC_mem (hzsC_len ▸ hdepthC)
        (fun P hP _ hmem => hzsC_uniq P hP (Ideal.span_le.mpr fun z hz => hmem z hz))
    let zsA : List A := zsC.map liftElem
    have hzsA_map : zsA.map mk = zsC := by
      have haux : ∀ l : List C, (∀ z ∈ l, z ∈ maximalIdeal C) → (l.map liftElem).map mk = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons z zs ih =>
          intro hl
          have hzm : z ∈ maximalIdeal C := hl z List.mem_cons_self
          have hmkz : mk (liftElem z) = z := by
            simp only [liftElem, dif_pos hzm]; exact (hlift z hzm).choose_spec.2
          simp only [List.map_cons, hmkz, ih (fun w hw => hl w (List.mem_cons_of_mem z hw))]
      exact haux zsC hzsC_mem
    have hzsA_mem : ∀ y ∈ x :: zsA, y ∈ mA := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hxm
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
        have hzm : z ∈ maximalIdeal C := hzsC_mem z hz
        simp only [liftElem, dif_pos hzm]
        exact (hlift z hzm).choose_spec.1
    have hwC_bot : B71.IsWeakRegSeq (R := C) (C ⧸ (⊥ : Ideal C)) zsC :=
      (B71.isWeakRegSeq_congr (Submodule.quotEquivOfEqBot (⊥ : Ideal C) rfl).symm).mp hwC
    rw [B71.isWeakRegSeq_algebra_quot_iff] at hwC_bot
    have hwA_quot : B71.IsWeakRegSeq (R := A) (A ⧸ I) zsA := by
      rw [B71.isWeakRegSeq_algebra_quot_iff]
      intro k hk b hb
      have hkC : k < zsC.length := by rw [← hzsA_map, List.length_map]; exact hk
      have hget : mk (zsA[k]'hk) = zsC[k]'hkC := by
        simp [← hzsA_map]
      have htake : ((zsA.take k).map mk) = (zsC.take k).map (algebraMap C C) := by
        simp [List.map_take, hzsA_map]
      have hmk_b : algebraMap C C (zsC[k]'hkC) * mk b ∈
          (⊥ : Ideal C) ⊔ Ideal.ofList ((zsC.take k).map (algebraMap C C)) := by
        rw [bot_sup_eq, ← htake, ← Ideal.map_ofList]
        simp only [Algebra.id.map_eq_id, RingHom.id_apply, ← hget, ← map_mul]
        have hsup_map : (I ⊔ Ideal.ofList (zsA.take k)).map mk = (Ideal.ofList (zsA.take k)).map mk := by
          rw [Ideal.map_sup]
          have hI0 : I.map mk = ⊥ := by
            dsimp only [I]
            have hmkx0 : mk x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [Ideal.map_span, Set.image_singleton, hmkx0, Ideal.span_singleton_eq_bot]
          rw [hI0, bot_sup_eq]
        rw [← hsup_map]
        have hb' : zsA[k]'hk * b ∈ I ⊔ Ideal.ofList (zsA.take k) := by simpa using hb
        exact Ideal.mem_map_of_mem mk hb'
      have hres := hwC_bot k hkC (mk b) hmk_b
      rw [bot_sup_eq, ← htake, ← Ideal.map_ofList] at hres
      have hcomap : b ∈ ((Ideal.ofList (zsA.take k)).map mk).comap mk := hres
      have hker : Ideal.comap mk ⊥ = I := Ideal.mk_ker
      rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective, hker, sup_comm] at hcomap
      simpa using hcomap
    have heq_smul : (I • (⊤ : Submodule A A)) = I := by simp
    have hwA_cons : B71.IsWeakRegSeq A (x :: zsA) :=
      ⟨hx_reg, (B71.isWeakRegSeq_congr (Submodule.quotEquivOfEq _ _ heq_smul).symm).mp hwA_quot⟩
    have hlen_cons : (x :: zsA).length = d + 1 := by
      have hlen_zsA : zsA.length = d := by
        rw [← List.length_map mk, hzsA_map, hzsC_len]
      simp [hlen_zsA]
    have hdepthA := B71.depth_ge_of_isWeakRegSeq hzsA_mem hwA_cons
    rwa [hlen_cons] at hdepthA

lemma gorensteinLocal_isCohenMacaulayLocalRing (A : Type) [CommRing A] [IsGorensteinLocalRing A] :
    IsCohenMacaulayLocalRing A := by
  obtain ⟨d, hd, _⟩ := B43.exists_nat_ringKrullDim (R := A)
  have hge : ((d : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of.{0} A A) :=
    gorensteinLocal_depth_ge_dim_aux d hd
  have hle : (IsLocalRing.depth (ModuleCat.of.{0} A A) : WithBot ℕ∞) ≤ ringKrullDim A :=
    B71.depth_le_ringKrullDim
  refine ⟨le_antisymm ?_ hle⟩
  rw [hd]
  exact WithBot.coe_le_coe.mpr hge

/-- In a Noetherian UFD `B`, any proper nonzero ideal `I` all of whose associated primes
    `Q ∈ associatedPrimes B (B ⧸ I)` have height 1 is principal! -/
lemma principal_of_unmixed_height_one_ufd {B : Type} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [UniqueFactorizationMonoid B]
    (I : Ideal B) (hI0 : I ≠ ⊥) (_hItop : I ≠ ⊤)
    (hunmixed : ∀ (Q : Ideal B) [Q.IsPrime], Q ∈ associatedPrimes B (B ⧸ I) → Q.primeHeight = 1) :
    ∃ g : B, g ≠ 0 ∧ I = Ideal.span {g} := by
  letI := UniqueFactorizationMonoid.normalizationMonoid (α := B)
  letI : NormalizedGCDMonoid B := UniqueFactorizationMonoid.toNormalizedGCDMonoid B
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hs' : Ideal.span (s : Set B) = I := hs
  let g : B := s.gcd id
  have hg0 : g ≠ 0 := by
    intro h0
    apply hI0
    rw [← hs', Ideal.span_eq_bot]
    intro b hb
    have hdvd : g ∣ b := Finset.gcd_dvd (Finset.mem_coe.mp hb)
    rw [h0] at hdvd
    exact zero_dvd_iff.mp hdvd
  have hI_le : I ≤ Ideal.span {g} := by
    rw [← hs', Ideal.span_le]
    intro b hb
    exact Ideal.mem_span_singleton.mpr (Finset.gcd_dvd (Finset.mem_coe.mp hb))
  let J : Ideal B :=
    { carrier := { r : B | r * g ∈ I }
      zero_mem' := by simp
      add_mem' := fun {r₁ r₂} h₁ h₂ => by show (r₁ + r₂) * g ∈ I; rw [add_mul]; exact I.add_mem h₁ h₂
      smul_mem' := fun c {r} hr => by
        show (c * r) * g ∈ I; rw [mul_assoc]; exact I.mul_mem_left c hr }
  have hJ_top : J = ⊤ := by
    refine Classical.byContradiction fun hJ_ne => ?_
    haveI : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial hJ_ne
    obtain ⟨Q, hQ_prime, y, hQy⟩ := associatedPrimes.nonempty B (B ⧸ J)
    haveI : Q.IsPrime := hQ_prime
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hQI : Q ∈ associatedPrimes B (B ⧸ I) := by
      refine ⟨hQ_prime, Ideal.Quotient.mk I (r * g), ?_⟩
      ext t
      rw [hQy, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        LinearMap.toSpanSingleton_apply]
      change Ideal.Quotient.mk J (t * r) = 0 ↔ Ideal.Quotient.mk I (t * (r * g)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
      show (t * r) * g ∈ I ↔ (t * (r * g)) ∈ I
      rw [mul_assoc]
    have hJQ : J ≤ Q := by
      intro z hz
      rw [hQy, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      change Ideal.Quotient.mk J (z * r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right r hz)
    have hQ1 : Q.primeHeight = 1 := hunmixed Q hQI
    have hQ_pos : (⊥ : Ideal B) < Q := by
      refine lt_of_le_of_ne bot_le ?_
      rintro ⟨⟩
      have hb0 : (⊥ : Ideal B).primeHeight = 0 := by
        rw [Ideal.primeHeight, Order.height_eq_zero]
        exact fun _ _ => bot_le
      rw [hb0] at hQ1
      norm_num at hQ1
    have hQ_min : ∀ P : Ideal B, P.IsPrime → ⊥ < P → P ≤ Q → P = Q := by
      intro P hP hP_pos hPQ
      haveI : P.IsPrime := hP
      haveI : (⊥ : Ideal B).IsPrime := Ideal.bot_prime
      refine Classical.byContradiction fun hne => ?_
      have h1 : (1 : ℕ∞) ≤ P.primeHeight :=
        le_add_self.trans (Ideal.primeHeight_add_one_le_of_lt hP_pos)
      have h2 : P.primeHeight + 1 ≤ Q.primeHeight :=
        Ideal.primeHeight_add_one_le_of_lt (lt_of_le_of_ne hPQ hne)
      have h3 : (2 : ℕ∞) ≤ Q.primeHeight := (add_le_add_right h1 1).trans h2
      rw [hQ1] at h3
      norm_num at h3
    obtain ⟨π, hQπ⟩ := B71.height_one_prime_isPrincipal_of_ufd hQ_pos hQ_min
    have hπ0 : π ≠ 0 := by
      intro h0
      rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hQπ
      exact hQ_pos.ne hQπ.symm
    have hπ_prime : Prime π := (Ideal.span_singleton_prime hπ0).mp (hQπ ▸ hQ_prime)
    have hdvd_all : ∀ b ∈ s, π * g ∣ (id : B → B) b := by
      intro b hb
      obtain ⟨c, hbc⟩ := Finset.gcd_dvd (f := (id : B → B)) hb
      have hcJ : c ∈ J := by
        show c * g ∈ I
        rw [mul_comm, ← hbc]
        exact hs ▸ Ideal.subset_span (Finset.mem_coe.mpr hb)
      have hcQ : c ∈ Ideal.span {π} := hQπ ▸ hJQ hcJ
      obtain ⟨w, hcw⟩ := Ideal.mem_span_singleton.mp hcQ
      refine ⟨w, ?_⟩
      dsimp only [id] at hbc ⊢
      rw [hbc, hcw]
      ring
    obtain ⟨u, hu⟩ := Finset.dvd_gcd hdvd_all
    have hunit_π : IsUnit π := by
      refine isUnit_iff_exists_inv.mpr ⟨u, ?_⟩
      apply mul_left_cancel₀ hg0
      calc g * (π * u) = (π * g) * u := by ring
        _ = g := hu.symm
        _ = g * 1 := (mul_one g).symm
    exact hπ_prime.not_unit hunit_π
  have h1J : (1 : B) ∈ J := hJ_top ▸ Submodule.mem_top
  have hgI : g ∈ I := by simpa [J] using h1J
  exact ⟨g, hg0, le_antisymm hI_le (Ideal.span_singleton_le_iff_mem I |>.mpr hgI)⟩

end S3
end

section
open IsLocalRing ModuleCat CategoryTheory
namespace S4
attribute [local instance] Classical.propDecidable
lemma exists_ltSeries_from_prime {R : Type} [CommRing R] [IsLocalRing R]
    (Q : Ideal R) [Q.IsPrime] {d : ℕ} (hd : ringKrullDim (R ⧸ Q) = ((d : ℕ) : WithBot ℕ∞)) :
    ∃ s : LTSeries (PrimeSpectrum R), s.length = d ∧ s.head = ⟨Q, ‹Q.IsPrime›⟩ := by
  have hQ_le : Q ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal ‹Q.IsPrime›.ne_top
  letI : IsLocalRing (R ⧸ Q) := B43.quotient_isLocalRing_of_le_maximalIdeal Q hQ_le
  have hht : Order.height (⟨maximalIdeal (R ⧸ Q), (maximalIdeal.isMaximal (R ⧸ Q)).isPrime⟩ :
      PrimeSpectrum (R ⧸ Q)) = d := by
    have h1 := IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim (R := R ⧸ Q)
    rw [hd] at h1
    exact WithBot.coe_inj.mp h1
  obtain ⟨p, _, hplen⟩ := Order.exists_series_of_height_eq_coe
    (⟨maximalIdeal (R ⧸ Q), (maximalIdeal.isMaximal (R ⧸ Q)).isPrime⟩ : PrimeSpectrum (R ⧸ Q)) hht
  have hbot_le : (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum (R ⧸ Q)) ≤ p.head := bot_le
  have hp_head_eq : p.head = ⟨⊥, Ideal.bot_prime⟩ := by
    refine Classical.byContradiction fun hne => ?_
    have hlt : (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum (R ⧸ Q)) < p.head :=
      lt_of_le_of_ne hbot_le (Ne.symm hne)
    let p' := p.cons ⟨⊥, Ideal.bot_prime⟩ hlt
    have hlen' : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Q) := by
      rw [ringKrullDim, Order.krullDim]
      refine le_trans ?_ (le_iSup (fun s : LTSeries (PrimeSpectrum (R ⧸ Q)) => (s.length : WithBot ℕ∞)) p')
      simp [p', hplen]
    rw [hd] at hlen'
    have : d + 1 ≤ d := by exact_mod_cast hlen'
    omega
  let mkQ : R →+* R ⧸ Q := Ideal.Quotient.mk Q
  let sR : LTSeries (PrimeSpectrum R) :=
    { length := p.length
      toFun := fun i => ⟨(p i).asIdeal.comap mkQ, (p i).isPrime.comap mkQ⟩
      step := fun i => by
        have hlt : (p i.castSucc).asIdeal < (p i.succ).asIdeal := p.step i
        refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
        have hm := congrArg (Ideal.map mkQ) (congrArg PrimeSpectrum.asIdeal heq)
        dsimp only at hm
        rwa [Ideal.map_comap_of_surjective mkQ Ideal.Quotient.mk_surjective,
          Ideal.map_comap_of_surjective mkQ Ideal.Quotient.mk_surjective] at hm }
  refine ⟨sR, hplen, ?_⟩
  apply PrimeSpectrum.ext
  change (p.head).asIdeal.comap mkQ = Q
  rw [hp_head_eq]
  exact Ideal.mk_ker

end S4
end

section

open IsLocalRing ModuleCat CategoryTheory Abelian
open scoped Pointwise

namespace S5

attribute [local instance] Classical.propDecidable

/-- Every Gorenstein local ring is a Gorenstein ring. -/
lemma isGorensteinRing_of_isGorensteinLocalRing (A : Type) [CommRing A]
    [IsGorensteinLocalRing A] : IsGorensteinRing A where
  localization_maximal_isGorensteinLocalRing m hm := by
    haveI : m.IsPrime := hm.isPrime
    exact B65.isGorensteinLocalRing_of_ringEquiv (S3.localization_at_maximal_ringEquiv m hm).symm
/-- `Abelian.Ext.{0}` vanishes in positive degrees on modules with a finite free resolution
    beyond the length of the resolution. -/
lemma ext_vanish_of_hasFinFreeRes {B M : Type} [CommRing B]
    [AddCommGroup M] [Module B M] {n : ℕ} {chi : ℤ}
    (hres : B81.HasFinFreeRes B M n chi) (Y : ModuleCat.{0} B) :
    ∀ (i : ℕ), n + 1 ≤ i → Subsingleton (Abelian.Ext.{0} (of.{0} B M) Y i) := by
  induction hres with
  | base M m e =>
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    haveI : Projective (of.{0} B (Fin m → B)) :=
      ModuleCat.projective_of_free (Pi.basisFun B (Fin m))
    have hfree : Subsingleton (Abelian.Ext.{0} (of.{0} B (Fin m → B)) Y (k + 1)) := by
      refine ⟨fun x y => ?_⟩
      have hx : x = 0 := CategoryTheory.Abelian.Ext.eq_zero_of_projective x
      have hy : y = 0 := CategoryTheory.Abelian.Ext.eq_zero_of_projective y
      rw [hx, hy]
    exact B65.ext_subsingleton_of_iso_left e.symm Y (k + 1) hfree
  | step M n chi m f hf hk ih =>
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj1 : 1 ≤ j := by omega
    have hjn : n + 1 ≤ j := by omega
    let K := LinearMap.ker f
    let S := B65.mkSES K.subtype f (by ext x; exact x.2)
    have hS : S.ShortExact :=
      B65.mkSES_shortExact K.subtype f Subtype.val_injective hf (by ext y; simp [K])
    haveI : Projective S.X₂ :=
      ModuleCat.projective_of_free (Pi.basisFun B (Fin m))
    exact (B65.ext_dimShift_succ_subsingleton hS Y j hj1).mpr (ih j hjn)

/-- Every regular local ring is a Gorenstein local ring. -/
lemma regularLocal_isGorensteinLocalRing (B : Type) [CommRing B] [IsRegularLocalRing B] :
    IsGorensteinLocalRing B := by
  let d := Module.finrank (ResidueField B) (CotangentSpace B)
  haveI : Module.Finite B (ResidueField B) :=
    Module.Finite.of_surjective (Submodule.mkQ (maximalIdeal B)) (Submodule.mkQ_surjective _)
  obtain ⟨chi, hres⟩ := S2.regularLocal_hasFinFreeRes d (B := B) rfl (ResidueField B)
  exact ⟨d + 1, fun i hi => ext_vanish_of_hasFinFreeRes hres (of.{0} B B) i hi⟩

/-- Prime avoidance for a finite family of prime ideals. -/
lemma exists_mem_ideal_not_mem_primes {R : Type} [CommRing R] (I : Ideal R)
    (S : Finset (Ideal R)) (hprime : ∀ p ∈ S, p.IsPrime) (hnotle : ∀ p ∈ S, ¬ (I ≤ p)) :
    ∃ x ∈ I, ∀ p ∈ S, x ∉ p := by
  refine Classical.byContradiction fun h => ?_
  push_neg at h
  have hsub : (I : Set R) ⊆ ⋃ p ∈ S, (p : Set R) := by
    intro x hx
    obtain ⟨p, hpS, hxp⟩ := h x hx
    exact Set.mem_biUnion hpS hxp
  obtain ⟨p, hpS, hIp⟩ := (Ideal.subset_union_prime (f := id) (⊥ : Ideal R) (⊥ : Ideal R)
    (fun q hq _ _ => hprime q hq)).mp hsub
  exact hnotle p hpS hIp

/-- An `R`-regular element in a Noetherian ring avoids all minimal primes of `R`. -/
lemma not_mem_minimalPrimes_of_isSMulRegular {R : Type} [CommRing R] [IsNoetherianRing R]
    {z : R} (hz : IsSMulRegular R z) :
    ∀ Q ∈ minimalPrimes R, z ∉ Q := by
  intro Q hQ hzQ
  haveI : Q.IsPrime := hQ.1.1
  let RQ := Localization.AtPrime Q
  haveI : IsNoetherianRing RQ := IsLocalization.isNoetherianRing Q.primeCompl RQ inferInstance
  have hmap_eq : ∀ (p : Ideal RQ), p.IsPrime → p = Q.map (algebraMap R RQ) := by
    intro p hp
    haveI : p.IsPrime := hp
    let q : Ideal R := p.comap (algebraMap R RQ)
    haveI : q.IsPrime := Ideal.IsPrime.comap _
    have hq_le : q ≤ Q := by
      intro r hr
      refine Classical.byContradiction fun hrQ => ?_
      have hu : IsUnit (algebraMap R RQ r) :=
        IsLocalization.map_units RQ (⟨r, hrQ⟩ : Q.primeCompl)
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hr hu)
    have hq_eq : q = Q := le_antisymm hq_le (hQ.2 ⟨‹q.IsPrime›, bot_le⟩ hq_le)
    calc p = q.map (algebraMap R RQ) := (IsLocalization.map_comap Q.primeCompl RQ p).symm
      _ = Q.map (algebraMap R RQ) := congrArg _ hq_eq
  have hm_eq : maximalIdeal RQ = Q.map (algebraMap R RQ) :=
    hmap_eq (maximalIdeal RQ) (maximalIdeal.isMaximal RQ).isPrime
  have hall_eq : ∀ (p : Ideal RQ), p.IsPrime → p = maximalIdeal RQ :=
    fun p hp => (hmap_eq p hp).trans hm_eq.symm
  obtain ⟨N, hN⟩ := B43.exists_pow_maximalIdeal_le_bot_of_forall_prime_eq (R := RQ) hall_eq
  have hzm : algebraMap R RQ z ∈ maximalIdeal RQ := by
    rw [hm_eq]
    exact Ideal.mem_map_of_mem _ hzQ
  have hzN0 : algebraMap R RQ (z ^ N) = algebraMap R RQ 0 := by
    rw [map_pow, map_zero]
    exact Ideal.mem_bot.mp (hN (Ideal.pow_mem_pow hzm N))
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists Q.primeCompl RQ).mp hzN0
  have ht0 : (t : R) = 0 := by
    apply hz.pow N
    change z ^ N * (t : R) = z ^ N * 0
    rw [mul_comm, ht, mul_zero, mul_zero]
  exact t.2 (ht0 ▸ Q.zero_mem)

/-- Greedy codimension reduction: factor a surjection `C₀ →+* A` from a Gorenstein local ring
    `C₀` through a Gorenstein local quotient `C →+* A` having the exact same Krull dimension `d`
    as `A`. -/
lemma exists_gorenstein_quotient_same_dim {A : Type} [CommRing A] [IsLocalRing A]
    (d : ℕ) (hdimA : ringKrullDim A = ((d : ℕ) : WithBot ℕ∞)) :
    ∀ (c : ℕ) (C₀ : Type) [CommRing C₀] [IsGorensteinLocalRing C₀],
      ringKrullDim C₀ ≤ ((d + c : ℕ) : WithBot ℕ∞) →
      ∀ (g : C₀ →+* A), Function.Surjective g →
        ∃ (C : Type) (_ : CommRing C) (_ : IsGorensteinLocalRing C) (π : C →+* A),
          ringKrullDim C = ((d : ℕ) : WithBot ℕ∞) ∧ Function.Surjective π
  | 0, C₀, _, _, hle, g, hg => by
    have hge : ((d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim C₀ :=
      hdimA ▸ ringKrullDim_le_of_surjective g hg
    have heq : ringKrullDim C₀ = ((d : ℕ) : WithBot ℕ∞) :=
      le_antisymm (by simpa using hle) hge
    exact ⟨C₀, inferInstance, inferInstance, g, heq, hg⟩
  | c + 1, C₀, _, _, hle, g, hg => by
    obtain ⟨kC, hkC, _⟩ := B43.exists_nat_ringKrullDim (R := C₀)
    have hkC_le : kC ≤ d + (c + 1) := by
      have : ((kC : ℕ) : WithBot ℕ∞) ≤ ((d + (c + 1) : ℕ) : WithBot ℕ∞) := hkC ▸ hle
      exact_mod_cast this
    rcases Nat.of_le_succ hkC_le with hle_dc | hkC_eq
    · have hle' : ringKrullDim C₀ ≤ ((d + c : ℕ) : WithBot ℕ∞) := by
        rw [hkC]; exact_mod_cast hle_dc
      exact exists_gorenstein_quotient_same_dim d hdimA c C₀ hle' g hg
    · have hdimC₀ : ringKrullDim C₀ = ((d + c + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hkC, hkC_eq]; rfl
      have hdepthC₀ : ((d + c + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (of.{0} C₀ C₀) :=
        S3.gorensteinLocal_depth_ge_dim_aux (d + c + 1) hdimC₀
      let J := RingHom.ker g
      have hJ_ne_top : J ≠ ⊤ := by
        intro htop
        have h1mem : (1 : C₀) ∈ J := htop ▸ Submodule.mem_top
        have h10 : g 1 = 0 := RingHom.mem_ker.mp h1mem
        rw [map_one] at h10
        exact one_ne_zero h10
      have hJ_le_m : J ≤ maximalIdeal C₀ := IsLocalRing.le_maximalIdeal hJ_ne_top
      have hdim_quotJ : ringKrullDim (C₀ ⧸ J) = ((d : ℕ) : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hg), hdimA]
      let S : Finset (Ideal C₀) := (B81.associatedPrimes_finite C₀ C₀).toFinset
      have hS_prime : ∀ Q ∈ S, Q.IsPrime := fun Q hQ => ((Set.Finite.mem_toFinset _).mp hQ).1
      have hS_notle : ∀ Q ∈ S, ¬ (J ≤ Q) := by
        intro Q hQS hJQ
        have hQ : Q ∈ associatedPrimes C₀ C₀ := (Set.Finite.mem_toFinset _).mp hQS
        have hge : ((d + c + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (C₀ ⧸ Q) :=
          (WithBot.coe_le_coe.mpr hdepthC₀).trans (B71.depth_le_ringKrullDim_quotient Q hQ)
        have hle_Q : ringKrullDim (C₀ ⧸ Q) ≤ ((d : ℕ) : WithBot ℕ∞) :=
          hdim_quotJ ▸ ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJQ)
        have hcontra : d + c + 1 ≤ d := by exact_mod_cast (hge.trans hle_Q)
        omega
      obtain ⟨z, hzJ, hzS⟩ := exists_mem_ideal_not_mem_primes J S hS_prime hS_notle
      have hzm : z ∈ maximalIdeal C₀ := hJ_le_m hzJ
      have hz_reg : IsSMulRegular C₀ z := by
        have hnotmem : z ∉ ⋃ Q ∈ associatedPrimes C₀ C₀, (Q : Set C₀) := by
          intro hmem
          rw [Set.mem_iUnion₂] at hmem
          obtain ⟨Q, hQ, hzQ⟩ := hmem
          exact hzS Q ((Set.Finite.mem_toFinset _).mpr hQ) hzQ
        rw [biUnion_associatedPrimes_eq_compl_regular C₀ C₀] at hnotmem
        exact Set.not_mem_compl_iff.mp hnotmem
      have hz_min : ∀ Q ∈ minimalPrimes C₀, z ∉ Q :=
        not_mem_minimalPrimes_of_isSMulRegular hz_reg
      let Iz : Ideal C₀ := Ideal.span {z}
      have hIz_le_m : Iz ≤ maximalIdeal C₀ := Ideal.span_singleton_le_iff_mem _ |>.mpr hzm
      have hIz_le_J : Iz ≤ J := Ideal.span_singleton_le_iff_mem _ |>.mpr hzJ
      let C₁ := C₀ ⧸ Iz
      letI : IsLocalRing C₁ := B43.quotient_isLocalRing_of_le_maximalIdeal Iz hIz_le_m
      haveI : IsGorensteinLocalRing C₁ := S3.gorensteinLocal_quotient_regular hzm hz_reg
      have hdimC₁ : ringKrullDim C₁ ≤ ((d + c : ℕ) : WithBot ℕ∞) :=
        B43.ringKrullDim_quotient_span_singleton_le z hz_min hdimC₀.le
      let g₁ : C₁ →+* A := Ideal.Quotient.lift Iz g hIz_le_J
      have hg₁ : Function.Surjective g₁ := by
        intro a
        obtain ⟨x, rfl⟩ := hg a
        exact ⟨Ideal.Quotient.mk Iz x, rfl⟩
      exact exists_gorenstein_quotient_same_dim d hdimA c C₁ hdimC₁ g₁ hg₁
/-- Over a Gorenstein local ring `C` of dimension `d` with a surjective ring map `π : C →+* A`
    onto a Cohen-Macaulay local ring `A` of the same dimension `d`,
    `Ext^j_C(A, C) = 0` for all `j ≥ 1`. -/
lemma ext_C_A_vanish :
    ∀ (d : ℕ) {C A : Type} [CommRing C] [IsGorensteinLocalRing C]
      [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [Algebra C A] (_ : Function.Surjective (algebraMap C A)),
      ringKrullDim C = ((d : ℕ) : WithBot ℕ∞) →
      ringKrullDim A = ((d : ℕ) : WithBot ℕ∞) →
      ((d : ℕ) : ℕ∞) ≤ IsLocalRing.depth (of.{0} A A) →
      ∀ (j : ℕ), 1 ≤ j → Subsingleton (Abelian.Ext.{0} (of.{0} C A) (of.{0} C C) j)
  | 0, C, A, _, _, _, _, _, _, hπ, hdimC, _, _, j, hj => by
    haveI : Module.Finite C A := Module.Finite.of_surjective (Algebra.linearMap C A) hπ
    obtain ⟨Q, hQ⟩ := associatedPrimes.nonempty C C
    haveI : Q.IsPrime := hQ.1
    have hQm : Q = maximalIdeal C := by
      refine Classical.byContradiction fun hne => ?_
      have hlt : Q < maximalIdeal C :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hQ.1.ne_top) hne
      have hm0 : (maximalIdeal C).primeHeight = 0 := by
        have h1 := IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim (R := C)
        rw [hdimC] at h1
        exact WithBot.coe_inj.mp h1
      have hge1 : (1 : ℕ∞) ≤ (maximalIdeal C).primeHeight :=
        le_add_self.trans (Ideal.primeHeight_add_one_le_of_lt hlt)
      rw [hm0] at hge1
      norm_num at hge1
    have hm_ass : maximalIdeal C ∈ associatedPrimes C C := hQm ▸ hQ
    obtain ⟨_, a, ha_ker⟩ := hm_ass
    have ha0 : a ≠ 0 := by
      intro h0
      have htop : maximalIdeal C = ⊤ := by
        rw [ha_ker, h0]
        ext x
        simp [LinearMap.toSpanSingleton_apply]
      exact (maximalIdeal.isMaximal C).ne_top htop
    have ha_ann : ∀ x ∈ maximalIdeal C, x * a = 0 := by
      intro x hx
      rw [ha_ker, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hx
      exact hx
    exact (S3.gorensteinLocal_zero_depth_selfInjective_and_dim_zero ha0 ha_ann).1 A j hj
  | d + 1, C, A, _, _, _, _, _, _, hπ, hdimC, hdimA, hdepthA, j, hj => by
    let π : C →+* A := algebraMap C A
    haveI : IsLocalHom π := IsLocalHom.of_surjective π hπ
    haveI : Module.Finite C A := Module.Finite.of_surjective (Algebra.linearMap C A) hπ
    have hdepthC : ((d + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (of.{0} C C) :=
      S3.gorensteinLocal_depth_ge_dim_aux (d + 1) hdimC
    have hm_comap : (maximalIdeal A).comap π = maximalIdeal C := by
      apply le_antisymm
      · intro r hr
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact fun hu => hr (hu.map π)
      · intro r hr
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
        exact fun hu => hr (IsLocalHom.map_nonunit r hu)
    let S₁ : Finset (Ideal C) := (B81.associatedPrimes_finite C C).toFinset
    let S₂A : Finset (Ideal A) := (B81.associatedPrimes_finite A A).toFinset
    let S₂ : Finset (Ideal C) := S₂A.image (Ideal.comap π)
    let U : Finset (Ideal C) := S₁ ∪ S₂
    have hU_prime : ∀ q ∈ U, q.IsPrime := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq₁ | hq₂
      · exact ((Set.Finite.mem_toFinset _).mp hq₁).1
      · obtain ⟨P, hPA, rfl⟩ := Finset.mem_image.mp hq₂
        haveI : P.IsPrime := ((Set.Finite.mem_toFinset _).mp hPA).1
        exact Ideal.IsPrime.comap π
    have hfield_dim_zero : ∀ (K : Type) [CommRing K] (hK : IsField K),
        ringKrullDim K = (0 : WithBot ℕ∞) := by
      intro K _ hK
      letI : Field K := hK.toField
      have hmK : (maximalIdeal K).primeHeight = 0 := by
        have hb : maximalIdeal K = ⊥ :=
          (Ideal.eq_bot_or_top (maximalIdeal K)).resolve_right (maximalIdeal.isMaximal K).ne_top
        rw [Ideal.primeHeight, Order.height_eq_zero]
        intro q _
        rw [← PrimeSpectrum.asIdeal_le_asIdeal]
        dsimp only
        rw [hb]
        exact bot_le
      rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim (R := K), hmK]
      rfl
    have hU_notle : ∀ q ∈ U, ¬ (maximalIdeal C ≤ q) := by
      intro q hq hmq
      rcases Finset.mem_union.mp hq with hq₁ | hq₂
      · have hQ : q ∈ associatedPrimes C C := (Set.Finite.mem_toFinset _).mp hq₁
        have hqm : q = maximalIdeal C :=
          le_antisymm (IsLocalRing.le_maximalIdeal hQ.1.ne_top) hmq
        have hge : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ q) :=
          (WithBot.coe_le_coe.mpr hdepthC).trans (B71.depth_le_ringKrullDim_quotient q hQ)
        rw [hqm] at hge
        haveI : (maximalIdeal C).IsMaximal := maximalIdeal.isMaximal C
        letI : Field (C ⧸ maximalIdeal C) := Ideal.Quotient.field (maximalIdeal C)
        rw [hfield_dim_zero (C ⧸ maximalIdeal C) (Field.toIsField _)] at hge
        have : d + 1 ≤ 0 := by exact_mod_cast hge
        omega
      · obtain ⟨P, hPA_mem, rfl⟩ := Finset.mem_image.mp hq₂
        have hP : P ∈ associatedPrimes A A := (Set.Finite.mem_toFinset _).mp hPA_mem
        have hmA_le : maximalIdeal A ≤ P := by
          have h1 := Ideal.map_mono (f := π) hmq
          have h2 : (maximalIdeal C).map π = maximalIdeal A := by
            rw [← hm_comap]
            exact Ideal.map_comap_of_surjective π hπ (maximalIdeal A)
          rw [h2, Ideal.map_comap_of_surjective π hπ P] at h1
          exact h1
        have hPm : P = maximalIdeal A :=
          le_antisymm (IsLocalRing.le_maximalIdeal hP.1.ne_top) hmA_le
        have hge : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) :=
          (WithBot.coe_le_coe.mpr hdepthA).trans (B71.depth_le_ringKrullDim_quotient P hP)
        rw [hPm] at hge
        haveI : (maximalIdeal A).IsMaximal := maximalIdeal.isMaximal A
        letI : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field (maximalIdeal A)
        rw [hfield_dim_zero (A ⧸ maximalIdeal A) (Field.toIsField _)] at hge
        have : d + 1 ≤ 0 := by exact_mod_cast hge
        omega
    obtain ⟨x, hxm, hxU⟩ := exists_mem_ideal_not_mem_primes (maximalIdeal C) U hU_prime hU_notle
    have hxC : IsSMulRegular C x := by
      have hnotmem : x ∉ ⋃ Q ∈ associatedPrimes C C, (Q : Set C) := by
        intro hmem
        rw [Set.mem_iUnion₂] at hmem
        obtain ⟨Q, hQ, hxQ⟩ := hmem
        exact hxU Q (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hQ)) hxQ
      rw [biUnion_associatedPrimes_eq_compl_regular C C] at hnotmem
      exact Set.not_mem_compl_iff.mp hnotmem
    have hxA : IsSMulRegular A (π x) := by
      have hnotmem : π x ∉ ⋃ P ∈ associatedPrimes A A, (P : Set A) := by
        intro hmem
        rw [Set.mem_iUnion₂] at hmem
        obtain ⟨P, hP, hxP⟩ := hmem
        have hmemS₂ : P.comap π ∈ S₂ :=
          Finset.mem_image.mpr ⟨P, (Set.Finite.mem_toFinset _).mpr hP, rfl⟩
        exact hxU (P.comap π) (Finset.mem_union_right _ hmemS₂) hxP
      rw [biUnion_associatedPrimes_eq_compl_regular A A] at hnotmem
      exact Set.not_mem_compl_iff.mp hnotmem
    have hπxm : π x ∈ maximalIdeal A := by
      change x ∈ (maximalIdeal A).comap π
      rwa [hm_comap]
    let Ix : Ideal C := Ideal.span {x}
    let Ia : Ideal A := Ideal.span {π x}
    have hIx_le : Ix ≤ maximalIdeal C := Ideal.span_singleton_le_iff_mem _ |>.mpr hxm
    have hIa_le : Ia ≤ maximalIdeal A := Ideal.span_singleton_le_iff_mem _ |>.mpr hπxm
    let Cbar := C ⧸ Ix
    let Abar := A ⧸ Ia
    letI : IsLocalRing Cbar := B43.quotient_isLocalRing_of_le_maximalIdeal Ix hIx_le
    haveI : IsGorensteinLocalRing Cbar := S3.gorensteinLocal_quotient_regular hxm hxC
    letI : IsLocalRing Abar := B43.quotient_isLocalRing_of_le_maximalIdeal Ia hIa_le
    haveI : IsNoetherianRing Abar :=
      isNoetherianRing_of_surjective A Abar (Ideal.Quotient.mk Ia) Ideal.Quotient.mk_surjective
    let πbar : Cbar →+* Abar :=
      Ideal.Quotient.lift Ix ((Ideal.Quotient.mk Ia).comp π) (fun c hc => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hc
        rw [map_mul]
        exact Ideal.mul_mem_right _ Ia (Ideal.subset_span rfl))
    have hπbar_surj : Function.Surjective πbar := by
      intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨c, rfl⟩ := hπ a
      exact ⟨Ideal.Quotient.mk Ix c, rfl⟩
    letI : Algebra Cbar Abar := πbar.toAlgebra
    haveI : IsScalarTower C Cbar Abar := IsScalarTower.of_algebraMap_smul fun c z => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Algebra.smul_def]
      have hL : algebraMap Cbar Abar ((algebraMap C Cbar) c) = Ideal.Quotient.mk Ia (π c) := rfl
      have hR : c • (Ideal.Quotient.mk Ia a) = Ideal.Quotient.mk Ia (c • a) := rfl
      rw [hL, hR, Algebra.smul_def, map_mul]
    -- Compute ringKrullDim Abar = d, ringKrullDim Cbar = d, and depth Abar ≥ d via SOP lift
    have hA_min : ∀ P ∈ minimalPrimes A, π x ∉ P :=
      not_mem_minimalPrimes_of_isSMulRegular hxA
    have hC_min : ∀ Q ∈ minimalPrimes C, x ∉ Q :=
      not_mem_minimalPrimes_of_isSMulRegular hxC
    have hdimAbar_le : ringKrullDim Abar ≤ ((d : ℕ) : WithBot ℕ∞) :=
      B43.ringKrullDim_quotient_span_singleton_le (π x) hA_min hdimA.le
    have hdimCbar_le : ringKrullDim Cbar ≤ ((d : ℕ) : WithBot ℕ∞) :=
      B43.ringKrullDim_quotient_span_singleton_le x hC_min hdimC.le
    obtain ⟨kA, hkA, _⟩ := B43.exists_nat_ringKrullDim (R := Abar)
    obtain ⟨ysBar, hysBar_len, hysBar_mem, hysBar_uniq⟩ :=
      B71.exists_sop_of_isNoetherianLocal Abar hkA
    let mkIa : A →+* Abar := Ideal.Quotient.mk Ia
    have hmA_map : (maximalIdeal A).map mkIa = maximalIdeal Abar :=
      B43.maximalIdeal_map_quotient Ia hIa_le
    have hliftA : ∀ z ∈ maximalIdeal Abar, ∃ a ∈ maximalIdeal A, mkIa a = z := by
      intro z hz
      rw [← hmA_map, Ideal.mem_map_iff_of_surjective mkIa Ideal.Quotient.mk_surjective] at hz
      rcases hz with ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    let liftA : Abar → A := fun z =>
      if hz : z ∈ maximalIdeal Abar then (hliftA z hz).choose else 0
    let ys : List A := ysBar.map liftA
    have hys_map : ys.map mkIa = ysBar := by
      have haux : ∀ l : List Abar, (∀ z ∈ l, z ∈ maximalIdeal Abar) →
          (l.map liftA).map mkIa = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons z zs ih =>
          intro hl
          have hzm : z ∈ maximalIdeal Abar := hl z List.mem_cons_self
          have hmk : mkIa (liftA z) = z := by
            simp only [liftA, dif_pos hzm]; exact (hliftA z hzm).choose_spec.2
          simp only [List.map_cons, hmk]
          congr 1
          exact ih (fun w hw => hl w (List.mem_cons_of_mem z hw))
      exact haux ysBar hysBar_mem
    have hys_mem : ∀ a ∈ ys, a ∈ maximalIdeal A := by
      intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      have hzm : z ∈ maximalIdeal Abar := hysBar_mem z hz
      simp only [liftA, dif_pos hzm]
      exact (hliftA z hzm).choose_spec.1
    have hcons_mem : ∀ a ∈ (π x) :: ys, a ∈ maximalIdeal A := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hπxm
      · exact hys_mem a ha'
    have hcons_uniq : ∀ P : Ideal A, P.IsPrime →
        (∀ a ∈ (π x) :: ys, a ∈ P) → P = maximalIdeal A := by
      intro P hP hallP
      haveI : P.IsPrime := hP
      have hIa_P : Ia ≤ P :=
        Ideal.span_singleton_le_iff_mem P |>.mpr (hallP (π x) List.mem_cons_self)
      let Pbar : Ideal Abar := P.map mkIa
      have hPbar_comap : Pbar.comap mkIa = P := by
        rw [Ideal.comap_map_of_surjective mkIa Ideal.Quotient.mk_surjective]
        have hker : Ideal.comap mkIa ⊥ = Ia := Ideal.mk_ker
        rw [hker]
        exact sup_eq_left.mpr hIa_P
      have hPbar_prime : Pbar.IsPrime := by
        refine ⟨fun htop => hP.ne_top ?_, fun {u v} huv => ?_⟩
        · rw [← hPbar_comap, htop]; rfl
        · obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective u
          obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective v
          have hmem : a₁ * a₂ ∈ P := by
            rw [← hPbar_comap, Ideal.mem_comap, map_mul]
            exact huv
          rcases hP.mem_or_mem hmem with h1 | h2
          · exact Or.inl (Ideal.mem_map_of_mem mkIa h1)
          · exact Or.inr (Ideal.mem_map_of_mem mkIa h2)
      have hysBar_Pbar : Ideal.ofList ysBar ≤ Pbar := by
        rw [← hys_map, ← Ideal.map_ofList]
        refine Ideal.map_mono ?_
        rw [Ideal.ofList, Ideal.span_le]
        intro a ha
        exact hallP a (List.mem_cons_of_mem _ ha)
      have hPbar_max : Pbar = maximalIdeal Abar := hysBar_uniq Pbar hPbar_prime hysBar_Pbar
      calc P = Pbar.comap mkIa := hPbar_comap.symm
        _ = (maximalIdeal Abar).comap mkIa := congrArg _ hPbar_max
        _ = ((maximalIdeal A).map mkIa).comap mkIa := by rw [hmA_map]
        _ = maximalIdeal A := by
          rw [Ideal.comap_map_of_surjective mkIa Ideal.Quotient.mk_surjective]
          have hker : Ideal.comap mkIa ⊥ = Ia := Ideal.mk_ker
          rw [hker]
          exact sup_eq_left.mpr hIa_le
    have hkA_eq : kA = d := by
      have hkA_le : kA ≤ d := by
        have h1 : ((kA : ℕ) : WithBot ℕ∞) ≤ ((d : ℕ) : WithBot ℕ∞) := hkA ▸ hdimAbar_le
        exact_mod_cast h1
      let tA : Finset A := ((π x) :: ys).toFinset
      have htA_card : tA.card ≤ kA + 1 := by
        calc tA.card ≤ ((π x) :: ys).length := List.toFinset_card_le _
          _ = ysBar.length + 1 := by simp [ys]
          _ = kA + 1 := by rw [hysBar_len]
      have htA_le_m : Ideal.span (tA : Set A) ≤ maximalIdeal A := by
        rw [Ideal.span_le]
        intro a ha
        exact hcons_mem a (List.mem_toFinset.mp ha)
      have hm_min : maximalIdeal A ∈ (Ideal.span (tA : Set A)).minimalPrimes := by
        refine ⟨⟨(maximalIdeal.isMaximal A).isPrime, htA_le_m⟩, ?_⟩
        intro P ⟨hP, hspP⟩ _
        have heq := hcons_uniq P hP (fun a ha => hspP (Ideal.subset_span (List.mem_toFinset.mpr ha)))
        rw [heq]
      have hht := B43.krull_altitude_theorem (kA + 1) tA htA_card (maximalIdeal A) hm_min
      have hm1 := IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim (R := A)
      rw [hdimA] at hm1
      have hm2 : (maximalIdeal A).primeHeight = ((d + 1 : ℕ) : ℕ∞) := WithBot.coe_inj.mp hm1
      rw [hm2] at hht
      have hd1_le : d + 1 ≤ kA + 1 := by exact_mod_cast hht
      omega
    have hdimAbar : ringKrullDim Abar = ((d : ℕ) : WithBot ℕ∞) := hkA_eq ▸ hkA
    have hdimCbar : ringKrullDim Cbar = ((d : ℕ) : WithBot ℕ∞) :=
      le_antisymm hdimCbar_le (hdimAbar ▸ ringKrullDim_le_of_surjective πbar hπbar_surj)
    have hcons_len : ((π x) :: ys).length = d + 1 := by
      simp [ys, hysBar_len, hkA_eq]
    have hwA : B71.IsWeakRegSeq A ((π x) :: ys) :=
      B71.isWeakRegSeq_of_sop ((π x) :: ys) hcons_mem (hcons_len ▸ hdepthA)
        (fun P hP _ hall => hcons_uniq P hP hall)
    have hwAbar : B71.IsWeakRegSeq Abar ysBar := by
      have hwA' : B71.IsWeakRegSeq (R := A) (A ⧸ (⊥ : Ideal A)) ((π x) :: ys) :=
        (B71.isWeakRegSeq_congr (Submodule.quotEquivOfEqBot (⊥ : Ideal A) rfl).symm).mp hwA
      rw [B71.isWeakRegSeq_algebra_quot_iff] at hwA'
      suffices hwB : B71.IsWeakRegSeq (R := Abar) (Abar ⧸ (⊥ : Ideal Abar)) ysBar by
        exact (B71.isWeakRegSeq_congr (Submodule.quotEquivOfEqBot (⊥ : Ideal Abar) rfl)).mp hwB
      rw [B71.isWeakRegSeq_algebra_quot_iff]
      intro k hk zbar hzbar
      rw [← hys_map] at hk
      have hk_ys : k < ys.length := by simpa using hk
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective zbar
      have hget : ysBar[k]'(by rwa [← hys_map]) = mkIa (ys[k]'hk_ys) := by
        have : (ys.map mkIa)[k]'hk = mkIa (ys[k]'hk_ys) := List.getElem_map _
        simpa [hys_map] using this
      have htake : Ideal.ofList ((ysBar.take k).map (algebraMap Abar Abar)) =
          (Ideal.ofList (ys.take k)).map mkIa := by
        rw [← hys_map]
        simp [Algebra.id.map_eq_id, ← List.map_take, Ideal.map_ofList]
      rw [bot_sup_eq] at hzbar ⊢
      have hzbar' : mkIa (ys[k]'hk_ys) * mkIa b ∈ (Ideal.ofList (ys.take k)).map mkIa := by
        have h1 := hzbar
        rw [htake] at h1
        convert h1 using 2
        rw [Algebra.id.map_eq_id, RingHom.id_apply, hget]
      have hcomap : ys[k]'hk_ys * b ∈ ((Ideal.ofList (ys.take k)).map mkIa).comap mkIa := by
        rw [Ideal.mem_comap, map_mul]
        exact hzbar'
      rw [Ideal.comap_map_of_surjective mkIa Ideal.Quotient.mk_surjective] at hcomap
      have hker : Ideal.comap mkIa ⊥ = Ia := Ideal.mk_ker
      rw [hker, sup_comm] at hcomap
      have hstep_in : algebraMap A A (((π x) :: ys)[k + 1]'(Nat.succ_lt_succ hk_ys)) * b ∈
          (⊥ : Ideal A) ⊔ Ideal.ofList ((((π x) :: ys).take (k + 1)).map (algebraMap A A)) := by
        rw [bot_sup_eq, List.take_succ_cons, List.map_cons, B71.ofList_cons]
        simpa [Algebra.id.map_eq_id, Ia] using hcomap
      have hstep_out := hwA' (k + 1) (Nat.succ_lt_succ hk_ys) b hstep_in
      rw [bot_sup_eq, List.take_succ_cons, List.map_cons, B71.ofList_cons] at hstep_out
      have hstep_out' : b ∈ Ia ⊔ Ideal.ofList (ys.take k) := by
        simpa [Algebra.id.map_eq_id, Ia] using hstep_out
      have hmk_b : mkIa b ∈ (Ia ⊔ Ideal.ofList (ys.take k)).map mkIa :=
        Ideal.mem_map_of_mem mkIa hstep_out'
      rw [Ideal.map_sup] at hmk_b
      have hIa_zero : Ia.map mkIa = ⊥ := by
        have hmk0 : mkIa (π x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        dsimp only [Ia]
        rw [Ideal.map_span, Set.image_singleton, hmk0, Ideal.span_singleton_eq_bot]
      rw [hIa_zero, bot_sup_eq, ← htake] at hmk_b
      exact hmk_b
    have hdepthAbar : ((d : ℕ) : ℕ∞) ≤ IsLocalRing.depth (of.{0} Abar Abar) := by
      have h1 := B71.depth_ge_of_isWeakRegSeq hysBar_mem hwAbar
      rwa [hysBar_len, hkA_eq] at h1
    -- Now apply IH on (Cbar, Abar), Rees's lemma, and Nakayama on Ext^j_C(A, C)!
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hih : Subsingleton (Abelian.Ext.{0} (of.{0} Cbar Abar) (of.{0} Cbar Cbar) (k + 1)) :=
      ext_C_A_vanish d hπbar_surj hdimCbar hdimAbar hdepthAbar (k + 1) (Nat.succ_pos k)
    have hrees : Subsingleton (Abelian.Ext.{0} (of.{0} C Abar) (of.{0} C C) (k + 2)) :=
      B65.rees_ext_vanish (B := C) (C := Cbar) x
        (fun b hb => hxC (by change x * b = x * 0; rw [hb, mul_zero]))
        Ideal.Quotient.mk_surjective Ideal.mk_ker k Abar hih
    -- Short exact sequence 0 -> A --(· x)--> A -> Abar -> 0 of C-modules
    let mulX : A →ₗ[C] A := x • LinearMap.id
    have hmulX_inj : Function.Injective mulX := by
      intro a₁ a₂ h12
      exact hxA (by
        change π x * a₁ = π x * a₂
        simpa [mulX, Algebra.smul_def] using h12)
    let projA : A →ₗ[C] Abar :=
      { toFun := mkIa
        map_add' := map_add mkIa
        map_smul' := fun _ _ => rfl }
    have hprojA_surj : Function.Surjective projA := Ideal.Quotient.mk_surjective
    have hker_mulX : LinearMap.range mulX = LinearMap.ker projA := by
      ext a
      simp only [LinearMap.mem_range, LinearMap.mem_ker, projA, LinearMap.coe_mk, AddHom.coe_mk]
      have hmulX_eq : ∀ y : A, mulX y = π x * y := fun y => Algebra.smul_def x y
      simp_rw [hmulX_eq]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
    let SA := B65.mkSES mulX projA (by
      apply LinearMap.ext; intro a
      have : mulX a ∈ LinearMap.ker projA := by rw [← hker_mulX]; exact ⟨a, rfl⟩
      exact this)
    have hSA : SA.ShortExact :=
      B65.mkSES_shortExact mulX projA hmulX_inj hprojA_surj hker_mulX
    letI : Module C (Abelian.Ext.{0} (of.{0} C A) (of.{0} C C) (k + 1)) :=
      B65.extRightModule (of.{0} C A) (of.{0} C C) (k + 1)
    haveI : Module.Finite C (Abelian.Ext.{0} (of.{0} C A) (of.{0} C C) (k + 1)) :=
      B65.ext_fg_of_noetherian (k + 1) (Nat.succ_pos k) A
    have htop_le : (⊤ : Submodule C (Abelian.Ext.{0} (of.{0} C A) (of.{0} C C) (k + 1))) ≤
        maximalIdeal C • ⊤ := by
      intro e _
      have h0 : hSA.extClass.comp e (show 1 + (k + 1) = k + 2 by omega) = 0 := hrees.elim _ _
      obtain ⟨e', he'⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSA (of.{0} C C) e
        (show 1 + (k + 1) = k + 2 by omega) h0
      let e'' : Abelian.Ext.{0} (of.{0} C A) (of.{0} C C) (k + 1) := e'
      have hsm : x • e'' = e := by
        change e''.comp (Abelian.Ext.mk₀ (ofHom (x • LinearMap.id))) (add_zero (k + 1)) = e
        rw [← B65.ext_smul_comm]
        exact he'
      rw [← hsm]
      exact Submodule.smul_mem_smul hxm Submodule.mem_top
    have hbot : (⊤ : Submodule C (Abelian.Ext.{0} (of.{0} C A) (of.{0} C C) (k + 1))) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal C) ⊤
        Module.Finite.fg_top htop_le (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    refine ⟨fun e₁ e₂ => ?_⟩
    have h1 : e₁ = 0 := (Submodule.eq_bot_iff _).mp hbot e₁ Submodule.mem_top
    have h2 : e₂ = 0 := (Submodule.eq_bot_iff _).mp hbot e₂ Submodule.mem_top
    rw [h1, h2]

/-! ### Canonical Module `Omega C A = Hom_C(A, C)` and Hom-Ext Change of Rings -/

@[ext]
structure Omega (C A : Type) [CommRing C] [CommRing A] [Algebra C A] where
  val : A →ₗ[C] C

section OmegaModule

variable {C A : Type} [CommRing C] [CommRing A] [Algebra C A]

def mulLeftCLinear (a : A) : A →ₗ[C] A where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    ring

instance : AddCommGroup (Omega C A) where
  zero := ⟨0⟩
  add φ ψ := ⟨φ.val + ψ.val⟩
  neg φ := ⟨-φ.val⟩
  sub φ ψ := ⟨φ.val - ψ.val⟩
  nsmul n φ := ⟨n • φ.val⟩
  zsmul z φ := ⟨z • φ.val⟩
  add_assoc a b c := Omega.ext (add_assoc a.val b.val c.val)
  zero_add a := Omega.ext (zero_add a.val)
  add_zero a := Omega.ext (add_zero a.val)
  nsmul_zero a := Omega.ext (zero_smul ℕ a.val)
  nsmul_succ n a := Omega.ext (succ_nsmul a.val n)
  sub_eq_add_neg a b := Omega.ext (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := Omega.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := Omega.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Omega.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := Omega.ext (neg_add_cancel a.val)
  add_comm a b := Omega.ext (add_comm a.val b.val)

instance : SMul A (Omega C A) where
  smul a φ := ⟨φ.val.comp (mulLeftCLinear (C := C) a)⟩

instance : Module A (Omega C A) where
  one_smul φ := Omega.ext (LinearMap.ext fun x => by change φ.val (1 * x) = φ.val x; rw [one_mul])
  mul_smul a b φ := Omega.ext (LinearMap.ext fun x => by
    change φ.val ((a * b) * x) = φ.val (b * (a * x))
    congr 1; ring)
  smul_zero a := Omega.ext (LinearMap.ext fun _ => rfl)
  smul_add a φ ψ := Omega.ext (LinearMap.ext fun _ => rfl)
  add_smul a b φ := Omega.ext (LinearMap.ext fun x => by
    change φ.val ((a + b) * x) = φ.val (a * x) + φ.val (b * x); rw [add_mul, map_add])
  zero_smul φ := Omega.ext (LinearMap.ext fun x => by
    change φ.val (0 * x) = 0; rw [zero_mul, map_zero])

def adjFwd {M : Type} [AddCommGroup M] [Module A M] [Module C M] [IsScalarTower C A M]
    (f : M →ₗ[A] Omega C A) : M →ₗ[C] C where
  toFun m := (f m).val 1
  map_add' m₁ m₂ := by
    change (f (m₁ + m₂)).val 1 = (f m₁).val 1 + (f m₂).val 1
    rw [map_add]; rfl
  map_smul' c m := by
    simp only [RingHom.id_apply]
    have hsm : c • m = (algebraMap C A c) • m := (IsScalarTower.algebraMap_smul A c m).symm
    rw [hsm, map_smul]
    change (f m).val (algebraMap C A c * 1) = c • (f m).val 1
    rw [← Algebra.smul_def, map_smul]

def adjBwd {M : Type} [AddCommGroup M] [Module A M] [Module C M] [IsScalarTower C A M]
    (g : M →ₗ[C] C) : M →ₗ[A] Omega C A where
  toFun m :=
    ⟨{ toFun := fun a => g (a • m)
       map_add' := fun a₁ a₂ => by rw [add_smul, map_add]
       map_smul' := fun c a => by
         simp only [RingHom.id_apply]
         rw [← IsScalarTower.algebraMap_smul A c a, smul_assoc,
           IsScalarTower.algebraMap_smul, map_smul] }⟩
  map_add' m₁ m₂ := Omega.ext (LinearMap.ext fun a => by
    change g (a • (m₁ + m₂)) = g (a • m₁) + g (a • m₂)
    rw [smul_add, map_add])
  map_smul' a₀ m := Omega.ext (LinearMap.ext fun a => by
    change g (a • (a₀ • m)) = g ((a₀ * a) • m)
    rw [← mul_smul, mul_comm])

lemma adjFwd_adjBwd {M : Type} [AddCommGroup M] [Module A M] [Module C M] [IsScalarTower C A M]
    (g : M →ₗ[C] C) : adjFwd (C := C) (A := A) (adjBwd g) = g := by
  apply LinearMap.ext; intro m
  change g ((1 : A) • m) = g m
  rw [one_smul]

lemma adjBwd_adjFwd {M : Type} [AddCommGroup M] [Module A M] [Module C M] [IsScalarTower C A M]
    (f : M →ₗ[A] Omega C A) : adjBwd (adjFwd f) = f := by
  apply LinearMap.ext; intro m
  apply Omega.ext; apply LinearMap.ext; intro a
  change (f (a • m)).val 1 = (f m).val a
  rw [map_smul]
  change (f m).val (a * 1) = (f m).val a
  rw [mul_one]

/-- `Ext^j_C(Fin r → A, C) = 0` for `j ≥ 1` whenever `Ext^j_C(A, C) = 0` for `j ≥ 1`. -/
lemma ext_C_fin_A_vanish
    (hvan : ∀ j : ℕ, 1 ≤ j → Subsingleton (Abelian.Ext.{0} (of.{0} C A) (of.{0} C C) j)) :
    ∀ (r : ℕ) (j : ℕ), 1 ≤ j →
      Subsingleton (Abelian.Ext.{0} (of.{0} C (Fin r → A)) (of.{0} C C) j)
  | 0, j, _ => by
    refine ⟨fun e₁ e₂ => ?_⟩
    have hid0 : (𝟙 (of.{0} C (Fin 0 → A))) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      ext i
      exact Fin.elim0 i
    have h0 : ∀ e : Abelian.Ext.{0} (of.{0} C (Fin 0 → A)) (of.{0} C C) j, e = 0 := fun e => by
      rw [← CategoryTheory.Abelian.Ext.mk₀_id_comp e, hid0,
        CategoryTheory.Abelian.Ext.mk₀_zero, CategoryTheory.Abelian.Ext.zero_comp]
    rw [h0 e₁, h0 e₂]
  | r + 1, j, hj => by
    let z0 : Fin r → A := 0
    let inl : A →ₗ[C] (Fin (r + 1) → A) :=
      { toFun := fun a => Fin.cons a z0
        map_add' := fun a b => by
          ext i; refine Fin.cases (by simp) (fun k => by simp [z0]) i
        map_smul' := fun c a => by
          ext i; refine Fin.cases (by simp) (fun k => by simp [z0]) i }
    let fst : (Fin (r + 1) → A) →ₗ[C] (Fin r → A) :=
      { toFun := fun w k => w k.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinl_inj : Function.Injective inl := fun a b hab => congrFun hab 0
    have hfst_surj : Function.Surjective fst :=
      fun v => ⟨Fin.cons (0 : A) v, by ext k; simp [fst]⟩
    have hker : LinearMap.range inl = LinearMap.ker fst := by
      ext w
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨a, rfl⟩
        ext k; simp [fst, inl, z0]
      · intro hw
        refine ⟨w 0, ?_⟩
        ext i
        refine Fin.cases rfl (fun k => ?_) i
        change z0 k = w k.succ
        have hk0 : w k.succ = 0 := congrFun hw k
        rw [hk0]; rfl
    let S := B65.mkSES inl fst (by ext a k; simp [fst, inl, z0])
    have hS : S.ShortExact := B65.mkSES_shortExact inl fst hinl_inj hfst_surj hker
    exact B65.ext_subsingleton_of_ses hS (of.{0} C C) j (hvan j hj)
      (ext_C_fin_A_vanish hvan r j hj)

/-- Derived Hom-Ext change of rings: if `Ext^j_C(A, C) = 0` for all `j ≥ 1` and `A` is Noetherian,
    then for every `i ≥ 0` and every f.g. `A`-module `N`,
    `Subsingleton (Ext^i_C(N, C)) → Subsingleton (Ext^i_A(N, Omega C A))`. -/
lemma ext_omega_vanish_of_ext_C_vanish [IsNoetherianRing A]
    (hvan : ∀ j : ℕ, 1 ≤ j → Subsingleton (Abelian.Ext.{0} (of.{0} C A) (of.{0} C C) j)) :
    ∀ (i : ℕ) (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N]
      [Module C N] [IsScalarTower C A N],
      Subsingleton (Abelian.Ext.{0} (of.{0} C N) (of.{0} C C) i) →
      Subsingleton (Abelian.Ext.{0} (of.{0} A N) (of.{0} A (Omega C A)) i)
  | 0, N, _, _, _, _, _, hC => by
    refine ⟨fun e₁ e₂ => ?_⟩
    apply CategoryTheory.Abelian.Ext.homEquiv₀.injective
    apply ModuleCat.hom_ext
    have hf12 : adjFwd (C := C) (A := A) (CategoryTheory.Abelian.Ext.homEquiv₀ e₁).hom =
        adjFwd (C := C) (A := A) (CategoryTheory.Abelian.Ext.homEquiv₀ e₂).hom := by
      have hmk : CategoryTheory.Abelian.Ext.mk₀
          (ofHom (adjFwd (C := C) (A := A) (CategoryTheory.Abelian.Ext.homEquiv₀ e₁).hom)) =
        CategoryTheory.Abelian.Ext.mk₀
          (ofHom (adjFwd (C := C) (A := A) (CategoryTheory.Abelian.Ext.homEquiv₀ e₂).hom)) :=
        hC.elim _ _
      exact congrArg ModuleCat.Hom.hom
        ((CategoryTheory.Abelian.Ext.mk₀_bijective (of.{0} C N) (of.{0} C C)).1 hmk)
    calc (CategoryTheory.Abelian.Ext.homEquiv₀ e₁).hom
        = adjBwd (adjFwd (C := C) (A := A) (CategoryTheory.Abelian.Ext.homEquiv₀ e₁).hom) :=
          (adjBwd_adjFwd _).symm
      _ = adjBwd (adjFwd (C := C) (A := A) (CategoryTheory.Abelian.Ext.homEquiv₀ e₂).hom) :=
          congrArg _ hf12
      _ = (CategoryTheory.Abelian.Ext.homEquiv₀ e₂).hom := adjBwd_adjFwd _
  | 1, N, _, _, _, _, _, hC => by
    obtain ⟨r, gA, hgA⟩ := Module.Finite.exists_fin' A N
    let K := LinearMap.ker gA
    haveI : Projective (of.{0} A (Fin r → A)) := ModuleCat.projective_of_free (Pi.basisFun A (Fin r))
    let fC : K →ₗ[C] (Fin r → A) := K.subtype.restrictScalars C
    let gC : (Fin r → A) →ₗ[C] N := gA.restrictScalars C
    let SC := B65.mkSES fC gC (by ext x; exact x.2)
    have hSC : SC.ShortExact :=
      B65.mkSES_shortExact fC gC Subtype.val_injective hgA (by ext y; simp [fC, gC, K])
    rw [B65.ext1_subsingleton_iff K.subtype gA Subtype.val_injective hgA (by ext y; simp [K])]
    intro φA
    let φC : K →ₗ[C] C := adjFwd (C := C) (A := A) φA
    have h0 : hSC.extClass.comp (Abelian.Ext.mk₀ (ofHom φC)) (add_zero 1) = 0 := hC.elim _ _
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSC (of.{0} C C)
      (Abelian.Ext.mk₀ (ofHom φC)) (add_zero 1) h0
    let ψC : (Fin r → A) →ₗ[C] C := (Abelian.Ext.homEquiv₀ x₂).hom
    have hψC_comp : ψC.comp fC = φC := by
      have hmk : Abelian.Ext.mk₀ (ofHom ψC) = x₂ := Abelian.Ext.mk₀_homEquiv₀_apply x₂
      rw [← hmk, Abelian.Ext.mk₀_comp_mk₀] at hx₂
      exact congrArg ModuleCat.Hom.hom
        ((Abelian.Ext.mk₀_bijective (of.{0} C K) (of.{0} C C)).1 hx₂)
    refine ⟨adjBwd (C := C) (A := A) ψC, ?_⟩
    have hinj : adjFwd (C := C) (A := A) ((adjBwd (C := C) (A := A) ψC).comp K.subtype) =
        adjFwd (C := C) (A := A) φA := by
      have hnat : adjFwd (C := C) (A := A) ((adjBwd (C := C) (A := A) ψC).comp K.subtype) =
          (adjFwd (C := C) (A := A) (adjBwd (C := C) (A := A) ψC)).comp fC := rfl
      rw [hnat, adjFwd_adjBwd, hψC_comp]
    calc (adjBwd (C := C) (A := A) ψC).comp K.subtype
        = adjBwd (adjFwd (C := C) (A := A) ((adjBwd (C := C) (A := A) ψC).comp K.subtype)) :=
          (adjBwd_adjFwd _).symm
      _ = adjBwd (adjFwd (C := C) (A := A) φA) := congrArg _ hinj
      _ = φA := adjBwd_adjFwd _
  | k + 2, N, _, _, _, _, _, hC => by
    obtain ⟨r, gA, hgA⟩ := Module.Finite.exists_fin' A N
    let K := LinearMap.ker gA
    haveI : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    letI : Module C K := Submodule.module' K
    haveI : IsScalarTower C A K := Submodule.isScalarTower K
    let SA := B65.mkSES K.subtype gA (by ext x; exact x.2)
    have hSA : SA.ShortExact :=
      B65.mkSES_shortExact K.subtype gA Subtype.val_injective hgA (by ext y; simp [K])
    haveI : Projective SA.X₂ := ModuleCat.projective_of_free (Pi.basisFun A (Fin r))
    let fC : K →ₗ[C] (Fin r → A) :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let gC : (Fin r → A) →ₗ[C] N := gA.restrictScalars C
    let SC := B65.mkSES fC gC (by ext x; exact x.2)
    have hSC : SC.ShortExact :=
      B65.mkSES_shortExact fC gC Subtype.val_injective hgA (by ext y; simp [fC, gC, K])
    have hFC : Subsingleton (Abelian.Ext.{0} (of.{0} C (Fin r → A)) (of.{0} C C) (k + 1)) :=
      ext_C_fin_A_vanish hvan r (k + 1) (Nat.succ_pos k)
    have hKC : Subsingleton (Abelian.Ext.{0} (of.{0} C K) (of.{0} C C) (k + 1)) := by
      refine ⟨fun e₁ e₂ => ?_⟩
      have h0 : ∀ e : Abelian.Ext.{0} (of.{0} C K) (of.{0} C C) (k + 1), e = 0 := fun e => by
        have he0 : hSC.extClass.comp e (show 1 + (k + 1) = k + 2 by omega) = 0 := hC.elim _ _
        obtain ⟨w, hw⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSC (of.{0} C C) e
          (show 1 + (k + 1) = k + 2 by omega) he0
        have hw0 : w = 0 := hFC.elim w 0
        rw [← hw, hw0, Abelian.Ext.comp_zero]
      rw [h0 e₁, h0 e₂]
    have hKA : Subsingleton (Abelian.Ext.{0} (of.{0} A K) (of.{0} A (Omega C A)) (k + 1)) :=
      ext_omega_vanish_of_ext_C_vanish hvan (k + 1) K hKC
    exact (B65.ext_dimShift_succ_subsingleton hSA (of.{0} A (Omega C A))
      (k + 1) (Nat.succ_pos k)).mpr hKA

end OmegaModule
/-- In a 0-dimensional Gorenstein local ring `R` with socle witness `z₀ ≠ 0` (`m_R · z₀ = 0`),
    every element `z` annihilated by `m_R` lies in `Ideal.span {z₀}`. -/
lemma socle_eq_span_singleton_of_gorensteinLocal {R : Type} [CommRing R] [IsGorensteinLocalRing R]
    {z₀ : R} (hz₀0 : z₀ ≠ 0) (hz₀_ann : ∀ w ∈ maximalIdeal R, w * z₀ = 0)
    {z : R} (hz_ann : ∀ w ∈ maximalIdeal R, w * z = 0) :
    z ∈ Ideal.span {z₀} := by
  refine Classical.byContradiction fun hz_not => ?_
  let mR := maximalIdeal R
  have hz0 : z ≠ 0 := fun h0 => hz_not (h0 ▸ Submodule.zero_mem _)
  let I₀ : Ideal R := Ideal.span {z₀}
  let Iz : Ideal R := Ideal.span {z}
  have hdisj : I₀ ⊓ Iz = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    refine Classical.byContradiction fun hv0 => ?_
    have hv' : v ≠ 0 := fun h => hv0 (Ideal.mem_bot.mpr h)
    obtain ⟨u₁, hu₁⟩ := Ideal.mem_span_singleton.mp hv.1
    obtain ⟨u₂, hu₂⟩ := Ideal.mem_span_singleton.mp hv.2
    have hu₂_not_m : u₂ ∉ mR := by
      intro hu₂m
      apply hv'
      rw [hu₂, mul_comm, hz_ann u₂ hu₂m]
    have hu₂_unit : IsUnit u₂ := IsLocalRing.not_mem_maximalIdeal.mp hu₂_not_m
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv'.mp hu₂_unit
    apply hz_not
    rw [Ideal.mem_span_singleton]
    refine ⟨w * u₁, (calc z₀ * (w * u₁) = w * (z₀ * u₁) := by ring
      _ = w * v := by rw [hu₁]
      _ = w * (z * u₂) := by rw [hu₂]
      _ = (w * u₂) * z := by ring
      _ = 1 * z := by rw [hw]
      _ = z := one_mul z).symm⟩
  let ι₀ : ResidueField R →ₗ[R] R :=
    Submodule.liftQ mR (LinearMap.toSpanSingleton R R z₀) (fun w hw => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact hz₀_ann w hw)
  let ιz : ResidueField R →ₗ[R] R :=
    Submodule.liftQ mR (LinearMap.toSpanSingleton R R z) (fun w hw => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact hz_ann w hw)
  let W : Ideal R := I₀ ⊔ Iz
  let sumMap0 : (ResidueField R × ResidueField R) →ₗ[R] R := ι₀.coprod ιz
  have hsum_mem : ∀ p : ResidueField R × ResidueField R, sumMap0 p ∈ W := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨r₁, rfl⟩ := Submodule.Quotient.mk_surjective mR q₁
    obtain ⟨r₂, rfl⟩ := Submodule.Quotient.mk_surjective mR q₂
    change r₁ * z₀ + r₂ * z ∈ I₀ ⊔ Iz
    exact Submodule.add_mem_sup (Ideal.mul_mem_left I₀ r₁ (Ideal.subset_span rfl))
      (Ideal.mul_mem_left Iz r₂ (Ideal.subset_span rfl))
  let sumMap : (ResidueField R × ResidueField R) →ₗ[R] W := sumMap0.codRestrict W hsum_mem
  have hsum_bij : Function.Bijective sumMap := by
    constructor
    · rintro ⟨q₁, q₂⟩ ⟨q₁', q₂'⟩ h12
      obtain ⟨r₁, rfl⟩ := Submodule.Quotient.mk_surjective mR q₁
      obtain ⟨r₂, rfl⟩ := Submodule.Quotient.mk_surjective mR q₂
      obtain ⟨r₁', rfl⟩ := Submodule.Quotient.mk_surjective mR q₁'
      obtain ⟨r₂', rfl⟩ := Submodule.Quotient.mk_surjective mR q₂'
      have heq : r₁ * z₀ + r₂ * z = r₁' * z₀ + r₂' * z := congrArg Subtype.val h12
      have hmem_inf : (r₁ - r₁') * z₀ ∈ I₀ ⊓ Iz := by
        refine ⟨Ideal.mul_mem_left I₀ _ (Ideal.subset_span rfl), ?_⟩
        have : (r₁ - r₁') * z₀ = (r₂' - r₂) * z := by linear_combination heq
        rw [this]
        exact Ideal.mul_mem_left Iz _ (Ideal.subset_span rfl)
      have h0_1 : (r₁ - r₁') * z₀ = 0 := Ideal.mem_bot.mp (hdisj ▸ hmem_inf)
      have h0_2 : (r₂ - r₂') * z = 0 := by linear_combination heq - h0_1
      have hm1 : r₁ - r₁' ∈ mR := by
        refine Classical.byContradiction fun hnm => ?_
        have hu : IsUnit (r₁ - r₁') := IsLocalRing.not_mem_maximalIdeal.mp hnm
        exact hz₀0 (hu.mul_left_cancel (by rw [h0_1, mul_zero]))
      have hm2 : r₂ - r₂' ∈ mR := by
        refine Classical.byContradiction fun hnm => ?_
        have hu : IsUnit (r₂ - r₂') := IsLocalRing.not_mem_maximalIdeal.mp hnm
        exact hz0 (hu.mul_left_cancel (by rw [h0_2, mul_zero]))
      exact Prod.ext ((Submodule.Quotient.eq mR).mpr hm1) ((Submodule.Quotient.eq mR).mpr hm2)
    · rintro ⟨w, hw⟩
      rw [Submodule.mem_sup] at hw
      obtain ⟨a, ha, b, hb, rfl⟩ := hw
      obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨r₂, rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨(Submodule.Quotient.mk r₁, Submodule.Quotient.mk r₂), Subtype.ext ?_⟩
      change r₁ * z₀ + r₂ * z = z₀ * r₁ + z * r₂
      ring
  let eW : (ResidueField R × ResidueField R) ≃ₗ[R] W := LinearEquiv.ofBijective sumMap hsum_bij
  let p₀ : W →ₗ[R] R := (ι₀.comp (LinearMap.fst R (ResidueField R) (ResidueField R))).comp eW.symm.toLinearMap
  have hp₀_z₀ : p₀ ⟨z₀, Submodule.mem_sup_left (Ideal.subset_span rfl)⟩ = z₀ := by
    have heW : eW (Submodule.Quotient.mk (p := mR) 1, 0) =
        ⟨z₀, Submodule.mem_sup_left (Ideal.subset_span rfl)⟩ := by
      apply Subtype.ext
      show sumMap0 (Submodule.Quotient.mk (p := mR) 1, 0) = z₀
      dsimp only [sumMap0, LinearMap.coprod_apply]
      rw [map_zero]
      change (1 : R) * z₀ + 0 = z₀
      rw [one_mul, add_zero]
    have hsymm : eW.symm ⟨z₀, Submodule.mem_sup_left (Ideal.subset_span rfl)⟩ =
        (Submodule.Quotient.mk (p := mR) 1, 0) := by
      rw [← heW, LinearEquiv.symm_apply_apply]
    change ι₀ ((eW.symm ⟨z₀, _⟩).1) = z₀
    rw [hsymm]
    change (1 : R) * z₀ = z₀
    exact one_mul z₀
  have hp₀_z : p₀ ⟨z, Submodule.mem_sup_right (Ideal.subset_span rfl)⟩ = 0 := by
    have heW : eW (0, Submodule.Quotient.mk (p := mR) 1) =
        ⟨z, Submodule.mem_sup_right (Ideal.subset_span rfl)⟩ := by
      apply Subtype.ext
      show sumMap0 (0, Submodule.Quotient.mk (p := mR) 1) = z
      dsimp only [sumMap0, LinearMap.coprod_apply]
      rw [map_zero]
      change 0 + (1 : R) * z = z
      rw [zero_add, one_mul]
    have hsymm : eW.symm ⟨z, Submodule.mem_sup_right (Ideal.subset_span rfl)⟩ =
        (0, Submodule.Quotient.mk (p := mR) 1) := by
      rw [← heW, LinearEquiv.symm_apply_apply]
    change ι₀ ((eW.symm ⟨z, _⟩).1) = 0
    rw [hsymm, map_zero]
  haveI : Module.Finite R (R ⧸ W) :=
    Module.Finite.of_surjective (Submodule.mkQ W) (Submodule.mkQ_surjective W)
  have hExt1 : Subsingleton (Abelian.Ext.{0} (of.{0} R (R ⧸ W)) (of.{0} R R) 1) :=
    (S3.gorensteinLocal_zero_depth_selfInjective_and_dim_zero hz₀0 hz₀_ann).1 (R ⧸ W) 1 le_rfl
  haveI : Projective (of.{0} R R) := ModuleCat.projective_of_free (Basis.singleton Unit R)
  obtain ⟨P₀, hP₀⟩ := (B65.ext1_subsingleton_iff (Y := R) W.subtype W.mkQ Subtype.val_injective
    (Submodule.mkQ_surjective W) ((Submodule.range_subtype W).trans (Submodule.ker_mkQ W).symm)).mp
    hExt1 p₀
  let u : R := P₀ 1
  have hP₀_apply : ∀ r : R, P₀ r = u * r := fun r => by
    calc P₀ r = P₀ (r • (1 : R)) := by rw [smul_eq_mul, mul_one]
      _ = r • P₀ 1 := map_smul P₀ r 1
      _ = u * r := mul_comm r u
  have huz0 : u * z = 0 := by
    rw [← hP₀_apply z]
    have := congrArg (fun l : W →ₗ[R] R => l ⟨z, Submodule.mem_sup_right (Ideal.subset_span rfl)⟩) hP₀
    simpa [hp₀_z] using this
  have hum : u ∈ mR := by
    refine Classical.byContradiction fun hunm => ?_
    have hu : IsUnit u := IsLocalRing.not_mem_maximalIdeal.mp hunm
    exact hz0 (hu.mul_left_cancel (by rw [huz0, mul_zero]))
  have huz₀0 : u * z₀ = 0 := hz₀_ann u hum
  have huz₀_eq : u * z₀ = z₀ := by
    rw [← hP₀_apply z₀]
    have := congrArg (fun l : W →ₗ[R] R => l ⟨z₀, Submodule.mem_sup_left (Ideal.subset_span rfl)⟩) hP₀
    simpa [hp₀_z₀] using this
  exact hz₀0 (huz₀_eq.symm.trans huz₀0)
/-- Over a Gorenstein local ring `C` of dimension `d` with surjective `π : C →+* A` onto a local
    domain `A` of the same dimension `d`, `Omega C A` is finitely generated over `A`, torsion-free
    over `A`, and isomorphic (`A`-linearly) to a nonzero ideal `J ≤ A`. -/
lemma omega_iso_nonzero_ideal {C A : Type} [CommRing C] [IsGorensteinLocalRing C]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [Algebra C A] (hπ : Function.Surjective (algebraMap C A))
    {d : ℕ} (hdimC : ringKrullDim C = ((d : ℕ) : WithBot ℕ∞))
    (hdimA : ringKrullDim A = ((d : ℕ) : WithBot ℕ∞)) :
    ∃ (J : Ideal A), J ≠ ⊥ ∧ Nonempty (Omega C A ≃ₗ[A] J) := by
  let π : C →+* A := algebraMap C A
  let P : Ideal C := RingHom.ker π
  let eCA : (C ⧸ P) ≃+* A := RingHom.quotientKerEquivOfSurjective hπ
  haveI : IsDomain (C ⧸ P) := eCA.toMulEquiv.isDomain A
  haveI : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).mp inferInstance
  have hdimCP : ringKrullDim (C ⧸ P) = ((d : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv eCA, hdimA]
  -- P is a minimal prime of C
  have hP_min : P ∈ minimalPrimes C := by
    refine ⟨⟨‹P.IsPrime›, bot_le⟩, ?_⟩
    rintro Q ⟨hQ_prime, _⟩ hQP
    refine Classical.byContradiction fun hnot => ?_
    have hlt : Q < P := lt_of_le_of_ne hQP fun heq => hnot heq.ge
    obtain ⟨s, hslen, hshead⟩ := S4.exists_ltSeries_from_prime P hdimCP
    have hlt' : (⟨Q, hQ_prime⟩ : PrimeSpectrum C) < s.head := by
      rw [hshead]; exact hlt
    let s' := s.cons ⟨Q, hQ_prime⟩ hlt'
    have hge : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim C := by
      rw [ringKrullDim, Order.krullDim]
      refine le_trans ?_ (le_iSup (fun t : LTSeries (PrimeSpectrum C) => (t.length : WithBot ℕ∞)) s')
      simp [s', hslen]
    rw [hdimC] at hge
    have : d + 1 ≤ d := by exact_mod_cast hge
    omega
  -- Step 1: Omega C A is finitely generated over A
  haveI : Module.Finite A (Omega C A) := by
    let eval1 : (A →ₗ[C] C) →ₗ[C] C :=
      { toFun := fun l => l 1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heval1_inj : Function.Injective eval1 := by
      intro l₁ l₂ h12
      apply LinearMap.ext; intro a
      obtain ⟨c, rfl⟩ := hπ a
      have hc1 : π c = c • (1 : A) := by rw [Algebra.smul_def, mul_one]
      rw [hc1, map_smul, map_smul]
      exact congrArg (c • ·) h12
    haveI : Module.Finite C (A →ₗ[C] C) := Module.Finite.of_injective eval1 heval1_inj
    obtain ⟨sC, hsC⟩ := (Module.Finite.fg_top : (⊤ : Submodule C (A →ₗ[C] C)).FG)
    let sΩ : Finset (Omega C A) := sC.image Omega.mk
    refine Module.finite_def.mpr ⟨sΩ, le_antisymm le_top ?_⟩
    intro φ _
    have hmem : φ.val ∈ Submodule.span C (sC : Set (A →ₗ[C] C)) := hsC ▸ Submodule.mem_top
    suffices haux : ∀ l ∈ Submodule.span C (sC : Set (A →ₗ[C] C)),
        (⟨l⟩ : Omega C A) ∈ Submodule.span A (sΩ : Set (Omega C A)) from haux φ.val hmem
    intro l hl
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hl
    · intro l₀ hl₀
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl₀))
    · exact Submodule.zero_mem _
    · intro l₁ l₂ _ _ h₁ h₂
      exact Submodule.add_mem _ h₁ h₂
    · intro c l₀ _ h₀
      have hsm : (⟨c • l₀⟩ : Omega C A) = (π c) • ⟨l₀⟩ := by
        apply Omega.ext; apply LinearMap.ext; intro a
        change c * l₀ a = l₀ (π c * a)
        have hca : π c * a = c • a := (Algebra.smul_def c a).symm
        rw [hca, map_smul, smul_eq_mul]
      rw [hsm]
      exact Submodule.smul_mem _ (π c) h₀
  -- Step 2: Any y ∈ C annihilated by P and by some c₀ ∉ P is 0; hence Omega C A is torsion-free over A
  have hC_tf : ∀ {y c₀ : C}, (∀ w ∈ P, w * y = 0) → c₀ ∉ P → c₀ * y = 0 → y = 0 := by
    intro y c₀ hyP hc₀P hc₀y
    refine Classical.byContradiction fun hy0 => ?_
    let Cy : Ideal C := Ideal.span {y}
    haveI : Nontrivial Cy := by
      refine ⟨⟨y, Ideal.subset_span rfl⟩, 0, fun h => hy0 (congrArg Subtype.val h)⟩
    obtain ⟨Q, hQ_Cy⟩ := associatedPrimes.nonempty C Cy
    have hQ_C : Q ∈ associatedPrimes C C :=
      associatedPrimes.subset_of_injective (f := Cy.subtype) Subtype.val_injective hQ_Cy
    have hQ_min : Q ∈ minimalPrimes C := S3.gorensteinLocal_associatedPrimes_minimal hQ_C
    obtain ⟨_, ⟨z, hz⟩, hQz⟩ := hQ_Cy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hPQ : P ≤ Q := by
      intro w hw
      rw [hQz, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      apply Subtype.ext
      change w * (y * r) = 0
      calc w * (y * r) = r * (w * y) := by ring
        _ = r * 0 := by rw [hyP w hw]
        _ = 0 := mul_zero r
    have hc₀Q : c₀ ∈ Q := by
      rw [hQz, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      apply Subtype.ext
      change c₀ * (y * r) = 0
      calc c₀ * (y * r) = r * (c₀ * y) := by ring
        _ = r * 0 := by rw [hc₀y]
        _ = 0 := mul_zero r
    have hQP : Q ≤ P := hQ_min.2 ⟨‹P.IsPrime›, bot_le⟩ hPQ
    exact hc₀P (hQP hc₀Q)
  have hΩ_tf : ∀ {a : A} {φ : Omega C A}, a ≠ 0 → a • φ = 0 → φ = 0 := by
    intro a φ ha0 haφ
    obtain ⟨c₀, rfl⟩ := hπ a
    have hc₀P : c₀ ∉ P := fun hm => ha0 hm
    apply Omega.ext; apply LinearMap.ext; intro x
    have hyP : ∀ w ∈ P, w * φ.val x = 0 := by
      intro w hw
      calc w * φ.val x = φ.val (w • x) := (map_smul φ.val w x).symm
        _ = φ.val (π w * x) := by rw [Algebra.smul_def]
        _ = φ.val (0 * x) := by rw [RingHom.mem_ker.mp hw]
        _ = 0 := by rw [zero_mul, map_zero]
    have hc₀y : c₀ * φ.val x = 0 := by
      calc c₀ * φ.val x = φ.val (c₀ • x) := (map_smul φ.val c₀ x).symm
        _ = φ.val (π c₀ * x) := by rw [Algebra.smul_def]
        _ = (π c₀ • φ).val x := rfl
        _ = 0 := by rw [haφ]; rfl
    exact hC_tf hyP hc₀P hc₀y
  -- Step 3: Localize C at minimal prime P to get 1-dim socle and construct nonzero φ₀ : Omega C A
  let CP := Localization.AtPrime P
  let loc : C →+* CP := algebraMap C CP
  letI : IsGorensteinLocalRing CP := B65.gorensteinLocal_localization P
  have hmCP_eq : maximalIdeal CP = P.map loc := by
    have hcomap : (maximalIdeal CP).comap loc = P :=
      IsLocalization.AtPrime.comap_maximalIdeal CP P
    calc maximalIdeal CP = ((maximalIdeal CP).comap loc).map loc :=
          (IsLocalization.map_comap P.primeCompl CP (maximalIdeal CP)).symm
      _ = P.map loc := congrArg _ hcomap
  have hall_CP : ∀ q : Ideal CP, q.IsPrime → q = maximalIdeal CP := by
    intro q hq
    haveI : q.IsPrime := hq
    let qC : Ideal C := q.comap loc
    haveI : qC.IsPrime := Ideal.IsPrime.comap loc
    have hqC_le : qC ≤ P := by
      intro r hr
      refine Classical.byContradiction fun hrP => ?_
      have hu : IsUnit (loc r) := IsLocalization.map_units CP (⟨r, hrP⟩ : P.primeCompl)
      exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hr hu)
    have hqC_eq : qC = P := le_antisymm hqC_le (hP_min.2 ⟨‹qC.IsPrime›, bot_le⟩ hqC_le)
    calc q = qC.map loc := (IsLocalization.map_comap P.primeCompl CP q).symm
      _ = P.map loc := congrArg _ hqC_eq
      _ = maximalIdeal CP := hmCP_eq.symm
  obtain ⟨q₀, hq₀_ass⟩ := associatedPrimes.nonempty CP CP
  have hmCP_ass : maximalIdeal CP ∈ associatedPrimes CP CP :=
    (hall_CP q₀ hq₀_ass.1) ▸ hq₀_ass
  obtain ⟨_, z₀, hz₀_ker⟩ := hmCP_ass
  have hz₀0 : z₀ ≠ 0 := by
    intro h0
    have htop : maximalIdeal CP = ⊤ := by
      rw [hz₀_ker, h0]; ext x; simp [LinearMap.toSpanSingleton_apply]
    exact (maximalIdeal.isMaximal CP).ne_top htop
  have hz₀_ann : ∀ w ∈ maximalIdeal CP, w * z₀ = 0 := by
    intro w hw
    rw [hz₀_ker, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hw
    exact hw
  obtain ⟨c₀, s₀, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z₀
  let z₁ : CP := loc c₀
  have hz₁_eq : z₁ = loc s₀.1 * IsLocalization.mk' CP c₀ s₀ :=
    (IsLocalization.mk'_spec' CP c₀ s₀).symm
  have hz₁0 : z₁ ≠ 0 := by
    intro h0
    apply hz₀0
    exact (IsLocalization.map_units CP s₀).mul_left_cancel (by rw [← hz₁_eq, h0, mul_zero])
  have hz₁_ann : ∀ w ∈ maximalIdeal CP, w * z₁ = 0 := by
    intro w hw
    rw [hz₁_eq, ← mul_assoc, mul_comm w (loc s₀.1), mul_assoc, hz₀_ann w hw, mul_zero]
  -- Clear denominators on a finite generating set tP of P so P annihilates c₁ in C
  obtain ⟨tP, htP⟩ := (IsNoetherian.noetherian P : P.FG)
  have hex_up : ∀ p : C, p ∈ tP → ∃ u : P.primeCompl, (u : C) * (p * c₀) = 0 := by
    intro p hp
    have hpP : p ∈ P := htP ▸ Ideal.subset_span (Finset.mem_coe.mpr hp)
    have hpm : loc p ∈ maximalIdeal CP := hmCP_eq ▸ Ideal.mem_map_of_mem loc hpP
    have h0 : loc (p * c₀) = loc 0 := by
      rw [map_mul, map_zero]
      exact hz₁_ann (loc p) hpm
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists P.primeCompl CP).mp h0
    exact ⟨u, by simpa using hu⟩
  let uP : C → P.primeCompl := fun p =>
    if hp : p ∈ tP then (hex_up p hp).choose else 1
  let uTot : P.primeCompl := ∏ p ∈ tP, uP p
  let c₁ : C := (uTot : C) * c₀
  let z₂ : CP := loc c₁
  have hz₂0 : z₂ ≠ 0 := by
    intro h0
    apply hz₁0
    have h1 : loc (uTot : C) * z₁ = 0 := by simpa [z₂, c₁, map_mul] using h0
    exact (IsLocalization.map_units CP uTot).mul_left_cancel (by rw [h1, mul_zero])
  have hz₂_ann : ∀ w ∈ maximalIdeal CP, w * z₂ = 0 := by
    intro w hw
    dsimp only [z₂, c₁]
    rw [map_mul, ← mul_assoc, mul_comm w, mul_assoc, hz₁_ann w hw, mul_zero]
  have hc₁_annP : ∀ w ∈ P, w * c₁ = 0 := by
    have hspan : P ≤ LinearMap.ker (LinearMap.toSpanSingleton C C c₁) := by
      rw [← htP, Submodule.span_le]
      intro p hp
      have hp' : p ∈ tP := Finset.mem_coe.mp hp
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      have hdvd : ((uP p : P.primeCompl) : C) ∣ (uTot : C) := by
        have hmem := Finset.dvd_prod_of_mem uP hp'
        obtain ⟨q, hq⟩ := hmem
        exact ⟨(q : C), congrArg Subtype.val hq⟩
      obtain ⟨q, hq⟩ := hdvd
      have hup_spec : ((uP p : P.primeCompl) : C) * (p * c₀) = 0 := by
        simp only [uP, dif_pos hp']
        exact (hex_up p hp').choose_spec
      calc p * c₁ = p * ((uTot : C) * c₀) := rfl
        _ = q * (((uP p : P.primeCompl) : C) * (p * c₀)) := by rw [hq]; ring
        _ = q * 0 := by rw [hup_spec]
        _ = 0 := mul_zero q
    intro w hw
    exact hspan hw
  -- Construct φ₀ : Omega C A via C ⧸ P ≃+* A
  let l₀_quot : (C ⧸ P) →ₗ[C] C :=
    Submodule.liftQ P (LinearMap.toSpanSingleton C C c₁) (fun w hw => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact hc₁_annP w hw)
  let eA_quotC : A →ₗ[C] (C ⧸ P) :=
    { toFun := eCA.symm
      map_add' := map_add eCA.symm
      map_smul' := fun c a => by
        obtain ⟨r, rfl⟩ := hπ a
        simp only [RingHom.id_apply]
        have hsm : c • π r = π (c * r) := by rw [Algebra.smul_def, map_mul]
        rw [hsm]
        have hsymm : ∀ x : C, eCA.symm (π x) = Ideal.Quotient.mk P x := fun x =>
          eCA.injective (by rw [RingEquiv.apply_symm_apply]; rfl)
        rw [hsymm (c * r), hsymm r]
        rfl }
  let φ₀ : Omega C A := ⟨l₀_quot.comp eA_quotC⟩
  have hφ₀_apply : ∀ r : C, φ₀.val (π r) = r * c₁ := fun r => by
    have hsymm : eCA.symm (π r) = Ideal.Quotient.mk P r :=
      eCA.injective (by rw [RingEquiv.apply_symm_apply]; rfl)
    change l₀_quot (eCA.symm (π r)) = r * c₁
    rw [hsymm]
    rfl
  have hφ₀_ne : φ₀ ≠ 0 := by
    intro h0
    have hc₁0 : c₁ = 0 := by
      have h1 := congrArg (fun φ : Omega C A => φ.val (π 1)) h0
      dsimp only at h1
      rw [hφ₀_apply 1, one_mul] at h1
      exact h1
    exact hz₂0 (by simp [z₂, hc₁0])
  -- Step 4: Every φ : Omega C A is A-rank-1 dependent on φ₀
  have hdep : ∀ φ : Omega C A, ∃ (b a : A), b ≠ 0 ∧ b • φ = a • φ₀ := by
    intro φ
    let c := φ.val 1
    have hc_annP : ∀ w ∈ P, w * c = 0 := by
      intro w hw
      calc w * c = φ.val (w • (1 : A)) := (map_smul φ.val w 1).symm
        _ = φ.val (π w * 1) := by rw [Algebra.smul_def]
        _ = φ.val 0 := by rw [RingHom.mem_ker.mp hw, zero_mul]
        _ = 0 := map_zero φ.val
    have hloc_c_ann : ∀ m ∈ maximalIdeal CP, m * loc c = 0 := by
      have hle : maximalIdeal CP ≤ LinearMap.ker (LinearMap.toSpanSingleton CP CP (loc c)) := by
        rw [hmCP_eq, Ideal.map, Ideal.span_le]
        rintro _ ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul,
          ← map_mul, hc_annP w hw, map_zero]
      intro m hm
      exact hle hm
    have hmem_soc : loc c ∈ Ideal.span {z₂} :=
      socle_eq_span_singleton_of_gorensteinLocal hz₂0 hz₂_ann hloc_c_ann
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem_soc
    obtain ⟨d₀, s, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl q
    have heq_loc : loc (s.1 * c) = loc (d₀ * c₁) := by
      rw [map_mul, map_mul, hq, mul_comm z₂, ← mul_assoc, IsLocalization.mk'_spec']
    obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists P.primeCompl CP).mp heq_loc
    let b : A := π (v.1 * s.1)
    let a : A := π (v.1 * d₀)
    have hb0 : b ≠ 0 := by
      intro hb
      have hmemP : (v * s : P.primeCompl).1 ∈ P := hb
      exact (v * s).2 hmemP
    refine ⟨b, a, hb0, ?_⟩
    apply Omega.ext; apply LinearMap.ext; intro x
    obtain ⟨r, rfl⟩ := hπ x
    have hL : (b • φ).val (π r) = r * (v.1 * (s.1 * c)) := by
      change φ.val (π (v.1 * s.1) * π r) = r * (v.1 * (s.1 * c))
      have h1 : π (v.1 * s.1) * π r = (r * (v.1 * s.1)) • (1 : A) := by
        rw [Algebra.smul_def, mul_one]
        change π (v.1 * s.1) * π r = π (r * (v.1 * s.1))
        simp only [map_mul]
        ring
      rw [h1, map_smul, smul_eq_mul]
      change (r * (v.1 * s.1)) * c = r * (v.1 * (s.1 * c))
      ring
    have hR : (a • φ₀).val (π r) = r * (v.1 * (d₀ * c₁)) := by
      change φ₀.val (π (v.1 * d₀) * π r) = r * (v.1 * (d₀ * c₁))
      rw [← map_mul, hφ₀_apply]
      ring
    rw [hL, hR, hv]
  -- Step 5: Embed the finitely generated A-module Omega C A into A via product of denominators
  obtain ⟨m, gΩ, hgΩ_surj⟩ := Module.Finite.exists_fin' A (Omega C A)
  let e_i : Fin m → (Fin m → A) := fun i => Pi.single i (1 : A)
  let b_i : Fin m → A := fun i => (hdep (gΩ (e_i i))).choose
  let a_i : Fin m → A := fun i => (hdep (gΩ (e_i i))).choose_spec.choose
  have hb_i0 : ∀ i : Fin m, b_i i ≠ 0 := fun i => (hdep (gΩ (e_i i))).choose_spec.choose_spec.1
  have hba_i : ∀ i : Fin m, b_i i • gΩ (e_i i) = a_i i • φ₀ :=
    fun i => (hdep (gΩ (e_i i))).choose_spec.choose_spec.2
  let B_prod : A := ∏ i : Fin m, b_i i
  have hB_prod0 : B_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb_i0 i
  have hex_q : ∀ φ : Omega C A, ∃ q : A, B_prod • φ = q • φ₀ := by
    intro φ
    obtain ⟨v, rfl⟩ := hgΩ_surj φ
    have hv_sum : v = ∑ i : Fin m, v i • e_i i := by
      ext j; simp [e_i, Finset.sum_apply, Pi.single_apply]
    rw [hv_sum, map_sum, Finset.smul_sum]
    have hterm : ∀ i : Fin m, ∃ qi : A, B_prod • gΩ (v i • e_i i) = qi • φ₀ := by
      intro i
      have hdvd : b_i i ∣ B_prod := Finset.dvd_prod_of_mem b_i (Finset.mem_univ i)
      obtain ⟨rest, hrest⟩ := hdvd
      refine ⟨v i * rest * a_i i, ?_⟩
      rw [map_smul, smul_comm B_prod (v i), hrest, mul_comm (b_i i) rest, mul_smul,
        hba_i i, ← mul_smul, ← mul_smul]
    choose qi hqi using hterm
    refine ⟨∑ i : Fin m, qi i, ?_⟩
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hqi i
  have hq_uniq : ∀ {q₁ q₂ : A}, q₁ • φ₀ = q₂ • φ₀ → q₁ = q₂ := by
    intro q₁ q₂ h12
    refine Classical.byContradiction fun hne => ?_
    have hsub : (q₁ - q₂) • φ₀ = 0 := by rw [sub_smul, h12, sub_self]
    exact hφ₀_ne (hΩ_tf (sub_ne_zero.mpr hne) hsub)
  let θ : Omega C A →ₗ[A] A :=
    { toFun := fun φ => (hex_q φ).choose
      map_add' := fun φ₁ φ₂ => hq_uniq (calc
        (hex_q (φ₁ + φ₂)).choose • φ₀ = B_prod • (φ₁ + φ₂) := (hex_q (φ₁ + φ₂)).choose_spec.symm
        _ = B_prod • φ₁ + B_prod • φ₂ := smul_add B_prod φ₁ φ₂
        _ = (hex_q φ₁).choose • φ₀ + (hex_q φ₂).choose • φ₀ :=
            congrArg₂ (· + ·) (hex_q φ₁).choose_spec (hex_q φ₂).choose_spec
        _ = ((hex_q φ₁).choose + (hex_q φ₂).choose) • φ₀ := (add_smul _ _ φ₀).symm)
      map_smul' := fun r φ => hq_uniq (calc
        (hex_q (r • φ)).choose • φ₀ = B_prod • (r • φ) := (hex_q (r • φ)).choose_spec.symm
        _ = r • (B_prod • φ) := smul_comm B_prod r φ
        _ = r • ((hex_q φ).choose • φ₀) := congrArg (r • ·) (hex_q φ).choose_spec
        _ = (r • (hex_q φ).choose) • φ₀ := (mul_smul r _ φ₀).symm) }
  have hθ_inj : Function.Injective θ := by
    intro φ₁ φ₂ h12
    have hB : B_prod • (φ₁ - φ₂) = 0 := by
      rw [smul_sub, (hex_q φ₁).choose_spec, (hex_q φ₂).choose_spec,
        show (hex_q φ₁).choose = (hex_q φ₂).choose from h12, sub_self]
    exact sub_eq_zero.mp (hΩ_tf hB_prod0 hB)
  have hθ_φ₀ : θ φ₀ = B_prod := hq_uniq (hex_q φ₀).choose_spec.symm
  let J : Ideal A := LinearMap.range θ
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    have hmem : B_prod ∈ J := ⟨φ₀, hθ_φ₀⟩
    exact hB_prod0 (Ideal.mem_bot.mp (hbot ▸ hmem))
  exact ⟨J, hJ_ne_bot, ⟨LinearEquiv.ofInjective θ hθ_inj⟩⟩
/-- Reflexivization in a CM local UFD `A` of dimension `d`: if a nonzero ideal `J ≤ A` has
    `Ext^i_A(ResidueField A, J) = 0` for all `i < d`, then `J` is principal (hence `J ≃ₗ[A] A`). -/
lemma ideal_iso_self_of_ext_vanish_lt_dim_ufd {A : Type} [CommRing A]
    [IsCohenMacaulayLocalRing A] [IsNoetherianRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {d : ℕ} (hdimA : ringKrullDim A = ((d : ℕ) : WithBot ℕ∞))
    (J : Ideal A) (hJ0 : J ≠ ⊥)
    (hExtJ : ∀ i : ℕ, i < d → Subsingleton (Abelian.Ext.{0} (of.{0} A (ResidueField A)) (of.{0} A J) i)) :
    Nonempty (J ≃ₗ[A] A) := by
  letI := UniqueFactorizationMonoid.normalizationMonoid (α := A)
  letI : NormalizedGCDMonoid A := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  have hdepthA : ((d : ℕ) : ℕ∞) ≤ IsLocalRing.depth (of.{0} A A) := by
    have h1 := IsCohenMacaulayLocalRing.depth_eq_dim (R := A)
    rw [hdimA] at h1
    exact (WithBot.coe_inj.mp h1).le
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  let g : A := s.gcd id
  have hg0 : g ≠ 0 := by
    intro h0
    apply hJ0
    rw [← hs, Submodule.span_eq_bot]
    intro x hx
    have hdvd : g ∣ (id : A → A) x := Finset.gcd_dvd (f := (id : A → A)) (Finset.mem_coe.mp hx)
    rw [h0, zero_dvd_iff] at hdvd
    exact hdvd
  have hJ_le_g : J ≤ Ideal.span {g} := by
    rw [← hs, Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact Finset.gcd_dvd (f := (id : A → A)) (Finset.mem_coe.mp hx)
  let J' : Ideal A :=
    { carrier := { r : A | r * g ∈ J }
      add_mem' := fun {a b} ha hb => by show (a + b) * g ∈ J; rw [add_mul]; exact J.add_mem ha hb
      zero_mem' := by show 0 * g ∈ J; rw [zero_mul]; exact J.zero_mem
      smul_mem' := fun c {x} hx => by
        show (c • x) * g ∈ J; rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left c hx }
  let mulG : J' →ₗ[A] J :=
    { toFun := fun r => ⟨r.1 * g, r.2⟩
      map_add' := fun r₁ r₂ => Subtype.ext (add_mul r₁.1 r₂.1 g)
      map_smul' := fun c r => Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_mul, mul_assoc]) }
  have hmulG_bij : Function.Bijective mulG := by
    constructor
    · intro r₁ r₂ h12
      exact Subtype.ext (mul_right_cancel₀ hg0 (congrArg Subtype.val h12))
    · rintro ⟨y, hy⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hJ_le_g hy)
      have hrJ' : r ∈ J' := by show r * g ∈ J; rwa [mul_comm, ← hr]
      exact ⟨⟨r, hrJ'⟩, Subtype.ext (by change r * g = y; rw [hr, mul_comm])⟩
  let eJ'J : J' ≃ₗ[A] J := LinearEquiv.ofBijective mulG hmulG_bij
  have hJ'0 : J' ≠ ⊥ := by
    obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    intro hbot
    have hmem : (eJ'J.symm ⟨y, hyJ⟩).1 ∈ J' := (eJ'J.symm ⟨y, hyJ⟩).2
    have h0 : eJ'J.symm ⟨y, hyJ⟩ = 0 := Subtype.ext (Ideal.mem_bot.mp (hbot ▸ hmem))
    have hy_eq : (⟨y, hyJ⟩ : J) = 0 := by rw [← eJ'J.apply_symm_apply ⟨y, hyJ⟩, h0, map_zero]
    exact hy0 (congrArg Subtype.val hy_eq)
  -- No height-1 prime Q of A contains J'
  have hnot_ht1 : ∀ (Q : Ideal A) [Q.IsPrime], Q.primeHeight = 1 → ¬ (J' ≤ Q) := by
    intro Q hQp hQ1 hJ'Q
    have hQ_pos : (⊥ : Ideal A) < Q := by
      refine lt_of_le_of_ne bot_le ?_
      rintro ⟨⟩
      have hb0 : (⊥ : Ideal A).primeHeight = 0 := by
        rw [Ideal.primeHeight, Order.height_eq_zero]
        exact fun _ _ => bot_le
      rw [hb0] at hQ1
      norm_num at hQ1
    have hQ_min : ∀ P : Ideal A, P.IsPrime → ⊥ < P → P ≤ Q → P = Q := by
      intro P hP hP_pos hPQ
      haveI : P.IsPrime := hP
      haveI : (⊥ : Ideal A).IsPrime := Ideal.bot_prime
      refine Classical.byContradiction fun hne => ?_
      have h1 : (1 : ℕ∞) ≤ P.primeHeight :=
        le_add_self.trans (Ideal.primeHeight_add_one_le_of_lt hP_pos)
      have h2 : P.primeHeight + 1 ≤ Q.primeHeight :=
        Ideal.primeHeight_add_one_le_of_lt (lt_of_le_of_ne hPQ hne)
      have h3 : (2 : ℕ∞) ≤ Q.primeHeight := (add_le_add_right h1 1).trans h2
      rw [hQ1] at h3
      norm_num at h3
    obtain ⟨π, hQπ⟩ := B71.height_one_prime_isPrincipal_of_ufd hQ_pos hQ_min
    have hπ0 : π ≠ 0 := by
      intro h0
      rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hQπ
      exact hQ_pos.ne hQπ.symm
    have hπ_prime : Prime π := (Ideal.span_singleton_prime hπ0).mp (hQπ ▸ hQp)
    have hdvd_all : ∀ b ∈ s, π * g ∣ (id : A → A) b := by
      intro b hb
      obtain ⟨c, hbc⟩ := Finset.gcd_dvd (f := (id : A → A)) hb
      have hcJ' : c ∈ J' := by
        show c * g ∈ J
        rw [mul_comm, ← hbc]
        exact hs ▸ Ideal.subset_span (Finset.mem_coe.mpr hb)
      obtain ⟨w, hcw⟩ := Ideal.mem_span_singleton.mp (hQπ ▸ hJ'Q hcJ')
      refine ⟨w, ?_⟩
      dsimp only [id] at hbc ⊢
      rw [hbc, hcw]
      ring
    obtain ⟨u, hu⟩ := Finset.dvd_gcd hdvd_all
    have hunit_π : IsUnit π := by
      refine isUnit_iff_exists_inv.mpr ⟨u, ?_⟩
      apply mul_left_cancel₀ hg0
      calc g * (π * u) = (π * g) * u := by ring
        _ = g := hu.symm
        _ = g * 1 := (mul_one g).symm
    exact hπ_prime.not_unit hunit_π
  -- Now prove J' = ⊤!
  have hJ'_top : J' = ⊤ := by
    refine Classical.byContradiction fun hJ'_ne => ?_
    have hJ'_le_m : J' ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hJ'_ne
    have hm_ht : (maximalIdeal A).primeHeight = ((d : ℕ) : ℕ∞) := by
      have h1 := IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim (R := A)
      rw [hdimA] at h1
      exact WithBot.coe_inj.mp h1
    rcases d with _ | _ | d'
    · -- d = 0
      obtain ⟨u, huJ', hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ'0
      haveI : (⊥ : Ideal A).IsPrime := Ideal.bot_prime
      have hbot_lt : (⊥ : Ideal A) < maximalIdeal A :=
        lt_of_le_of_ne bot_le fun hb => hu0 (Ideal.mem_bot.mp (hb ▸ hJ'_le_m huJ'))
      have hge1 : (1 : ℕ∞) ≤ (maximalIdeal A).primeHeight :=
        le_add_self.trans (Ideal.primeHeight_add_one_le_of_lt hbot_lt)
      rw [hm_ht] at hge1
      norm_num at hge1
    · -- d = 1
      haveI : (maximalIdeal A).IsPrime := (maximalIdeal.isMaximal A).isPrime
      exact hnot_ht1 (maximalIdeal A) hm_ht hJ'_le_m
    · -- d = d' + 2
      obtain ⟨u, huJ', hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ'0
      have hu_reg : IsSMulRegular A u := fun _ _ h => mul_left_cancel₀ hu0 h
      have hu_min : ∀ P ∈ minimalPrimes A, u ∉ P :=
        not_mem_minimalPrimes_of_isSMulRegular hu_reg
      let Iu : Ideal A := Ideal.span {u}
      have hIu_le_J' : Iu ≤ J' := Ideal.span_singleton_le_iff_mem J' |>.mpr huJ'
      have hIu_le_m : Iu ≤ maximalIdeal A := hIu_le_J'.trans hJ'_le_m
      let Abar := A ⧸ Iu
      haveI : Module.Finite A Abar :=
        Module.Finite.of_surjective (Submodule.mkQ Iu) (Submodule.mkQ_surjective Iu)
      have hdimAbar_le : ringKrullDim Abar ≤ ((d' + 1 : ℕ) : WithBot ℕ∞) :=
        B43.ringKrullDim_quotient_span_singleton_le u hu_min hdimA.le
      have hdepth_Abar : ((d' + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (of.{0} A Abar) := by
        have h1 := B71.depth_quotient_ge_of_isSMulRegular hu_reg hdepthA
        have heq_sub : (Ideal.span {u} • (⊤ : Submodule A A)) = Iu := by
          rw [Ideal.smul_eq_mul, Ideal.mul_top]
        let eSub : (A ⧸ (Ideal.span {u} • (⊤ : Submodule A A))) ≃ₗ[A] Abar :=
          Submodule.quotEquivOfEq _ _ heq_sub
        rw [IsLocalRing.depth, Ideal.depth, B71.le_moduleDepth_iff] at h1 ⊢
        intro i hi
        exact B65.ext_subsingleton_of_iso_right _ eSub i (h1 i hi)
      -- Every associated prime Q of Abar has height 1, hence does not contain J'
      let S : Finset (Ideal A) := (B81.associatedPrimes_finite A Abar).toFinset
      have hS_prime : ∀ Q ∈ S, Q.IsPrime := fun Q hQ => ((Set.Finite.mem_toFinset _).mp hQ).1
      have hS_notle : ∀ Q ∈ S, ¬ (J' ≤ Q) := by
        intro Q hQS
        have hQ : Q ∈ associatedPrimes A Abar := (Set.Finite.mem_toFinset _).mp hQS
        haveI : Q.IsPrime := hQ.1
        have hIu_Q : Iu ≤ Q := by
          obtain ⟨_, y, hQy⟩ := hQ
          rw [Ideal.span_singleton_le_iff_mem, hQy, LinearMap.mem_ker,
            LinearMap.toSpanSingleton_apply]
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk Iu (u * r) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Iu.mul_mem_right r (Ideal.subset_span rfl))
        have hge : ((d' + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ Q) :=
          (WithBot.coe_le_coe.mpr hdepth_Abar).trans (B71.depth_le_ringKrullDim_quotient Q hQ)
        have hle : ringKrullDim (A ⧸ Q) ≤ ((d' + 1 : ℕ) : WithBot ℕ∞) :=
          (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIu_Q)).trans hdimAbar_le
        have hdimAQ : ringKrullDim (A ⧸ Q) = ((d' + 1 : ℕ) : WithBot ℕ∞) := le_antisymm hle hge
        haveI : (⊥ : Ideal A).IsPrime := Ideal.bot_prime
        have hbot_lt : (⊥ : Ideal A) < Q :=
          lt_of_le_of_ne bot_le fun hb => hu0 (Ideal.mem_bot.mp (hb ▸ hIu_Q (Ideal.subset_span rfl)))
        have hQ_ge1 : (1 : ℕ∞) ≤ Q.primeHeight :=
          le_add_self.trans (Ideal.primeHeight_add_one_le_of_lt hbot_lt)
        have hQ_le1 : Q.primeHeight ≤ 1 := by
          refine Classical.byContradiction fun hgt1 => ?_
          have hge2 : (2 : ℕ∞) ≤ Q.primeHeight := Order.add_one_le_of_lt (lt_of_not_ge hgt1)
          obtain ⟨s1, hs1_last, hs1_len⟩ :=
            Order.exists_series_of_le_height (⟨Q, hQ.1⟩ : PrimeSpectrum A) hge2
          obtain ⟨s2, hs2_len, hs2_head⟩ := S4.exists_ltSeries_from_prime Q hdimAQ
          let sTot : LTSeries (PrimeSpectrum A) := s1.smash s2 (hs1_last.trans hs2_head.symm)
          have hlen_tot : sTot.length = d' + 3 := by
            simp [sTot, RelSeries.smash_length, hs1_len, hs2_len]; omega
          have hdim_ge : ((d' + 3 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
            rw [← hlen_tot, ringKrullDim, Order.krullDim]
            exact le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) sTot
          rw [hdimA] at hdim_ge
          have : d' + 3 ≤ d' + 2 := by exact_mod_cast hdim_ge
          omega
        exact hnot_ht1 Q (le_antisymm hQ_le1 hQ_ge1)
      obtain ⟨v, hvJ', hvS⟩ := exists_mem_ideal_not_mem_primes J' S hS_prime hS_notle
      have hv_reg_A : IsSMulRegular Abar v := by
        have hnotmem : v ∉ ⋃ Q ∈ associatedPrimes A Abar, (Q : Set A) := by
          intro hmem
          rw [Set.mem_iUnion₂] at hmem
          obtain ⟨Q, hQ, hvQ⟩ := hmem
          exact hvS Q ((Set.Finite.mem_toFinset _).mpr hQ) hvQ
        rw [biUnion_associatedPrimes_eq_compl_regular A Abar] at hnotmem
        exact Set.not_mem_compl_iff.mp hnotmem
      letI : IsLocalRing Abar := B43.quotient_isLocalRing_of_le_maximalIdeal Iu hIu_le_m
      haveI : IsNoetherianRing Abar :=
        isNoetherianRing_of_surjective A Abar (Ideal.Quotient.mk Iu) Ideal.Quotient.mk_surjective
      let vbar : Abar := Ideal.Quotient.mk Iu v
      have hvbar_reg : IsSMulRegular Abar vbar := fun y₁ y₂ h12 => hv_reg_A h12
      have hvbar_min : ∀ Q ∈ minimalPrimes Abar, vbar ∉ Q :=
        not_mem_minimalPrimes_of_isSMulRegular hvbar_reg
      have hdim_uv : ringKrullDim (Abar ⧸ Ideal.span {vbar}) ≤ ((d' : ℕ) : WithBot ℕ∞) :=
        B43.ringKrullDim_quotient_span_singleton_le vbar hvbar_min hdimAbar_le
      let φ1 : Abar →+* (A ⧸ J') := Ideal.Quotient.factor hIu_le_J'
      let φ2 : (Abar ⧸ Ideal.span {vbar}) →+* (A ⧸ J') :=
        Ideal.Quotient.lift (Ideal.span {vbar}) φ1 (fun a ha => by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
          have hv0 : φ1 vbar = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hvJ'
          rw [map_mul, hv0, zero_mul])
      have hφ2_surj : Function.Surjective φ2 := by
        intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk Iu a), rfl⟩
      have hdim_quotJ' : ringKrullDim (A ⧸ J') ≤ ((d' : ℕ) : WithBot ℕ∞) :=
        (ringKrullDim_le_of_surjective φ2 hφ2_surj).trans hdim_uv
      -- On the other hand, 0 -> J' -> A -> A ⧸ J' -> 0 forces depth_A(A ⧸ J') ≥ d' + 1!
      have hExtJ' : ∀ i : ℕ, i < d' + 2 →
          Subsingleton (Abelian.Ext.{0} (of.{0} A (ResidueField A)) (of.{0} A J') i) :=
        fun i hi => B65.ext_subsingleton_of_iso_right _ eJ'J.symm i (hExtJ i hi)
      let SJ' := B65.mkSES J'.subtype J'.mkQ
        (by ext x; exact (Submodule.Quotient.mk_eq_zero J').mpr x.2)
      have hSJ' : SJ'.ShortExact :=
        B65.mkSES_shortExact J'.subtype J'.mkQ Subtype.val_injective
          (Submodule.mkQ_surjective J') ((Submodule.range_subtype J').trans (Submodule.ker_mkQ J').symm)
      have hdepth_quotJ' : ((d' + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (of.{0} A (A ⧸ J')) := by
        rw [IsLocalRing.depth, Ideal.depth, B71.le_moduleDepth_iff]
        intro t ht
        have htA : Subsingleton (Abelian.Ext.{0} (of.{0} A (ResidueField A)) (of.{0} A A) t) := by
          rw [IsLocalRing.depth, Ideal.depth, B71.le_moduleDepth_iff] at hdepthA
          exact hdepthA t (by exact_mod_cast (show t < d' + 2 by omega))
        have ht1J' : Subsingleton (Abelian.Ext.{0} (of.{0} A (ResidueField A)) (of.{0} A J') (t + 1)) :=
          hExtJ' (t + 1) (by omega)
        refine ⟨fun e₁ e₂ => ?_⟩
        have h0 : ∀ e : Abelian.Ext.{0} (of.{0} A (ResidueField A)) (of.{0} A (A ⧸ J')) t, e = 0 := by
          intro e
          have hδ : e.comp hSJ'.extClass rfl = 0 := ht1J'.elim _ _
          obtain ⟨e₂', he₂'⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSJ' e rfl hδ
          have he₂'0 : e₂' = 0 := htA.elim _ _
          rw [← he₂', he₂'0, Abelian.Ext.zero_comp]
        rw [h0 e₁, h0 e₂]
      haveI : Nontrivial (A ⧸ J') := Ideal.Quotient.nontrivial hJ'_ne
      haveI : Module.Finite A (A ⧸ J') :=
        Module.Finite.of_surjective (Submodule.mkQ J') (Submodule.mkQ_surjective J')
      obtain ⟨p, hp⟩ := associatedPrimes.nonempty A (A ⧸ J')
      have hJ'_le_p : J' ≤ p := by
        obtain ⟨_, y, hpy⟩ := hp
        intro a ha
        rw [hpy, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk J' (a * r) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (J'.mul_mem_right r ha)
      have hdim_p : ringKrullDim (A ⧸ p) ≤ ((d' : ℕ) : WithBot ℕ∞) :=
        (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJ'_le_p)).trans hdim_quotJ'
      have hcontra : ((d' + 1 : ℕ) : WithBot ℕ∞) ≤ ((d' : ℕ) : WithBot ℕ∞) :=
        (WithBot.coe_le_coe.mpr hdepth_quotJ').trans
          ((B71.depth_le_ringKrullDim_quotient p hp).trans hdim_p)
      have : d' + 1 ≤ d' := by exact_mod_cast hcontra
      omega
  let eAJ' : A ≃ₗ[A] J' :=
    { toFun := fun a => ⟨a, hJ'_top ▸ Submodule.mem_top⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨(eAJ'.trans eJ'J).symm⟩

/-- Murthy's Theorem (1964): Every local Cohen-Macaulay UFD that is a quotient of a regular local
    ring is Gorenstein! -/
theorem isGorensteinRing_of_ufd_main {A B : Type} [CommRing A]
    [IsCohenMacaulayLocalRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B]
    [IsRegularLocalRing B] {f : B →+* A} (hf : Function.Surjective f) :
    IsGorensteinRing A := by
  haveI : IsNoetherianRing A := isNoetherianRing_of_surjective B A f hf
  haveI : IsGorensteinLocalRing B := regularLocal_isGorensteinLocalRing B
  obtain ⟨d, hdimA, _⟩ := B43.exists_nat_ringKrullDim (R := A)
  obtain ⟨n, hdimB, _⟩ := B43.exists_nat_ringKrullDim (R := B)
  have hd_le_n : d ≤ n := by
    have hle : ((d : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) :=
      hdimA ▸ hdimB ▸ ringKrullDim_le_of_surjective f hf
    exact_mod_cast hle
  have hdimB_le : ringKrullDim B ≤ ((d + (n - d) : ℕ) : WithBot ℕ∞) := by
    rw [hdimB]
    exact_mod_cast (show n ≤ d + (n - d) by omega)
  obtain ⟨C, hCommC, hGorC, π, hdimC, hπ⟩ :=
    exists_gorenstein_quotient_same_dim d hdimA (n - d) B hdimB_le f hf
  letI : CommRing C := hCommC
  letI : IsGorensteinLocalRing C := hGorC
  letI : Algebra C A := π.toAlgebra
  have hπ_alg : Function.Surjective (algebraMap C A) := hπ
  haveI : IsLocalHom π := IsLocalHom.of_surjective π hπ
  have hdepthA : ((d : ℕ) : ℕ∞) ≤ IsLocalRing.depth (of.{0} A A) := by
    have h1 := IsCohenMacaulayLocalRing.depth_eq_dim (R := A)
    rw [hdimA] at h1
    exact (WithBot.coe_inj.mp h1).le
  have hvanCA : ∀ j : ℕ, 1 ≤ j → Subsingleton (Abelian.Ext.{0} (of.{0} C A) (of.{0} C C) j) :=
    ext_C_A_vanish d hπ_alg hdimC hdimA hdepthA
  haveI : Module.Finite A (ResidueField A) :=
    Module.Finite.of_surjective (Submodule.mkQ (maximalIdeal A)) (Submodule.mkQ_surjective _)
  letI : Module C (ResidueField A) := Module.compHom (ResidueField A) π
  haveI : IsScalarTower C A (ResidueField A) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hsurj_Ck : Function.Surjective (Algebra.linearMap C (ResidueField A)) :=
    (Ideal.Quotient.mk_surjective).comp hπ
  haveI : Module.Finite C (ResidueField A) :=
    Module.Finite.of_surjective (Algebra.linearMap C (ResidueField A)) hsurj_Ck
  -- C-linear equivalence ResidueField C ≃ₗ[C] ResidueField A
  have hm_comap : (maximalIdeal A).comap π = maximalIdeal C := by
    apply le_antisymm
    · intro r hr
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu => hr (hu.map π)
    · intro r hr
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
      exact fun hu => hr (IsLocalHom.map_nonunit r hu)
  let resMap : ResidueField C →+* ResidueField A :=
    Ideal.Quotient.lift (maximalIdeal C) ((Ideal.Quotient.mk (maximalIdeal A)).comp π) (fun r hr => by
      change Ideal.Quotient.mk (maximalIdeal A) (π r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change r ∈ (maximalIdeal A).comap π
      rwa [hm_comap])
  have hresMap_bij : Function.Bijective resMap := by
    refine ⟨fun z₁ z₂ h12 => ?_, fun w => ?_⟩
    · obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
      change Ideal.Quotient.mk (maximalIdeal A) (π r₁) =
        Ideal.Quotient.mk (maximalIdeal A) (π r₂) at h12
      rw [Ideal.Quotient.eq, ← map_sub] at h12
      have hmem : r₁ - r₂ ∈ (maximalIdeal A).comap π := h12
      rw [hm_comap] at hmem
      exact Ideal.Quotient.eq.mpr hmem
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨c, rfl⟩ := hπ a
      exact ⟨Ideal.Quotient.mk (maximalIdeal C) c, rfl⟩
  let eResRing : ResidueField C ≃+* ResidueField A := RingEquiv.ofBijective resMap hresMap_bij
  let eResC : ResidueField C ≃ₗ[C] ResidueField A :=
    LinearEquiv.ofBijective
      { toFun := eResRing
        map_add' := map_add eResRing
        map_smul' := fun c q => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk (maximalIdeal A) (π (c * r)) =
            π c • Ideal.Quotient.mk (maximalIdeal A) (π r)
          rw [map_mul]
          rfl }
      eResRing.bijective
  -- High Ext vanishing and low Ext vanishing of Omega C A
  obtain ⟨n₀, _, hvanC⟩ := B65.gorensteinLocal_ext_fg_vanish (A := C)
  have hExtΩ_high : ∀ i : ℕ, n₀ ≤ i →
      Subsingleton (Abelian.Ext.{0} (of.{0} A (ResidueField A)) (of.{0} A (Omega C A)) i) :=
    fun i hi => ext_omega_vanish_of_ext_C_vanish hvanCA i (ResidueField A) (hvanC (ResidueField A) i hi)
  have hdepthC : ((d : ℕ) : ℕ∞) ≤ IsLocalRing.depth (of.{0} C C) :=
    S3.gorensteinLocal_depth_ge_dim_aux d hdimC
  have hExtΩ_low : ∀ i : ℕ, i < d →
      Subsingleton (Abelian.Ext.{0} (of.{0} A (ResidueField A)) (of.{0} A (Omega C A)) i) := by
    intro i hi
    have hCkC : Subsingleton (Abelian.Ext.{0} (of.{0} C (ResidueField C)) (of.{0} C C) i) := by
      rw [IsLocalRing.depth, Ideal.depth, B71.le_moduleDepth_iff] at hdepthC
      exact hdepthC i (by exact_mod_cast hi)
    have hCkA : Subsingleton (Abelian.Ext.{0} (of.{0} C (ResidueField A)) (of.{0} C C) i) :=
      B65.ext_subsingleton_of_iso_left eResC (of.{0} C C) i hCkC
    exact ext_omega_vanish_of_ext_C_vanish hvanCA i (ResidueField A) hCkA
  -- Omega C A ≃ₗ[A] J ≃ₗ[A] A
  obtain ⟨J, hJ0, ⟨eΩJ⟩⟩ := omega_iso_nonzero_ideal hπ_alg hdimC hdimA
  have hExtJ_low : ∀ i : ℕ, i < d →
      Subsingleton (Abelian.Ext.{0} (of.{0} A (ResidueField A)) (of.{0} A J) i) :=
    fun i hi => B65.ext_subsingleton_of_iso_right _ eΩJ i (hExtΩ_low i hi)
  obtain ⟨eJA⟩ := ideal_iso_self_of_ext_vanish_lt_dim_ufd hdimA J hJ0 hExtJ_low
  let eΩA : Omega C A ≃ₗ[A] A := eΩJ.trans eJA
  haveI : IsGorensteinLocalRing A :=
    ⟨n₀, fun i hi => B65.ext_subsingleton_of_iso_right _ eΩA i (hExtΩ_high i hi)⟩
  exact isGorensteinRing_of_isGorensteinLocalRing A

end S5
end


/--
Let $A$ be a local Cohen–Macaulay (CM) ring that is a quotient of a regular local ring.
If $A$ is a UFD, then $A$ is Gorenstein.
-/
theorem IsCohenMacaulayLocalRing.isGorensteinRing_of_ufd {A B : Type} [CommRing A]
    [IsCohenMacaulayLocalRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B]
    [IsRegularLocalRing B] {f : B →+* A} (hf : Function.Surjective f) :
    IsGorensteinRing A :=
  S5.isGorensteinRing_of_ufd_main hf
