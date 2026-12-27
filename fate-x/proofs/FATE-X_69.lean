import Mathlib

open IsLocalRing Polynomial

/-- A commutative local noetherian ring $R$ is regular if $\dim m/m^2 = \dim R$. -/
class IsRegularLocalRing (R : Type) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R where
  reg : Module.finrank (ResidueField R) (CotangentSpace R) = ringKrullDim R

namespace FateX69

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

private lemma isArtinianRing_of_isLocalRing_of_forall_isPrime_eq
    (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (huniq : ∀ p : Ideal B, p.IsPrime → p = maximalIdeal B) : IsArtinianRing B := by
  have hrad : maximalIdeal B ≤ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro p ⟨-, hp⟩
    rw [huniq p hp]
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  haveI : IsArtinian B (B ⧸ (⊥ : Ideal B)) := isArtinian_of_pow_le k ⊥ hk
  let e : B ≃ₗ[B] B ⧸ (⊥ : Ideal B) := (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  exact isArtinian_of_linearEquiv e.symm

private lemma map_prime_eq_maximalIdeal {A : Type} [CommRing A] (q : Ideal A) [q.IsPrime] :
    Ideal.map (algebraMap A (Localization.AtPrime q)) q = maximalIdeal (Localization.AtPrime q) := by
  have hcomap : (maximalIdeal (Localization.AtPrime q)).comap (algebraMap A (Localization.AtPrime q)) = q :=
    IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime q) q
  rw [← IsLocalization.map_comap q.primeCompl (Localization.AtPrime q) (maximalIdeal _)]
  exact congrArg (Ideal.map _) hcomap.symm

private lemma map_quot_isPrime {A : Type} [CommRing A] {I P : Ideal A} [hP : P.IsPrime]
    (hIP : I ≤ P) : (P.map (Ideal.Quotient.mk I)).IsPrime := by
  let mk : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hcomap : (P.map mk).comap mk = P := by
    rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
    change P ⊔ RingHom.ker mk = P
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr hIP
  constructor
  · intro htop
    have := congrArg (Ideal.comap mk) htop
    rw [hcomap, Ideal.comap_top] at this
    exact hP.ne_top this
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hab : a * b ∈ P := by
      rw [← hcomap]
      show mk (a * b) ∈ P.map mk
      rwa [map_mul]
    rcases hP.mem_or_mem hab with ha | hb
    · exact Or.inl (Ideal.mem_map_of_mem mk ha)
    · exact Or.inr (Ideal.mem_map_of_mem mk hb)

private lemma krull_pit_local_domain
    (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (x : A) (hx : x ∈ maximalIdeal A)
    (huniq : ∀ p : Ideal A, p.IsPrime → x ∈ p → p = maximalIdeal A)
    (q : Ideal A) [hqP : q.IsPrime] (hq : q < maximalIdeal A) : q = ⊥ := by
  let I : Ideal A := Ideal.span {x}
  let B := A ⧸ I
  let mk : A →+* B := Ideal.Quotient.mk I
  have hI_le : I ≤ maximalIdeal A := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hI_ne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI_le
  haveI : Nontrivial B := Ideal.Quotient.nontrivial hI_ne
  haveI : IsLocalRing B := IsLocalRing.of_surjective' mk Ideal.Quotient.mk_surjective
  haveI : IsNoetherianRing B := isNoetherianRing_of_surjective A B mk Ideal.Quotient.mk_surjective
  have huniqB : ∀ p : Ideal B, p.IsPrime → p = maximalIdeal B := by
    intro p hp
    have hcp : (p.comap mk).IsPrime := hp.comap mk
    have hx_mem : x ∈ p.comap mk := by
      show mk x ∈ p
      have : mk x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [this]; exact p.zero_mem
    have hcm : p.comap mk = maximalIdeal A := huniq (p.comap mk) hcp hx_mem
    have hpm : p = (maximalIdeal A).map mk := by
      rw [← hcm, Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective]
    have hmax_eq : (maximalIdeal A).map mk = maximalIdeal B := by
      apply IsLocalRing.eq_maximalIdeal
      have hm_comap : ((maximalIdeal A).map mk).comap mk = maximalIdeal A := by
        rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
        change maximalIdeal A ⊔ RingHom.ker mk = maximalIdeal A
        rw [Ideal.mk_ker]
        exact sup_eq_left.mpr hI_le
      refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
      · intro h1
        have h1' : (1 : A) ∈ maximalIdeal A := by
          rw [← hm_comap]
          show mk 1 ∈ (maximalIdeal A).map mk
          simpa using h1
        exact (maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h1' isUnit_one)
      · intro J b hle hbnot hbJ
        have hlt : maximalIdeal A < J.comap mk := by
          refine lt_of_le_of_ne (hm_comap ▸ Ideal.comap_mono hle) ?_
          intro heq
          have := congrArg (Ideal.map mk) heq
          rw [Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective] at this
          exact hbnot (this ▸ hbJ)
        have hJtop : J.comap mk = ⊤ := by
          by_contra hne
          exact hlt.not_le (IsLocalRing.le_maximalIdeal hne)
        have h1J : (1 : A) ∈ J.comap mk := hJtop ▸ Submodule.mem_top
        simpa using h1J
    rw [hpm, hmax_eq]
  haveI : IsArtinianRing B := isArtinianRing_of_isLocalRing_of_forall_isPrime_eq B huniqB
  let L := Localization.AtPrime q
  let loc : A →+* L := algebraMap A L
  let qL : Ideal L := Ideal.map loc q
  let qSym : ℕ → Ideal A := fun n => (qL ^ n).comap loc
  have hanti : ∀ {m n : ℕ}, m ≤ n → qSym n ≤ qSym m := fun h =>
    Ideal.comap_mono (Ideal.pow_le_pow_right h)
  let chain : ℕ →o (Ideal B)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((qSym n).map mk),
     fun _ _ h => Ideal.map_mono (hanti h)⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
  have hstab : (qSym n).map mk = (qSym (n + 1)).map mk := hn (n + 1) (Nat.le_succ n)
  have hx_not_q : x ∉ q := by
    intro hxq
    exact absurd (huniq q hqP hxq) hq.ne
  have hle_sup : qSym n ≤ qSym (n + 1) ⊔ I • qSym n := by
    intro a ha
    have hma : mk a ∈ (qSym (n + 1)).map mk := by
      rw [← hstab]
      exact Ideal.mem_map_of_mem mk ha
    rw [Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective] at hma
    rcases hma with ⟨b, hb, hba⟩
    have hdiff : a - b ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hba, sub_self]
    rw [Ideal.mem_span_singleton] at hdiff
    rcases hdiff with ⟨r, hr⟩
    have hrx : r * x ∈ qSym n := by
      have : r * x = a - b := by rw [mul_comm, ← hr]
      rw [this]
      exact (qSym n).sub_mem ha (hanti (Nat.le_succ n) hb)
    have hr_mem : r ∈ qSym n := by
      show loc r ∈ qL ^ n
      have hrx' : loc r * loc x ∈ qL ^ n := by
        have h0 : loc (r * x) ∈ qL ^ n := hrx
        rwa [map_mul] at h0
      have hu : IsUnit (loc x) :=
        IsLocalization.map_units (S := L) (⟨x, hx_not_q⟩ : q.primeCompl)
      rcases hu with ⟨u, hu⟩
      have heq : loc r = (loc r * loc x) * (u⁻¹ : Lˣ) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [heq]
      exact (qL ^ n).mul_mem_right _ hrx'
    have hab : a = b + x * r := by
      linear_combination hr
    rw [hab]
    refine Submodule.add_mem_sup hb ?_
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hr_mem
  have hle_next : qSym n ≤ qSym (n + 1) := by
    have hI_jac : I ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact hI_le
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) hI_jac hle_sup
  have hqL_le : qL ^ n ≤ qL • (qL ^ n) := by
    have hmap := Ideal.map_mono (f := loc) hle_next
    have h1 : (qSym n).map loc = qL ^ n := IsLocalization.map_comap q.primeCompl L (qL ^ n)
    have h2 : (qSym (n + 1)).map loc = qL ^ (n + 1) := IsLocalization.map_comap q.primeCompl L (qL ^ (n + 1))
    rw [h1, h2, pow_succ'] at hmap
    rw [smul_eq_mul]
    exact hmap
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing q.primeCompl L inferInstance
  have hqL_max : qL = maximalIdeal L := map_prime_eq_maximalIdeal q
  have hqL_bot : qL ^ n = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot qL (qL ^ n) (IsNoetherian.noetherian _)
    · exact hqL_le
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, hqL_max]
  have hq_le_nzd : q.primeCompl ≤ nonZeroDivisors A :=
    le_nonZeroDivisors_of_noZeroDivisors (fun h0 => h0 q.zero_mem)
  haveI : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors A hq_le_nzd
  have hqL_zero : qL = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hyn : y ^ n ∈ qL ^ n := Ideal.pow_mem_pow hy n
    rw [hqL_bot, Ideal.mem_bot] at hyn
    exact pow_eq_zero hyn
  rw [eq_bot_iff]
  intro y hy
  have hly : loc y = 0 := by
    have : loc y ∈ qL := Ideal.mem_map_of_mem loc hy
    rwa [hqL_zero, Ideal.mem_bot] at this
  have hinj : Function.Injective loc := IsLocalization.injective L hq_le_nzd
  exact hinj (by rw [hly, map_zero])

private lemma krull_pit {A : Type} [CommRing A] [IsNoetherianRing A]
    (x : A) (P : Ideal A) [hPP : P.IsPrime] (hP : P ∈ (Ideal.span {x}).minimalPrimes) :
    P.primeHeight ≤ 1 := by
  unfold Ideal.primeHeight
  change Order.height (⟨P, hPP⟩ : PrimeSpectrum A) ≤ ((1 : ℕ) : ℕ∞)
  rw [Order.height_le_coe_iff]
  intro q hq
  change Order.height q < 1
  by_contra hnot
  push_neg at hnot
  have h1 : (0 : ℕ∞) < Order.height q := lt_of_lt_of_le (by decide) hnot
  rw [Order.height_eq_iSup_last_eq] at h1
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp h1
  obtain ⟨hslast, hlen⟩ := lt_iSup_iff.mp hs
  have hlen1 : 1 ≤ s.length := by
    have : (0 : ℕ∞) < (s.length : ℕ∞) := hlen
    exact_mod_cast this
  let p₀ : Ideal A := (s ⟨0, Nat.zero_lt_succ _⟩).asIdeal
  haveI hp₀ : p₀.IsPrime := (s ⟨0, Nat.zero_lt_succ _⟩).isPrime
  have hp₀_lt_q : p₀ < q.asIdeal := by
    have hlt : s ⟨0, Nat.zero_lt_succ _⟩ < s.last :=
      s.strictMono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (s.length + 1)) < Fin.last s.length from
        Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hlen1))
    rw [hslast] at hlt
    exact hlt
  have hq_lt_P : q.asIdeal < P := hq
  let D := A ⧸ p₀
  let mk : A →+* D := Ideal.Quotient.mk p₀
  haveI : IsDomain D := Ideal.Quotient.isDomain p₀
  haveI : IsNoetherianRing D := isNoetherianRing_of_surjective A D mk Ideal.Quotient.mk_surjective
  let P_D : Ideal D := P.map mk
  let q_D : Ideal D := q.asIdeal.map mk
  have hP_D_comap : P_D.comap mk = P := by
    rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
    change P ⊔ RingHom.ker mk = P
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr (hp₀_lt_q.trans hq_lt_P).le
  have hq_D_comap : q_D.comap mk = q.asIdeal := by
    rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
    change q.asIdeal ⊔ RingHom.ker mk = q.asIdeal
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr hp₀_lt_q.le
  haveI hP_D_prime : P_D.IsPrime := map_quot_isPrime (hp₀_lt_q.trans hq_lt_P).le
  haveI : q.asIdeal.IsPrime := q.isPrime
  haveI hq_D_prime : q_D.IsPrime := map_quot_isPrime hp₀_lt_q.le
  have hq_D_lt : q_D < P_D := by
    refine lt_of_le_of_ne (Ideal.map_mono hq_lt_P.le) ?_
    intro heq
    have := congrArg (Ideal.comap mk) heq
    rw [hq_D_comap, hP_D_comap] at this
    exact hq_lt_P.ne this
  have hq_D_ne_bot : q_D ≠ ⊥ := by
    intro hbot
    have := congrArg (Ideal.comap mk) hbot
    rw [hq_D_comap] at this
    have hker : (⊥ : Ideal D).comap mk = p₀ := by
      ext a
      change mk a = 0 ↔ a ∈ p₀
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [hker] at this
    exact hp₀_lt_q.ne' this
  let L := Localization.AtPrime P_D
  let loc : D →+* L := algebraMap D L
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing P_D.primeCompl L inferInstance
  have hPD_nzd : P_D.primeCompl ≤ nonZeroDivisors D :=
    le_nonZeroDivisors_of_noZeroDivisors (fun h0 => h0 P_D.zero_mem)
  haveI : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors D hPD_nzd
  have hxP : x ∈ P := hP.1.2 (Ideal.subset_span rfl)
  have hxL : loc (mk x) ∈ maximalIdeal L := by
    rw [← map_prime_eq_maximalIdeal P_D]
    exact Ideal.mem_map_of_mem loc (Ideal.mem_map_of_mem mk hxP)
  have huniqL : ∀ p : Ideal L, p.IsPrime → loc (mk x) ∈ p → p = maximalIdeal L := by
    intro p hp hxp
    let p_D : Ideal D := p.comap loc
    have hp_D : p_D.IsPrime := hp.comap loc
    have hp_D_le : p_D ≤ P_D := by
      have hord := (IsLocalization.orderIsoOfPrime P_D.primeCompl L ⟨p, hp⟩).2.2
      intro d hd
      by_contra hnot
      exact Set.disjoint_left.mp hord hnot hd
    let p_A : Ideal A := p_D.comap mk
    have hp_A : p_A.IsPrime := hp_D.comap mk
    have hp_A_le : p_A ≤ P := by
      rw [← hP_D_comap]
      exact Ideal.comap_mono hp_D_le
    have hx_pA : Ideal.span {x} ≤ p_A :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxp)
    have hp_A_eq : p_A = P := le_antisymm hp_A_le (hP.2 ⟨hp_A, hx_pA⟩ hp_A_le)
    have hp_D_eq : p_D = P_D := by
      rw [← Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective p_D]
      exact congrArg (Ideal.map mk) hp_A_eq
    rw [← IsLocalization.map_comap P_D.primeCompl L p, ← map_prime_eq_maximalIdeal P_D]
    exact congrArg (Ideal.map loc) hp_D_eq
  let q_L : Ideal L := q_D.map loc
  have hq_disj : Disjoint (P_D.primeCompl : Set D) (q_D : Set D) :=
    Set.disjoint_left.mpr fun a ha hqa => ha (hq_D_lt.le hqa)
  haveI hq_L_prime : q_L.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint P_D.primeCompl L q_D hq_D_prime hq_disj
  have hq_L_comap : q_L.comap loc = q_D :=
    IsLocalization.comap_map_of_isPrime_disjoint P_D.primeCompl L q_D hq_D_prime hq_disj
  have hq_L_lt : q_L < maximalIdeal L := by
    rw [← map_prime_eq_maximalIdeal P_D]
    refine lt_of_le_of_ne (Ideal.map_mono hq_D_lt.le) ?_
    intro heq
    have := congrArg (Ideal.comap loc) heq
    rw [hq_L_comap, map_prime_eq_maximalIdeal P_D,
        IsLocalization.AtPrime.comap_maximalIdeal L P_D] at this
    exact hq_D_lt.ne this
  have hq_L_bot : q_L = ⊥ := krull_pit_local_domain L (loc (mk x)) hxL huniqL q_L hq_L_lt
  have hinj : Function.Injective loc := IsLocalization.injective L hPD_nzd
  have hq_D_bot : q_D = ⊥ := by
    rw [← hq_L_comap, hq_L_bot]
    ext d
    change loc d = 0 ↔ d = 0
    exact ⟨fun h => hinj (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  exact hq_D_ne_bot hq_D_bot

private lemma exists_maximal_prime_lt {A : Type} [CommRing A] [IsNoetherianRing A]
    (P Q : Ideal A) [Q.IsPrime] (hQP : Q < P) :
    ∃ Q' : Ideal A, Q ≤ Q' ∧ Q'.IsPrime ∧ Q' < P ∧ ∀ M : Ideal A, M.IsPrime → Q' < M → ¬ M < P := by
  let S : Set (Ideal A) := { I | Q ≤ I ∧ I.IsPrime ∧ I < P }
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ s ∈ c, s ≤ ub := by
    intro c hcS hch y hy
    have hce : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨?_, ?_, ?_⟩, fun s hs => le_sSup hs⟩
    · exact (hcS hy).1.trans (le_sSup hy)
    · have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      constructor
      · intro htop
        have h1 : (1 : A) ∈ sSup c := htop ▸ Submodule.mem_top
        rw [Submodule.mem_sSup_of_directed hce hdir] at h1
        rcases h1 with ⟨I, hIc, h1I⟩
        exact (hcS hIc).2.1.ne_top (Ideal.eq_top_of_isUnit_mem I h1I isUnit_one)
      · intro a b hab
        rw [Submodule.mem_sSup_of_directed hce hdir] at hab
        rcases hab with ⟨I, hIc, habI⟩
        rcases (hcS hIc).2.1.mem_or_mem habI with ha | hb
        · exact Or.inl (le_sSup hIc ha)
        · exact Or.inr (le_sSup hIc hb)
    · refine lt_of_le_of_ne (sSup_le fun I hI => (hcS hI).2.2.le) ?_
      intro heq
      obtain ⟨t, ht⟩ := IsNoetherian.noetherian P
      have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      have hex : ∀ x ∈ t, ∃ I ∈ c, x ∈ I := fun x hx => by
        have hxP : x ∈ sSup c := heq.symm ▸ (ht ▸ Ideal.subset_span hx)
        exact (Submodule.mem_sSup_of_directed hce hdir).mp hxP
      have hex_fin : ∀ u : Finset A, (∀ x ∈ u, ∃ I ∈ c, x ∈ I) → ∃ I ∈ c, (u : Set A) ⊆ I := by
        classical
        intro u
        induction u using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨y, hy, by simp⟩
        | @insert a s ha ih =>
          intro hu
          obtain ⟨I₁, hI₁, hs₁⟩ := ih (fun x hx => hu x (Finset.mem_insert_of_mem hx))
          obtain ⟨I₂, hI₂, ha₂⟩ := hu a (Finset.mem_insert_self a s)
          obtain ⟨I₃, hI₃, h13, h23⟩ := hdir I₁ hI₁ I₂ hI₂
          refine ⟨I₃, hI₃, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact h23 ha₂
          · exact h13 (hs₁ hxs)
      obtain ⟨I, hIc, htI⟩ := hex_fin t hex
      have hPI : P ≤ I := ht ▸ Ideal.span_le.mpr htI
      exact (hcS hIc).2.2.not_le hPI
  obtain ⟨Q', hQQ', hmax⟩ := zorn_le_nonempty₀ S hchain Q ⟨le_rfl, inferInstance, hQP⟩
  have hQ'S : Q' ∈ S := hmax.prop
  refine ⟨Q', hQ'S.1, hQ'S.2.1, hQ'S.2.2, ?_⟩
  intro M hM hQ'M hMP
  have hMS : M ∈ S := ⟨hQ'S.1.trans hQ'M.le, hM, hMP⟩
  exact hQ'M.not_le (hmax.le_of_ge hMS hQ'M.le)

private lemma krull_height_local_step {L : Type} [CommRing L] [IsLocalRing L] [IsNoetherianRing L]
    (n : ℕ)
    (ih : ∀ (t : Finset L), t.card ≤ n → ∀ (Q : Ideal L) [Q.IsPrime],
      Q ∈ (Ideal.span (t : Set L)).minimalPrimes → Q.primeHeight ≤ n)
    (sL : Finset L) (hsL : sL.card ≤ n + 1)
    (hmax_min : maximalIdeal L ∈ (Ideal.span (sL : Set L)).minimalPrimes) :
    (maximalIdeal L).primeHeight ≤ ((n + 1 : ℕ) : ℕ∞) := by
  classical
  unfold Ideal.primeHeight
  rw [Order.height_le_coe_iff]
  intro Q hQ
  have hlt_iff : ∀ (a : ℕ∞), a < ((n + 1 : ℕ) : ℕ∞) ↔ a ≤ (n : ℕ∞) := by
    intro a
    cases a with
    | top => simp
    | coe m => norm_cast; omega
  rw [hlt_iff]
  change Q.asIdeal.primeHeight ≤ (n : ℕ)
  haveI : Q.asIdeal.IsPrime := Q.isPrime
  obtain ⟨Q', hQQ', hQ'p, hQ'lt, hQ'max⟩ :=
    exists_maximal_prime_lt (maximalIdeal L) Q.asIdeal hQ
  haveI : Q'.IsPrime := hQ'p
  refine le_trans (Ideal.primeHeight_mono hQQ') ?_
  have hex_x : ∃ x ∈ sL, x ∉ Q' := by
    by_contra hall
    push_neg at hall
    have hsQ' : Ideal.span (sL : Set L) ≤ Q' := Ideal.span_le.mpr fun y hy => hall y hy
    exact hQ'lt.not_le (hmax_min.2 ⟨hQ'p, hsQ'⟩ hQ'lt.le)
  obtain ⟨x, hx_sL, hx_not_Q'⟩ := hex_x
  let s' := sL.erase x
  have hs'_card : s'.card ≤ n := by
    have h1 : s'.card + 1 = sL.card := Finset.card_erase_add_one hx_sL
    omega
  have hrad : maximalIdeal L ≤ (Q' ⊔ Ideal.span {x}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro M ⟨hsupM, hMp⟩
    have hQ'M : Q' < M := lt_of_le_of_ne (le_sup_left.trans hsupM) fun heq => by
      rw [heq] at hx_not_Q'
      exact hx_not_Q' (le_sup_right.trans hsupM <| Ideal.subset_span rfl)
    have hMle : M ≤ maximalIdeal L := IsLocalRing.le_maximalIdeal hMp.ne_top
    by_contra hnot
    exact hQ'max M hMp hQ'M (lt_of_le_of_ne hMle fun heq => hnot heq.ge)
  have hpow : ∀ y ∈ s', ∃ qy ∈ Q', ∃ (m : ℕ) (a : L), y ^ m = qy + a * x := by
    intro y hy
    have hy_max : y ∈ maximalIdeal L :=
      hmax_min.1.2 (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hy)))
    obtain ⟨m, hm⟩ := hrad hy_max
    rcases Submodule.mem_sup.mp hm with ⟨qy, hqy, r, hr, heq⟩
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨a, rfl⟩
    exact ⟨qy, hqy, m, a, by rw [← heq, mul_comm]⟩
  let qOf : L → L := fun y =>
    if h : y ∈ s' then (hpow y h).choose else 0
  let t : Finset L := s'.image qOf
  have ht_card : t.card ≤ n := le_trans Finset.card_image_le hs'_card
  let J : Ideal L := Ideal.span (t : Set L)
  have hJQ' : J ≤ Q' := by
    rw [Ideal.span_le, Finset.coe_image]
    rintro _ ⟨y, hy, rfl⟩
    change qOf y ∈ Q'
    have hy' : y ∈ s' := hy
    dsimp only [qOf]
    rw [dif_pos hy']
    exact (hpow y hy').choose_spec.1
  let D := L ⧸ J
  let mk : L →+* D := Ideal.Quotient.mk J
  haveI : IsNoetherianRing D := isNoetherianRing_of_surjective L D mk Ideal.Quotient.mk_surjective
  let mD : Ideal D := (maximalIdeal L).map mk
  let Q'D : Ideal D := Q'.map mk
  have hmD_comap : mD.comap mk = maximalIdeal L := by
    rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
    change maximalIdeal L ⊔ RingHom.ker mk = maximalIdeal L
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr (hJQ'.trans hQ'lt.le)
  have hQ'D_comap : Q'D.comap mk = Q' := by
    rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
    change Q' ⊔ RingHom.ker mk = Q'
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr hJQ'
  haveI hmD_prime : mD.IsPrime := map_quot_isPrime (hJQ'.trans hQ'lt.le)
  haveI hQ'D_prime : Q'D.IsPrime := map_quot_isPrime hJQ'
  have hQ'D_lt : Q'D < mD := by
    refine lt_of_le_of_ne (Ideal.map_mono hQ'lt.le) ?_
    intro heq
    have := congrArg (Ideal.comap mk) heq
    rw [hQ'D_comap, hmD_comap] at this
    exact hQ'lt.ne this
  have hmD_min : mD ∈ (Ideal.span {mk x}).minimalPrimes := by
    refine ⟨⟨hmD_prime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_map_of_mem mk (hmax_min.1.2 (Ideal.subset_span hx_sL))))⟩, ?_⟩
    rintro M ⟨hMp, hxM⟩ hMle
    let M_L : Ideal L := M.comap mk
    have hMLp : M_L.IsPrime := hMp.comap mk
    have hMLle : M_L ≤ maximalIdeal L := IsLocalRing.le_maximalIdeal hMLp.ne_top
    have hxML : x ∈ M_L := hxM (Ideal.subset_span rfl)
    have hJML : J ≤ M_L := by
      intro z hz
      show mk z ∈ M
      have : mk z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
      rw [this]; exact M.zero_mem
    have hsML : Ideal.span (sL : Set L) ≤ M_L := by
      rw [Ideal.span_le]
      intro y hy
      by_cases hyx : y = x
      · exact hyx ▸ hxML
      · have hys' : y ∈ s' := Finset.mem_erase.mpr ⟨hyx, hy⟩
        obtain ⟨m, a, hma⟩ := (hpow y hys').choose_spec.2
        have hqy_mem : qOf y ∈ J :=
          Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem qOf hys'))
        have hqy_eq : qOf y = (hpow y hys').choose := dif_pos hys'
        have hym : y ^ m ∈ M_L := by
          rw [hma, ← hqy_eq]
          exact M_L.add_mem (hJML hqy_mem) (M_L.mul_mem_left a hxML)
        exact hMLp.mem_of_pow_mem m hym
    have hMLeq : M_L = maximalIdeal L := le_antisymm hMLle (hmax_min.2 ⟨hMLp, hsML⟩ hMLle)
    rw [← Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective M]
    exact (congrArg (Ideal.map mk) hMLeq).ge
  have hpit : mD.primeHeight ≤ 1 := krull_pit (mk x) mD hmD_min
  have hQ'D_ht0 : Q'D.primeHeight = 0 := by
    have hlt := Ideal.primeHeight_add_one_le_of_lt hQ'D_lt
    have hle : Q'D.primeHeight + 1 ≤ 1 := hlt.trans hpit
    cases hval : Q'D.primeHeight with
    | top => simp [hval] at hle
    | coe k =>
      rw [hval] at hle
      have hk : k + 1 ≤ 1 := by exact_mod_cast hle
      have : k = 0 := by omega
      simp [this]
  have hQ'_min : Q' ∈ J.minimalPrimes := by
    refine ⟨⟨hQ'p, hJQ'⟩, ?_⟩
    rintro M ⟨hMp, hJM⟩ hMQ'
    let MD : Ideal D := M.map mk
    have hMD_comap : MD.comap mk = M := by
      rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective]
      change M ⊔ RingHom.ker mk = M
      rw [Ideal.mk_ker]
      exact sup_eq_left.mpr hJM
    haveI : M.IsPrime := hMp
    haveI hMD_prime : MD.IsPrime := map_quot_isPrime hJM
    have hMD_le : MD ≤ Q'D := Ideal.map_mono hMQ'
    by_contra hnot
    have hM_lt : M < Q' := lt_of_le_of_ne hMQ' (fun heq => hnot (heq ▸ le_rfl))
    have hMD_lt : MD < Q'D := lt_of_le_of_ne hMD_le fun heq => by
      have := congrArg (Ideal.comap mk) heq
      rw [hMD_comap, hQ'D_comap] at this
      exact hM_lt.ne this
    have h1 := Ideal.primeHeight_add_one_le_of_lt hMD_lt
    rw [hQ'D_ht0] at h1
    have : (1 : ℕ∞) ≤ 0 := le_trans le_add_self h1
    exact absurd this (by decide)
  exact ih t ht_card Q' hQ'_min

private lemma krull_height_theorem :
    ∀ (n : ℕ) {A : Type} [CommRing A] [IsNoetherianRing A]
      (s : Finset A), s.card ≤ n →
      ∀ (P : Ideal A) [P.IsPrime], P ∈ (Ideal.span (s : Set A)).minimalPrimes →
      P.primeHeight ≤ n
  | 0, A, _, _, s, hs, P, hPP, hP => by
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst hs0
    unfold Ideal.primeHeight
    change Order.height (⟨P, hPP⟩ : PrimeSpectrum A) ≤ ((0 : ℕ) : ℕ∞)
    rw [Order.height_le_coe_iff]
    intro q hq
    have hle : P ≤ q.asIdeal := hP.2 ⟨q.isPrime, by simp⟩ hq.le
    exact absurd hle hq.not_le
  | n + 1, A, _, _, s, hs, P, hPP, hP => by
    classical
    let L := Localization.AtPrime P
    let loc : A →+* L := algebraMap A L
    haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
    have hht_eq : P.primeHeight = (maximalIdeal L).primeHeight := by
      have h1 := IsLocalization.primeHeight_comap P.primeCompl (maximalIdeal L)
      have h2 : (maximalIdeal L).comap loc = P := IsLocalization.AtPrime.comap_maximalIdeal L P
      have h3 : (⟨(maximalIdeal L).comap loc, inferInstance⟩ : PrimeSpectrum A) = ⟨P, hPP⟩ :=
        PrimeSpectrum.ext h2
      rw [← h1]
      unfold Ideal.primeHeight
      exact congrArg Order.height h3.symm
    rw [hht_eq]
    let sL : Finset L := s.image loc
    have hsL_card : sL.card ≤ n + 1 := le_trans Finset.card_image_le hs
    have hmax_min : maximalIdeal L ∈ (Ideal.span (sL : Set L)).minimalPrimes := by
      refine ⟨⟨(maximalIdeal.isMaximal L).isPrime, ?_⟩, ?_⟩
      · rw [← map_prime_eq_maximalIdeal P, Ideal.span_le, Finset.coe_image]
        rintro _ ⟨y, hy, rfl⟩
        exact Ideal.mem_map_of_mem loc (hP.1.2 (Ideal.subset_span hy))
      · rintro M ⟨hMp, hsM⟩ hMle
        let M_A : Ideal A := M.comap loc
        have hMAp : M_A.IsPrime := hMp.comap loc
        have hMAle : M_A ≤ P := by
          rw [← IsLocalization.AtPrime.comap_maximalIdeal L P]
          exact Ideal.comap_mono hMle
        have hsMA : Ideal.span (s : Set A) ≤ M_A := by
          rw [Ideal.span_le]
          intro y hy
          exact hsM (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem loc hy)))
        have hMAeq : M_A = P := le_antisymm hMAle (hP.2 ⟨hMAp, hsMA⟩ hMAle)
        rw [← IsLocalization.map_comap P.primeCompl L M, ← map_prime_eq_maximalIdeal P]
        exact (congrArg (Ideal.map loc) hMAeq).ge
    exact krull_height_local_step n (fun t ht Q _ hQ => krull_height_theorem n t ht Q hQ) sL hsL_card hmax_min

private lemma exists_finset_span_maximalIdeal
    (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ s : Finset A, s.card ≤ Module.finrank (ResidueField A) (CotangentSpace A) ∧
      Ideal.span (s : Set A) = maximalIdeal A := by
  classical
  let b := Module.finBasis (ResidueField A) (CotangentSpace A)
  have hsurj : ∀ i, ∃ x : maximalIdeal A, (maximalIdeal A).toCotangent x = b i :=
    fun i => (maximalIdeal A).toCotangent_surjective (b i)
  let x : Fin (Module.finrank (ResidueField A) (CotangentSpace A)) → maximalIdeal A :=
    fun i => (hsurj i).choose
  have hx : ∀ i, (maximalIdeal A).toCotangent (x i) = b i := fun i => (hsurj i).choose_spec
  have hspan_cot : Submodule.span (ResidueField A) ((maximalIdeal A).toCotangent '' Set.range x) = ⊤ := by
    have himg : (maximalIdeal A).toCotangent '' Set.range x = Set.range b := by
      ext v
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hx i).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨x i, ⟨i, rfl⟩, hx i⟩
    rw [himg]
    exact b.span_eq
  have hspan_top : Submodule.span A (Set.range x) = ⊤ :=
    (CotangentSpace.span_image_eq_top_iff).mp hspan_cot
  let s : Finset A := Finset.univ.image (fun i => (x i : A))
  refine ⟨s, ?_, ?_⟩
  · exact le_trans Finset.card_image_le (by simp)
  · have hmap := congrArg (Submodule.map (maximalIdeal A).subtype) hspan_top
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
    convert hmap using 2
    ext a
    simp [s]

private lemma ringKrullDim_le_finrank_cotangentSpace
    (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ringKrullDim A ≤ (Module.finrank (ResidueField A) (CotangentSpace A) : WithBot ℕ∞) := by
  rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim]
  obtain ⟨s, hscard, hspan⟩ := exists_finset_span_maximalIdeal A
  have hmin : maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
    rw [hspan]
    exact Ideal.minimalPrimes_eq_subsingleton_self (I := maximalIdeal A) ▸ Set.mem_singleton _
  exact WithBot.coe_le_coe.mpr (krull_height_theorem _ s hscard (maximalIdeal A) hmin)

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

private lemma ker_mapRingHom_mk {R : Type} [CommRing R] (q : Ideal R) :
    RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk q)) = Ideal.map (Polynomial.C : R →+* R[X]) q := by
  let φ : R[X] →+* (R ⧸ q)[X] := Polynomial.mapRingHom (Ideal.Quotient.mk q)
  apply le_antisymm
  · intro p hp
    have hcoeff : ∀ n, p.coeff n ∈ q := fun n => by
      have h0 : (φ p).coeff n = 0 := by rw [RingHom.mem_ker.mp hp]; simp
      have h1 : (φ p).coeff n = Ideal.Quotient.mk q (p.coeff n) := Polynomial.coeff_map _ n
      rw [h1] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [p.as_sum_support_C_mul_X_pow]
    refine Ideal.sum_mem _ fun n _ => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem Polynomial.C (hcoeff n))
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    show φ (Polynomial.C r) = 0
    have h1 : φ (Polynomial.C r) = Polynomial.C (Ideal.Quotient.mk q r) := Polynomial.map_C _
    rw [h1, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

private lemma map_C_isPrime {R : Type} [CommRing R] (q : Ideal R) [q.IsPrime] :
    (Ideal.map (Polynomial.C : R →+* R[X]) q).IsPrime := by
  haveI : IsDomain (R ⧸ q) := Ideal.Quotient.isDomain q
  rw [← ker_mapRingHom_mk q]
  exact RingHom.ker_isPrime _

private lemma comap_C_map_C {R : Type} [CommRing R] (q : Ideal R) :
    (Ideal.map (Polynomial.C : R →+* R[X]) q).comap Polynomial.C = q := by
  rw [← ker_mapRingHom_mk q]
  ext r
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  change Polynomial.map (Ideal.Quotient.mk q) (Polynomial.C r) = 0 ↔ r ∈ q
  rw [Polynomial.map_C, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

private lemma exists_ltSeries_of_ringKrullDim_eq
    (R : Type) [CommRing R] [IsLocalRing R] (d : ℕ)
    (hd : ringKrullDim R = (d : WithBot ℕ∞)) :
    ∃ p : LTSeries (PrimeSpectrum R), p.length = d ∧ p.last = ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩ := by
  have hht : Order.height (⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩ : PrimeSpectrum R) = d := by
    have h1 := IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim (R := R)
    rw [hd] at h1
    exact WithBot.coe_inj.mp h1
  obtain ⟨p, hplast, hplen⟩ := Order.exists_series_of_height_eq_coe
    (⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩ : PrimeSpectrum R) hht
  exact ⟨p, hplen, hplast⟩

end FateX69

/--
Let \( A \) be a Noetherian ring.
If \( R \) is a regular local ring with maximal ideal \( \mathfrak{m} \) and \( P \in \operatorname{Spec}(R[x]) \)
is a prime ideal with \( \mathfrak{m} = P \cap R \), then \( R[x]_P \) is regular.
-/
theorem IsRegularLocalRing.regularAtPrime {R : Type} [CommRing R] [IsRegularLocalRing R]
    (P : Ideal R[X]) [P.IsPrime] [P.LiesOver (maximalIdeal R)] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  classical
  haveI : IsNoetherianRing R[X] := Polynomial.isNoetherianRing
  haveI hNoethA : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  let A := Localization.AtPrime P
  let loc : R[X] →+* A := algebraMap R[X] A
  let m := maximalIdeal R
  let d := Module.finrank (ResidueField R) (CotangentSpace R)
  have hdimR : ringKrullDim R = (d : WithBot ℕ∞) := IsRegularLocalRing.reg.symm
  obtain ⟨s, hscard, hspan_m⟩ := FateX69.exists_finset_span_maximalIdeal R
  obtain ⟨chain, hchain_len, hchain_last⟩ := FateX69.exists_ltSeries_of_ringKrullDim_eq R d hdimR
  have hP_over : P.comap Polynomial.C = m := (Ideal.LiesOver.over (P := P) (p := m)).symm
  have hm_le_P : Ideal.map Polynomial.C m ≤ P := by
    rw [Ideal.map_le_iff_le_comap, hP_over]
  let π : R[X] →+* (ResidueField R)[X] := Polynomial.mapRingHom (Ideal.Quotient.mk m)
  have hπ_surj : Function.Surjective π := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hπ_ker : RingHom.ker π = Ideal.map Polynomial.C m := FateX69.ker_mapRingHom_mk m
  let Pbar : Ideal (ResidueField R)[X] := P.map π
  have hPbar_comap : Pbar.comap π = P := by
    rw [Ideal.comap_map_of_surjective π hπ_surj]
    change P ⊔ RingHom.ker π = P
    rw [hπ_ker]
    exact sup_eq_left.mpr hm_le_P
  let chainX : LTSeries (PrimeSpectrum R[X]) :=
    { length := chain.length
      toFun := fun i =>
        haveI := (chain i).isPrime
        ⟨Ideal.map Polynomial.C (chain i).asIdeal, FateX69.map_C_isPrime (chain i).asIdeal⟩
      step := fun i => by
        have hlt : (chain i.castSucc).asIdeal < (chain i.succ).asIdeal := chain.step i
        refine lt_of_le_of_ne (Ideal.map_mono hlt.le) ?_
        intro heq
        have := congrArg (fun Q : PrimeSpectrum R[X] => Q.asIdeal.comap Polynomial.C) heq
        dsimp only at this
        rw [FateX69.comap_C_map_C, FateX69.comap_C_map_C] at this
        exact hlt.ne this }
  have hchainX_last : chainX.last = ⟨Ideal.map Polynomial.C m, FateX69.map_C_isPrime m⟩ := by
    apply PrimeSpectrum.ext
    change Ideal.map Polynomial.C (chain.last).asIdeal = Ideal.map Polynomial.C m
    rw [hchain_last]
  have hkrull_le : ringKrullDim A ≤ (Module.finrank (ResidueField A) (CotangentSpace A) : WithBot ℕ∞) :=
    FateX69.ringKrullDim_le_finrank_cotangentSpace A
  have hkrull_eq : ringKrullDim A = (P.primeHeight : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P A, Ideal.height_eq_primeHeight]
  refine ⟨?_⟩
  by_cases hPbar : Pbar = ⊥
  · have hP_eq : P = Ideal.map Polynomial.C m := by
      rw [← hPbar_comap, hPbar, ← hπ_ker]
      ext p; simp [RingHom.mem_ker]
    have hfin_le : Module.finrank (ResidueField A) (CotangentSpace A) ≤ d := by
      let sA : Finset A := s.image (loc.comp Polynomial.C)
      have hspanA : Ideal.span (sA : Set A) = maximalIdeal A := by
        have hmapP : Ideal.map loc P = Ideal.map loc (Ideal.map Polynomial.C m) :=
          congrArg (Ideal.map loc) hP_eq
        rw [← FateX69.map_prime_eq_maximalIdeal P, hmapP]
        dsimp only [m]
        rw [← hspan_m, Ideal.map_span, Ideal.map_span]
        congr 1
        ext x
        simp [sA, RingHom.comp_apply]
      exact le_trans (FateX69.finrank_cotangentSpace_le_of_span A sA hspanA)
        (le_trans Finset.card_image_le hscard)
    have hdim_ge : (d : ℕ∞) ≤ P.primeHeight := by
      rw [← hchain_len]
      have hlast_eq : chainX.last = ⟨P, inferInstance⟩ := by
        apply PrimeSpectrum.ext
        rw [hchainX_last]
        exact hP_eq.symm
      exact Order.length_le_height (p := chainX) hlast_eq.le
    have hge_wb : (d : WithBot ℕ∞) ≤ ringKrullDim A := by
      rw [hkrull_eq]; exact WithBot.coe_le_coe.mpr hdim_ge
    have hle_wb : (Module.finrank (ResidueField A) (CotangentSpace A) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr (by exact_mod_cast hfin_le)
    exact le_antisymm (hle_wb.trans hge_wb) hkrull_le
  · obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal Pbar
    obtain ⟨f, hf⟩ := hπ_surj g
    have hf_mem : f ∈ P := by
      rw [← hPbar_comap]
      show π f ∈ Pbar
      rw [hf, hg]
      exact Ideal.subset_span rfl
    have hP_eq : P = Ideal.map Polynomial.C m ⊔ Ideal.span {f} := by
      apply le_antisymm
      · intro h hh
        have hπh : π h ∈ Pbar := Ideal.mem_map_of_mem π hh
        rw [hg] at hπh
        change π h ∈ Ideal.span {g} at hπh
        rw [Ideal.mem_span_singleton] at hπh
        rcases hπh with ⟨qbar, hqbar⟩
        obtain ⟨q, rfl⟩ := hπ_surj qbar
        have hsub : h - f * q ∈ RingHom.ker π := by
          rw [RingHom.mem_ker, map_sub, map_mul, hf, hqbar, sub_self]
        rw [hπ_ker] at hsub
        have heq : h = (h - f * q) + f * q := by ring
        rw [heq]
        exact Submodule.add_mem_sup hsub (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩)
      · exact sup_le hm_le_P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf_mem))
    have hfin_le : Module.finrank (ResidueField A) (CotangentSpace A) ≤ d + 1 := by
      let sA : Finset A := insert (loc f) (s.image (loc.comp Polynomial.C))
      have hspanA : Ideal.span (sA : Set A) = maximalIdeal A := by
        have hmapP : Ideal.map loc P = Ideal.map loc (Ideal.map Polynomial.C m ⊔ Ideal.span {f}) :=
          congrArg (Ideal.map loc) hP_eq
        rw [← FateX69.map_prime_eq_maximalIdeal P, hmapP, Ideal.map_sup]
        dsimp only [m]
        rw [← hspan_m, Ideal.map_span, Ideal.map_span, Ideal.map_span]
        rw [Finset.coe_insert, Ideal.span_insert, sup_comm]
        congr 1
        · congr 1
          ext x
          simp [RingHom.comp_apply]
        · ext x
          simp [Ideal.mem_span_singleton]
      have hcard : sA.card ≤ d + 1 := by
        calc sA.card
            ≤ (s.image (loc.comp Polynomial.C)).card + 1 := Finset.card_insert_le _ _
          _ ≤ s.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ d + 1 := Nat.add_le_add_right hscard 1
      exact le_trans (FateX69.finrank_cotangentSpace_le_of_span A sA hspanA) hcard
    have hm_lt_P : Ideal.map Polynomial.C m < P := by
      refine lt_of_le_of_ne hm_le_P ?_
      intro heq
      apply hPbar
      rw [eq_bot_iff]
      intro y hy
      rw [Ideal.mem_map_iff_of_surjective π hπ_surj] at hy
      rcases hy with ⟨p, hp, rfl⟩
      rw [← heq, ← hπ_ker] at hp
      exact Ideal.mem_bot.mpr hp
    have hstrict : chainX.last < ⟨P, inferInstance⟩ := by
      rw [hchainX_last]
      exact hm_lt_P
    let chainX' : LTSeries (PrimeSpectrum R[X]) := chainX.snoc ⟨P, inferInstance⟩ hstrict
    have hdim_ge : ((d + 1 : ℕ) : ℕ∞) ≤ P.primeHeight := by
      have hlen' : chainX'.length = d + 1 := by
        simp [chainX', chainX, hchain_len]
      have hlast' : chainX'.last = ⟨P, inferInstance⟩ := RelSeries.last_snoc _ _ _
      rw [← hlen']
      exact Order.length_le_height (p := chainX') hlast'.le
    have hge_wb : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
      rw [hkrull_eq]; exact WithBot.coe_le_coe.mpr hdim_ge
    have hle_wb : (Module.finrank (ResidueField A) (CotangentSpace A) : WithBot ℕ∞) ≤
        ((d + 1 : ℕ) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr (by exact_mod_cast hfin_le)
    exact le_antisymm (hle_wb.trans hge_wb) hkrull_le
