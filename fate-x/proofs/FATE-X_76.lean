import Mathlib

open List

/-- A ring $R$ is said to be \textit{catenary} if for any pair of prime ideals $\mathfrak{p} \subset
  \mathfrak{q}$, there exists an integer bounding the lengths of all finite chains of prime ideals
  $\mathfrak{p} = \mathfrak{p}_0 \subset \mathfrak{p}_1 \subset \dots \subset \mathfrak{p}_e =
  \mathfrak{q}$ and all maximal such chains have the same length. -/
def IsCatenary (R : Type) [CommRing R] : Prop :=
  ∀ p q : PrimeSpectrum R, p ≤ q →
  ∃ n : ℕ, ∀ (l : LTSeries (PrimeSpectrum R)), l.head = p → l.last = q →
  (∀ l' : LTSeries (PrimeSpectrum R), l'.head = p → l'.last = q → l.toList <+ l'.toList → l' = l) →
  l.toList.length = n

private lemma sup_pow_le_sup_pow {S : Type*} [CommRing S] (I J : Ideal S) (a b : ℕ) :
    (I ⊔ J) ^ (a + b) ≤ I ^ a ⊔ J ^ b := by
  have h : ∀ n a b : ℕ, n = a + b → (I ⊔ J) ^ n ≤ I ^ a ⊔ J ^ b := by
    intro n
    induction n with
    | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      simp
    | succ n ih =>
      intro a b hab
      match a, b with
      | 0, _ => rw [pow_zero, Ideal.one_eq_top, top_sup_eq]; exact le_top
      | _, 0 => rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
      | a' + 1, b' + 1 =>
        rw [pow_succ, Ideal.mul_sup]
        refine sup_le ?_ ?_
        · have h1 : (I ⊔ J) ^ n ≤ I ^ a' ⊔ J ^ (b' + 1) := ih a' (b' + 1) (by omega)
          refine (Ideal.mul_mono_left h1).trans ?_
          rw [Ideal.sup_mul]
          exact sup_le (by rw [← pow_succ]; exact le_sup_left)
            (Ideal.mul_le_right.trans le_sup_right)
        · have h2 : (I ⊔ J) ^ n ≤ I ^ (a' + 1) ⊔ J ^ b' := ih (a' + 1) b' (by omega)
          refine (Ideal.mul_mono_left h2).trans ?_
          rw [Ideal.sup_mul]
          exact sup_le (Ideal.mul_le_right.trans le_sup_left)
            (by rw [← pow_succ]; exact le_sup_right)
  exact h (a + b) a b rfl

private lemma ideal_pow_eq_bot_of_fg_nilpotent {S : Type*} [CommRing S] (M : Ideal S)
    (hfg : M.FG) (hnil : ∀ a ∈ M, ∃ k : ℕ, a ^ k = 0) : ∃ N : ℕ, M ^ N = ⊥ := by
  classical
  obtain ⟨s, rfl⟩ := hfg
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp⟩
  | @insert a s _ ih =>
    have hs : ∀ x ∈ Ideal.span (s : Set S), ∃ k : ℕ, x ^ k = 0 := fun x hx =>
      hnil x (Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert a s)) hx)
    obtain ⟨N₁, hN₁⟩ := ih hs
    obtain ⟨N₂, hN₂⟩ := hnil a (Ideal.subset_span (Finset.mem_insert_self a s))
    refine ⟨N₂ + N₁, eq_bot_iff.mpr ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert]
    refine (sup_pow_le_sup_pow (Ideal.span {a}) (Ideal.span (s : Set S)) N₂ N₁).trans ?_
    rw [hN₁, Ideal.span_singleton_pow, hN₂, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq]

private lemma isArtinianRing_of_noetherian_unique_prime {S : Type*} [CommRing S]
    [IsNoetherianRing S] (M : Ideal S) [M.IsMaximal]
    (huniq : ∀ P : Ideal S, P.IsPrime → P = M) : IsArtinianRing S := by
  classical
  have hnil : ∀ a ∈ M, ∃ k : ℕ, a ^ k = 0 := by
    intro a ha
    have hrad : M = (⊥ : Ideal S).radical := by
      rw [Ideal.radical_eq_sInf]
      apply le_antisymm
      · exact le_sInf fun P ⟨_, hP⟩ => le_of_eq (huniq P hP).symm
      · exact sInf_le ⟨bot_le, inferInstance⟩
    rw [hrad] at ha
    obtain ⟨k, hk⟩ := ha
    exact ⟨k, (Submodule.mem_bot S).mp hk⟩
  obtain ⟨N, hN⟩ := ideal_pow_eq_bot_of_fg_nilpotent M (IsNoetherian.noetherian M) hnil
  have hstep : ∀ k : ℕ, IsArtinian S (S ⧸ M ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      haveI : Subsingleton (S ⧸ (⊤ : Ideal S)) := by
        refine ⟨fun x y => ?_⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Ideal.Quotient.eq]
        trivial
      exact isArtinian_of_finite
    | succ k ih =>
      let qk1 := Ideal.Quotient.mkₐ S (M ^ (k + 1))
      let K : Submodule S (S ⧸ M ^ (k + 1)) := Submodule.map qk1.toLinearMap (M ^ k)
      have hQ_art : IsArtinian S ((S ⧸ M ^ (k + 1)) ⧸ K) := by
        let f : S ⧸ M ^ (k + 1) →ₗ[S] S ⧸ M ^ k :=
          Submodule.mapQ (M ^ (k + 1)) (M ^ k) LinearMap.id (Ideal.pow_le_pow_right (Nat.le_succ k))
        have hf_surj : Function.Surjective f := by
          intro x
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          exact ⟨Submodule.Quotient.mk a, rfl⟩
        have hf_ker : LinearMap.ker f = K := by
          ext x
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          simp only [LinearMap.mem_ker, f, Submodule.mapQ_apply, LinearMap.id_apply,
            Submodule.Quotient.mk_eq_zero, K, Submodule.mem_map, AlgHom.toLinearMap_apply,
            Ideal.Quotient.mkₐ_eq_mk]
          constructor
          · intro ha
            exact ⟨a, ha, rfl⟩
          · rintro ⟨b, hb, hab⟩
            have hsub : b - a ∈ M ^ (k + 1) := Ideal.Quotient.eq.mp hab
            have hle : M ^ (k + 1) ≤ M ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
            have : a = b - (b - a) := by ring
            rw [this]
            exact (M ^ k).sub_mem hb (hle hsub)
        let e : ((S ⧸ M ^ (k + 1)) ⧸ K) ≃ₗ[S] (S ⧸ M ^ k) :=
          (Submodule.quotEquivOfEq K (LinearMap.ker f) hf_ker.symm) ≪≫ₗ
            (LinearMap.quotKerEquivOfSurjective f hf_surj)
        exact isArtinian_of_linearEquiv e.symm
      have hK_ann : ∀ (r : S), r ∈ M → ∀ v : K, r • v = 0 := by
        intro r hr ⟨v, hv⟩
        apply Subtype.ext
        rcases hv with ⟨b, hb, rfl⟩
        change r • qk1 b = 0
        rw [← map_smul, smul_eq_mul]
        change Ideal.Quotient.mk (M ^ (k + 1)) (r * b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
        exact Ideal.mul_mem_mul hr hb
      have hK_fg : K.FG := by
        haveI : IsNoetherian S (S ⧸ M ^ (k + 1)) :=
          isNoetherian_of_surjective S qk1.toLinearMap
            (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
        exact IsNoetherian.noetherian K
      -- View K as a finite-dimensional vector space over the field S ⧸ M
      letI : Field (S ⧸ M) := Ideal.Quotient.field M
      let smulK : S ⧸ M → K → K := fun c v =>
        Quotient.liftOn' c (fun r => r • v) fun r₁ r₂ h => by
          have hr : r₁ - r₂ ∈ M := (Submodule.quotientRel_def M).mp h
          have h0 : (r₁ - r₂) • v = 0 := hK_ann (r₁ - r₂) hr v
          rw [sub_smul, sub_eq_zero] at h0
          exact h0
      letI modK : Module (S ⧸ M) K :=
        { smul := smulK
          one_smul := fun v => one_smul S v
          mul_smul := fun c₁ c₂ v => by
            obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
            obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
            exact mul_smul r₁ r₂ v
          smul_zero := fun c => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
            exact smul_zero r
          smul_add := fun c v₁ v₂ => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
            exact smul_add r v₁ v₂
          add_smul := fun c₁ c₂ v => by
            obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
            obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
            exact add_smul r₁ r₂ v
          zero_smul := fun v => zero_smul S v }
      have hK_fin : Module.Finite (S ⧸ M) K := by
        obtain ⟨s, hs⟩ := hK_fg
        let gens : Finset K := s.attach.image fun x => ⟨x.1, hs ▸ Submodule.subset_span x.2⟩
        refine ⟨⟨gens, ?_⟩⟩
        rw [eq_top_iff]
        intro ⟨v, hv⟩ _
        have hv' : v ∈ Submodule.span S (s : Set (S ⧸ M ^ (k + 1))) := hs.symm ▸ hv
        have hrec : ∀ w (hw : w ∈ Submodule.span S (s : Set (S ⧸ M ^ (k + 1)))),
            (⟨w, hs ▸ hw⟩ : K) ∈ Submodule.span (S ⧸ M) (gens : Set K) := by
          intro w hw
          refine Submodule.span_induction (p := fun w' hw' =>
              (⟨w', hs ▸ hw'⟩ : K) ∈ Submodule.span (S ⧸ M) (gens : Set K))
            (fun w' hw' => Submodule.subset_span (Finset.mem_image.mpr
              ⟨⟨w', hw'⟩, Finset.mem_attach _ _, rfl⟩))
            (Submodule.zero_mem _)
            (fun w₁ w₂ hw₁ hw₂ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
            (fun r w' hw' h' => by
              dsimp only at h' ⊢
              have hsmul : (⟨r • w', hs ▸ Submodule.smul_mem _ r hw'⟩ : K) =
                  Ideal.Quotient.mk M r • (⟨w', hs ▸ hw'⟩ : K) := rfl
              rw [hsmul]
              exact Submodule.smul_mem _ (Ideal.Quotient.mk M r) h') hw
        exact hrec v hv'
      haveI hK_artK : IsArtinian (S ⧸ M) K := isArtinian_of_fg_of_artinian'
      have hK_artS : IsArtinian S K := by
        rw [isArtinian_iff]
        let f_rel : ((· < ·) : Submodule S K → Submodule S K → Prop) →r
            ((· < ·) : Submodule (S ⧸ M) K → Submodule (S ⧸ M) K → Prop) :=
          { toFun := fun N =>
              { carrier := N.carrier
                add_mem' := N.add_mem'
                zero_mem' := N.zero_mem'
                smul_mem' := fun c v hv => by
                  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
                  exact N.smul_mem r hv }
            map_rel' := fun {N₁ N₂} h => lt_of_le_of_ne (fun v hv => h.le hv) fun heq =>
              h.ne (by ext v; exact iff_of_eq (congrFun (congrArg SetLike.coe heq) v)) }
        exact RelHomClass.wellFounded f_rel ((isArtinian_iff (S ⧸ M) K).mp hK_artK)
      exact (isArtinian_iff_submodule_quotient K).mpr ⟨hK_artS, hQ_art⟩
  have hArtN : IsArtinian S (S ⧸ M ^ N) := hstep N
  let e : S ≃ₗ[S] S ⧸ M ^ N := LinearEquiv.ofBijective (Ideal.Quotient.mkₐ S (M ^ N)).toLinearMap
    ⟨fun a b hab => by
      have : a - b ∈ M ^ N := Ideal.Quotient.eq.mp hab
      rw [hN] at this
      exact sub_eq_zero.mp ((Submodule.mem_bot S).mp this),
     Ideal.Quotient.mk_surjective⟩
  rw [isArtinianRing_iff]
  exact isArtinian_of_linearEquiv e.symm

private lemma krull_pit_domain {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] {x : R} (hxm : x ∈ IsLocalRing.maximalIdeal R)
    (hmin : ∀ P : Ideal R, P.IsPrime → x ∈ P → P = IsLocalRing.maximalIdeal R)
    {P : Ideal R} [P.IsPrime] (hP0 : ⊥ < P) (hPm : P < IsLocalRing.maximalIdeal R) : False := by
  set m := IsLocalRing.maximalIdeal R
  have hxP : x ∉ P := fun h => ne_of_lt hPm (hmin P inferInstance h)
  -- R / (x) is Artinian
  let q := Ideal.Quotient.mk (Ideal.span {x})
  let M : Ideal (R ⧸ Ideal.span {x}) := Ideal.map q m
  have hle_xm : Ideal.span {x} ≤ m := (Ideal.span_singleton_le_iff_mem m).mpr hxm
  haveI hM_max : M.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    let e := DoubleQuot.quotQuotEquivQuotOfLE hle_xm
    exact e.toMulEquiv.isField _ (Ideal.Quotient.field m).toIsField
  have huniq : ∀ Q : Ideal (R ⧸ Ideal.span {x}), Q.IsPrime → Q = M := by
    intro Q hQ
    have hcomap_prime : (Q.comap q).IsPrime := Ideal.IsPrime.comap q
    have hx_in : x ∈ Q.comap q := by
      change q x ∈ Q
      have : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
      rw [this]
      exact Q.zero_mem
    have hcomap_eq : Q.comap q = m := hmin (Q.comap q) hcomap_prime hx_in
    rw [← Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective Q, hcomap_eq]
  haveI hArt : IsArtinianRing (R ⧸ Ideal.span {x}) :=
    isArtinianRing_of_noetherian_unique_prime M huniq
  -- Symbolic powers of P via localization at P
  let L := Localization.AtPrime P
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  let f : R →+* L := algebraMap R L
  let symPow : ℕ → Ideal R := fun n => Ideal.comap f ((Ideal.map f P) ^ n)
  have hanti : Antitone symPow := fun i j hij =>
    Ideal.comap_mono (Ideal.pow_le_pow_right hij)
  let chain : ℕ →o (Ideal (R ⧸ Ideal.span {x}))ᵒᵈ :=
    ⟨fun n => Ideal.map q (symPow n), fun i j hij => Ideal.map_mono (hanti hij)⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
  have hstab : Ideal.map q (symPow n) = Ideal.map q (symPow (n + 1)) := hn (n + 1) (Nat.le_succ n)
  have hle_sup : symPow n ≤ symPow (n + 1) ⊔ Ideal.span {x} := by
    intro y hy
    have hqy : q y ∈ Ideal.map q (symPow (n + 1)) := by
      rw [← hstab]
      exact Ideal.mem_map_of_mem q hy
    rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective] at hqy
    obtain ⟨z, hz, hqz⟩ := hqy
    have hsub : y - z ∈ Ideal.span {x} := Ideal.Quotient.eq.mp hqz.symm
    have : y = z + (y - z) := by ring
    rw [this]
    exact Submodule.add_mem_sup hz hsub
  have hle_smul : symPow n ≤ symPow (n + 1) ⊔ Ideal.span {x} • symPow n := by
    intro y hy
    rcases Submodule.mem_sup.mp (hle_sup hy) with ⟨z, hz, w, hw, rfl⟩
    rw [Ideal.mem_span_singleton] at hw
    obtain ⟨r, rfl⟩ := hw
    have hxr_mem : x * r ∈ symPow n := by
      have : x * r = (z + x * r) - z := by ring
      rw [this]
      exact (symPow n).sub_mem hy (hanti (Nat.le_succ n) hz)
    have hr_mem : r ∈ symPow n := by
      have hunit : IsUnit (f x) := IsLocalization.map_units L (⟨x, hxP⟩ : P.primeCompl)
      obtain ⟨u, hu⟩ := hunit
      have h1 : f x * f r ∈ (Ideal.map f P) ^ n := by
        rw [← map_mul]; exact hxr_mem
      have h2 : (u⁻¹ : Lˣ) * (f x * f r) ∈ (Ideal.map f P) ^ n :=
        Ideal.mul_mem_left _ _ h1
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h2
      exact h2
    exact Submodule.add_mem_sup hz (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) hr_mem)
  -- Nakayama in R
  have hsym_le : symPow n ≤ symPow (n + 1) := by
    have hjac : Ideal.span {x} ≤ (⊥ : Ideal R).jacobson := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact hle_xm
    have hfg : (symPow n).FG := IsNoetherian.noetherian (symPow n)
    exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac hle_smul
  -- Localize at P and apply Nakayama in L
  have hloc_le : (Ideal.map f P) ^ n ≤ (Ideal.map f P) • (Ideal.map f P) ^ n := by
    have h1 : Ideal.map f (symPow n) = (Ideal.map f P) ^ n :=
      IsLocalization.map_comap P.primeCompl L ((Ideal.map f P) ^ n)
    have h2 : Ideal.map f (symPow (n + 1)) = (Ideal.map f P) ^ (n + 1) :=
      IsLocalization.map_comap P.primeCompl L ((Ideal.map f P) ^ (n + 1))
    rw [smul_eq_mul, ← pow_succ', ← h1, ← h2]
    exact Ideal.map_mono hsym_le
  have hloc_bot : (Ideal.map f P) ^ n = ⊥ := by
    have hmax_loc : Ideal.map f P = IsLocalRing.maximalIdeal L :=
      Localization.AtPrime.map_eq_maximalIdeal
    have hjac_loc : Ideal.map f P ≤ (⊥ : Ideal L).jacobson := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, hmax_loc]
    have hfg_loc : ((Ideal.map f P) ^ n).FG := IsNoetherian.noetherian _
    exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg_loc hloc_le hjac_loc
  -- Contradict domain + P ≠ ⊥
  obtain ⟨u, huP, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hP0)
  have hfu : f u ∈ Ideal.map f P := Ideal.mem_map_of_mem f huP
  have hpow : (f u) ^ n = 0 := by
    have : (f u) ^ n ∈ (Ideal.map f P) ^ n := Ideal.pow_mem_pow hfu n
    rw [hloc_bot] at this
    exact (Submodule.mem_bot L).mp this
  have hfu0 : f u = 0 := pow_eq_zero hpow
  have hf_inj : Function.Injective f :=
    IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  exact hu0 (hf_inj (hfu0.trans (map_zero f).symm))

private lemma krull_pit {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {x : R} (hxm : x ∈ IsLocalRing.maximalIdeal R)
    (hmin : ∀ P : Ideal R, P.IsPrime → x ∈ P → P = IsLocalRing.maximalIdeal R)
    {P₀ P₁ : Ideal R} [P₀.IsPrime] [P₁.IsPrime] (h01 : P₀ < P₁)
    (h1m : P₁ < IsLocalRing.maximalIdeal R) : False := by
  let q := Ideal.Quotient.mk P₀
  haveI : IsDomain (R ⧸ P₀) := Ideal.Quotient.isDomain P₀
  haveI : IsLocalRing (R ⧸ P₀) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hxP0 : x ∉ P₀ := fun h => ne_of_lt (h01.trans h1m) (hmin P₀ inferInstance h)
  have hqx0 : q x ≠ 0 := fun h => hxP0 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hle_m : P₀ ≤ IsLocalRing.maximalIdeal R := (h01.trans h1m).le
  have hm_eq : IsLocalRing.maximalIdeal (R ⧸ P₀) = Ideal.map q (IsLocalRing.maximalIdeal R) := by
    have hmax : (Ideal.map q (IsLocalRing.maximalIdeal R)).IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      let e := DoubleQuot.quotQuotEquivQuotOfLE hle_m
      exact e.toMulEquiv.isField _ (Ideal.Quotient.field (IsLocalRing.maximalIdeal R)).toIsField
    exact (IsLocalRing.eq_maximalIdeal hmax).symm
  have hqxm : q x ∈ IsLocalRing.maximalIdeal (R ⧸ P₀) := by
    rw [hm_eq]; exact Ideal.mem_map_of_mem q hxm
  have hqmin : ∀ Q : Ideal (R ⧸ P₀), Q.IsPrime → q x ∈ Q →
      Q = IsLocalRing.maximalIdeal (R ⧸ P₀) := by
    intro Q hQ hqxQ
    have hcomap : (Q.comap q).IsPrime := Ideal.IsPrime.comap q
    have hEq : Q.comap q = IsLocalRing.maximalIdeal R := hmin _ hcomap hqxQ
    rw [hm_eq, ← hEq, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  let Q₁ : Ideal (R ⧸ P₀) := Ideal.map q P₁
  haveI hQ₁_prime : Q₁.IsPrime := by
    have hker : RingHom.ker q ≤ P₁ := by
      rw [Ideal.mk_ker]; exact h01.le
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hQ₁_pos : ⊥ < Q₁ := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    obtain ⟨y, hy1, hy0⟩ := SetLike.exists_of_lt h01
    have : q y ∈ Q₁ := Ideal.mem_map_of_mem q hy1
    rw [hbot] at this
    exact hy0 (Ideal.Quotient.eq_zero_iff_mem.mp ((Submodule.mem_bot _).mp this))
  have hQ₁_lt : Q₁ < IsLocalRing.maximalIdeal (R ⧸ P₀) := by
    rw [hm_eq]
    refine lt_of_le_of_ne (Ideal.map_mono h1m.le) fun heq => ?_
    obtain ⟨y, hym, hy1⟩ := SetLike.exists_of_lt h1m
    have hqy : q y ∈ Ideal.map q P₁ := by
      change q y ∈ Q₁; rw [heq]; exact Ideal.mem_map_of_mem q hym
    rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective] at hqy
    obtain ⟨z, hz1, hqz⟩ := hqy
    have hsub : y - z ∈ P₀ := Ideal.Quotient.eq.mp hqz.symm
    have : y = z + (y - z) := by ring
    rw [this] at hy1
    exact hy1 (P₁.add_mem hz1 (h01.le hsub))
  exact krull_pit_domain hqxm hqmin hQ₁_pos hQ₁_lt

private lemma no_chain_len_three_of_two_gen {B : Type*} [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [IsDomain B] {a b : B}
    (ha : a ∈ IsLocalRing.maximalIdeal B) (hb : b ∈ IsLocalRing.maximalIdeal B)
    (hmin : ∀ Q : Ideal B, Q.IsPrime → a ∈ Q → b ∈ Q → Q = IsLocalRing.maximalIdeal B)
    {P₁ P₂ : Ideal B} [P₁.IsPrime] [P₂.IsPrime]
    (h01 : ⊥ < P₁) (h12 : P₁ < P₂) (h2m : P₂ < IsLocalRing.maximalIdeal B)
    (hsat : ∀ Q : Ideal B, Q.IsPrime → P₂ < Q → Q ≤ IsLocalRing.maximalIdeal B →
      Q = IsLocalRing.maximalIdeal B) : False := by
  set m := IsLocalRing.maximalIdeal B
  -- WLOG a ∉ P₂ (since not both a and b are in P₂)
  suffices aux : ∀ (x y : B), x ∈ m → y ∈ m →
      (∀ Q : Ideal B, Q.IsPrime → x ∈ Q → y ∈ Q → Q = m) → x ∉ P₂ → False by
    by_cases haP : a ∈ P₂
    · have hbP : b ∉ P₂ := fun hbP => ne_of_lt h2m (hmin P₂ inferInstance haP hbP)
      exact aux b a hb ha (fun Q hQ h1 h2 => hmin Q hQ h2 h1) hbP
    · exact aux a b ha hb hmin haP
  intro x y hxm hym hxy hxP2
  -- Every prime containing P₂ ⊔ (x) equals m, so y ∈ radical (P₂ ⊔ (x))
  have hy_rad : y ∈ (P₂ ⊔ Ideal.span {x}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine Ideal.mem_sInf.mpr fun Q ⟨hle, hQ⟩ => ?_
    have hP2Q : P₂ ≤ Q := le_sup_left.trans hle
    have hxQ : x ∈ Q := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
    have hP2_lt_Q : P₂ < Q := lt_of_le_of_ne hP2Q fun h => hxP2 (h ▸ hxQ)
    have hQm : Q ≤ m := IsLocalRing.le_maximalIdeal hQ.ne_top
    rw [hsat Q hQ hP2_lt_Q hQm]
    exact hym
  obtain ⟨k, hk⟩ := hy_rad
  rcases Submodule.mem_sup.mp hk with ⟨c, hcP2, w, hw, hcw⟩
  rw [Ideal.mem_span_singleton] at hw
  obtain ⟨r, rfl⟩ := hw
  -- Every prime containing c and x contains y^k, hence y, hence equals m
  have hcx_min : ∀ Q : Ideal B, Q.IsPrime → c ∈ Q → x ∈ Q → Q = m := by
    intro Q hQ hcQ hxQ
    have hykQ : y ^ k ∈ Q := hcw ▸ Q.add_mem hcQ (Q.mul_mem_right r hxQ)
    have hyQ : y ∈ Q := hQ.mem_of_pow_mem k hykQ
    exact hxy Q hQ hxQ hyQ
  -- First, show no prime Q < P₂ contains c, by applying krull_pit to B / (c)
  have hc_min_P2 : ∀ Q : Ideal B, Q.IsPrime → c ∈ Q → Q ≤ P₂ → Q = P₂ := by
    intro Q hQ hcQ hQP2
    by_contra hne
    have hQ_lt_P2 : Q < P₂ := lt_of_le_of_ne hQP2 hne
    let q := Ideal.Quotient.mk (Ideal.span {c})
    have hle_cm : Ideal.span {c} ≤ m :=
      (Ideal.span_singleton_le_iff_mem m).mpr (h2m.le hcP2)
    have hne_top : Ideal.span {c} ≠ ⊤ := fun h =>
      (IsLocalRing.maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ hle_cm))
    haveI : Nontrivial (B ⧸ Ideal.span {c}) := Ideal.Quotient.nontrivial hne_top
    haveI : IsLocalRing (B ⧸ Ideal.span {c}) :=
      IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    have hm_eq : IsLocalRing.maximalIdeal (B ⧸ Ideal.span {c}) = Ideal.map q m := by
      have hmax : (Ideal.map q m).IsMaximal := by
        rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        let e := DoubleQuot.quotQuotEquivQuotOfLE hle_cm
        exact e.toMulEquiv.isField _ (Ideal.Quotient.field m).toIsField
      exact (IsLocalRing.eq_maximalIdeal hmax).symm
    have hqx_m : q x ∈ IsLocalRing.maximalIdeal (B ⧸ Ideal.span {c}) := by
      rw [hm_eq]; exact Ideal.mem_map_of_mem q hxm
    have hqx_min : ∀ R' : Ideal (B ⧸ Ideal.span {c}), R'.IsPrime → q x ∈ R' →
        R' = IsLocalRing.maximalIdeal (B ⧸ Ideal.span {c}) := by
      intro R' hR' hqxR'
      have hcomap_prime : (R'.comap q).IsPrime := Ideal.IsPrime.comap q
      have hc_in : c ∈ R'.comap q := by
        change q c ∈ R'
        have : q c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c)
        rw [this]; exact R'.zero_mem
      have hEq : R'.comap q = m := hcx_min _ hcomap_prime hc_in hqxR'
      rw [hm_eq, ← hEq, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
    haveI hQ'_prime : (Ideal.map q Q).IsPrime := by
      refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
      rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem Q).mpr hcQ
    haveI hP2'_prime : (Ideal.map q P₂).IsPrime := by
      refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
      rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem P₂).mpr hcP2
    have hlt1 : Ideal.map q Q < Ideal.map q P₂ := by
      refine lt_of_le_of_ne (Ideal.map_mono hQ_lt_P2.le) fun heq => ?_
      obtain ⟨z, hzP2, hzQ⟩ := SetLike.exists_of_lt hQ_lt_P2
      have hqz : q z ∈ Ideal.map q Q := heq.symm ▸ Ideal.mem_map_of_mem q hzP2
      rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective] at hqz
      obtain ⟨w, hwQ, hqw⟩ := hqz
      have hsub : z - w ∈ Ideal.span {c} := Ideal.Quotient.eq.mp hqw.symm
      have hsubQ : z - w ∈ Q := ((Ideal.span_singleton_le_iff_mem Q).mpr hcQ) hsub
      have : z = w + (z - w) := by ring
      rw [this] at hzQ
      exact hzQ (Q.add_mem hwQ hsubQ)
    have hlt2 : Ideal.map q P₂ < IsLocalRing.maximalIdeal (B ⧸ Ideal.span {c}) := by
      rw [hm_eq]
      refine lt_of_le_of_ne (Ideal.map_mono h2m.le) fun heq => ?_
      obtain ⟨z, hzm, hzP2⟩ := SetLike.exists_of_lt h2m
      have hqz : q z ∈ Ideal.map q P₂ := heq ▸ Ideal.mem_map_of_mem q hzm
      rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective] at hqz
      obtain ⟨w, hwP2, hqw⟩ := hqz
      have hsub : z - w ∈ Ideal.span {c} := Ideal.Quotient.eq.mp hqw.symm
      have hsubP2 : z - w ∈ P₂ := ((Ideal.span_singleton_le_iff_mem P₂).mpr hcP2) hsub
      have : z = w + (z - w) := by ring
      rw [this] at hzP2
      exact hzP2 (P₂.add_mem hwP2 hsubP2)
    exact krull_pit hqx_m hqx_min hlt1 hlt2
  -- Second, apply krull_pit to Localization.AtPrime P₂ with element algebraMap c
  let L := Localization.AtPrime P₂
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing P₂.primeCompl L inferInstance
  let f : B →+* L := algebraMap B L
  have hmap_max : Ideal.map f P₂ = IsLocalRing.maximalIdeal L :=
    Localization.AtPrime.map_eq_maximalIdeal
  have hfc_m : f c ∈ IsLocalRing.maximalIdeal L := by
    rw [← hmap_max]
    exact Ideal.mem_map_of_mem f hcP2
  have hfc_min : ∀ Q : Ideal L, Q.IsPrime → f c ∈ Q → Q = IsLocalRing.maximalIdeal L := by
    intro Q hQ hfcQ
    let iso := IsLocalization.AtPrime.orderIsoOfPrime L P₂
    have hcomap_mem := (iso ⟨Q, hQ⟩).2
    have hcomap_eq : Q.comap f = P₂ := hc_min_P2 (Q.comap f) hcomap_mem.1 hfcQ hcomap_mem.2
    rw [← hmap_max]
    calc Q = Ideal.map f (Q.comap f) := (IsLocalization.map_comap P₂.primeCompl L Q).symm
      _ = Ideal.map f P₂ := congrArg (Ideal.map f) hcomap_eq
  let iso := IsLocalization.AtPrime.orderIsoOfPrime L P₂
  let Q0 := (iso.symm ⟨⊥, Ideal.bot_prime, bot_le⟩).1
  let Q1 := (iso.symm ⟨P₁, inferInstance, h12.le⟩).1
  let Q2 := (iso.symm ⟨P₂, inferInstance, le_refl P₂⟩).1
  haveI hQ0_prime : Q0.IsPrime := (iso.symm ⟨⊥, Ideal.bot_prime, bot_le⟩).2
  haveI hQ1_prime : Q1.IsPrime := (iso.symm ⟨P₁, inferInstance, h12.le⟩).2
  have hQ01 : Q0 < Q1 := iso.symm.strictMono (show (⟨⊥, Ideal.bot_prime, bot_le⟩ :
      {p : Ideal B // p.IsPrime ∧ p ≤ P₂}) < ⟨P₁, inferInstance, h12.le⟩ from h01)
  have hQ12 : Q1 < Q2 := iso.symm.strictMono (show (⟨P₁, inferInstance, h12.le⟩ :
      {p : Ideal B // p.IsPrime ∧ p ≤ P₂}) < ⟨P₂, inferInstance, le_refl P₂⟩ from h12)
  have hQ2_eq : Q2 = IsLocalRing.maximalIdeal L := by
    have hcomap : Q2.comap f = P₂ := congrArg Subtype.val (iso.apply_symm_apply ⟨P₂, inferInstance, le_refl P₂⟩)
    rw [← hmap_max]
    calc Q2 = Ideal.map f (Q2.comap f) := (IsLocalization.map_comap P₂.primeCompl L Q2).symm
      _ = Ideal.map f P₂ := congrArg (Ideal.map f) hcomap
  rw [hQ2_eq] at hQ12
  exact krull_pit hfc_m hfc_min hQ01 hQ12

private lemma height_one_prime_isPrincipal_of_ufd {A : Type*} [CommRing A] [IsDomain A]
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

private lemma pair_sublist_toList {α : Type*} [Preorder α] (l : LTSeries α) (hl : 1 ≤ l.length) :
    [l.head, l.last] <+ l.toList := by
  have h1 : l.toList = l.head :: List.ofFn (fun i : Fin l.length => l i.succ) := by
    rw [RelSeries.toList, List.ofFn_succ]
    rfl
  rw [h1]
  refine List.Sublist.cons₂ l.head (List.singleton_sublist.mpr ?_)
  rw [List.mem_ofFn]
  refine ⟨⟨l.length - 1, by omega⟩, ?_⟩
  change l ⟨(l.length - 1) + 1, _⟩ = l (Fin.last l.length)
  congr 1
  exact Fin.ext (by dsimp; omega)

private lemma toList_of_length_two {α : Type*} [Preorder α] (l : LTSeries α) (hl : l.length = 2) :
    l.toList = [l.head, l ⟨1, by omega⟩, l.last] := by
  apply List.ext_getElem
  · simp [RelSeries.length_toList, hl]
  · intro i hi1 hi2
    have hi : i < 3 := by simpa using hi2
    interval_cases i
    · simp [RelSeries.toList, RelSeries.head]
    · simp [RelSeries.toList]
    · simp [RelSeries.toList, RelSeries.last]
      congr 1
      exact Fin.ext (by simp [hl])

/--
Let $A$ be a Noetherian UFD of dimension $d \leq 3$. Prove that $A$ is catenary.
-/
theorem IsCatenary.of_noetherian_ufd_of_dim_le_three {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [UniqueFactorizationMonoid A] (h : ringKrullDim A ≤ 3) : IsCatenary A := by
  classical
  intro p q hpq
  -- Helper: any LTSeries in PrimeSpectrum A has length ≤ 3
  have hlen_le3 : ∀ l : LTSeries (PrimeSpectrum A), l.length ≤ 3 := by
    intro l
    have h1 : (l.length : WithBot ℕ∞) ≤ ringKrullDim A := Order.LTSeries.length_le_krullDim l
    have h2 : (l.length : WithBot ℕ∞) ≤ (3 : ℕ) := h1.trans h
    exact_mod_cast h2
  -- Key claim: any two maximal chains from p to q have the same length
  have huniq_len : ∀ (l₁ l₂ : LTSeries (PrimeSpectrum A)),
      l₁.head = p → l₁.last = q →
      (∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l₁.toList <+ l'.toList → l' = l₁) →
      l₂.head = p → l₂.last = q →
      (∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l₂.toList <+ l'.toList → l' = l₂) →
      l₁.toList.length = l₂.toList.length := by
    -- Helper: impossible to have maximal l₁ of length 2 and l₂ of length 3
    have h23 : ∀ (l₁ l₂ : LTSeries (PrimeSpectrum A)),
        l₁.head = p → l₁.last = q →
        (∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l₁.toList <+ l'.toList → l' = l₁) →
        l₂.head = p → l₂.last = q →
        l₁.length = 2 → l₂.length = 3 → False := by
      intro l₁ l₂ hl₁0 hl₁1 hm₁ hl₂0 hl₂1 h1len h2len
      -- Show p = ⊥ (otherwise prepend ⊥ to l₂ to get length 4 > 3)
      let pBot : PrimeSpectrum A := ⟨⊥, Ideal.bot_prime⟩
      have hp_eq_bot : p = pBot := by
        by_contra hne
        have hlt : pBot < p := lt_of_le_of_ne bot_le (Ne.symm hne)
        let l3 : LTSeries (PrimeSpectrum A) :=
          ⟨4, ![pBot, l₂ ⟨0, by omega⟩, l₂ ⟨1, by omega⟩, l₂ ⟨2, by omega⟩, l₂ ⟨3, by omega⟩],
           fun i => by
             fin_cases i
             · exact hlt.trans_eq hl₂0.symm
             · exact l₂.strictMono (Fin.mk_lt_mk.mpr (by omega))
             · exact l₂.strictMono (Fin.mk_lt_mk.mpr (by omega))
             · exact l₂.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
        have := hlen_le3 l3
        simp [l3] at this
      -- Extract the elements of l₁ and l₂
      let q₁ := l₁ ⟨1, by omega⟩
      have h0q1 : pBot < q₁ := by
        rw [← hp_eq_bot, ← hl₁0]
        exact l₁.strictMono (show (0 : Fin (l₁.length + 1)) < ⟨1, by omega⟩ by
          simp [Fin.lt_def])
      have hq1q : q₁ < q := by
        rw [← hl₁1]
        exact l₁.strictMono (show (⟨1, by omega⟩ : Fin (l₁.length + 1)) < Fin.last l₁.length by
          simp [Fin.lt_def, h1len])
      have hl₁_list : l₁.toList = [pBot, q₁, q] := by
        rw [toList_of_length_two l₁ h1len, hl₁0, hl₁1, hp_eq_bot]
      -- No prime strictly between ⊥ and q₁
      have hq1_min : ∀ r : Ideal A, r.IsPrime → ⊥ < r → r ≤ q₁.asIdeal → r = q₁.asIdeal := by
        intro r hr h0r hrq1
        by_contra hne
        have hr_lt : (⟨r, hr⟩ : PrimeSpectrum A) < q₁ :=
          lt_of_le_of_ne hrq1 (fun h => hne (congrArg PrimeSpectrum.asIdeal h))
        have h0_lt : pBot < ⟨r, hr⟩ := h0r
        let l' : LTSeries (PrimeSpectrum A) :=
          ⟨3, ![pBot, ⟨r, hr⟩, q₁, q], fun i => by
            fin_cases i
            · exact h0_lt
            · exact hr_lt
            · exact hq1q⟩
        have hl'_list : l'.toList = [pBot, ⟨r, hr⟩, q₁, q] := by
          simp [l', RelSeries.toList, List.ofFn_succ]
        have hsub : l₁.toList <+ l'.toList := by
          rw [hl₁_list, hl'_list]
          exact List.Sublist.cons₂ pBot (List.Sublist.cons ⟨r, hr⟩ (List.Sublist.refl [q₁, q]))
        have heq := hm₁ l' hp_eq_bot.symm (show l'.last = q from rfl) hsub
        have : l'.length = l₁.length := congrArg RelSeries.length heq
        simp [l', h1len] at this
      -- No prime strictly between q₁ and q
      have hq1_sat : ∀ r : Ideal A, r.IsPrime → q₁.asIdeal < r → r ≤ q.asIdeal → r = q.asIdeal := by
        intro r hr hq1r hrq
        by_contra hne
        have hr_lt : (⟨r, hr⟩ : PrimeSpectrum A) < q :=
          lt_of_le_of_ne hrq (fun h => hne (congrArg PrimeSpectrum.asIdeal h))
        have hq1_lt : q₁ < ⟨r, hr⟩ := hq1r
        let l' : LTSeries (PrimeSpectrum A) :=
          ⟨3, ![pBot, q₁, ⟨r, hr⟩, q], fun i => by
            fin_cases i
            · exact h0q1
            · exact hq1_lt
            · exact hr_lt⟩
        have hl'_list : l'.toList = [pBot, q₁, ⟨r, hr⟩, q] := by
          simp [l', RelSeries.toList, List.ofFn_succ]
        have hsub : l₁.toList <+ l'.toList := by
          rw [hl₁_list, hl'_list]
          exact List.Sublist.cons₂ pBot (List.Sublist.cons₂ q₁ (List.Sublist.cons ⟨r, hr⟩ (List.Sublist.refl [q])))
        have heq := hm₁ l' hp_eq_bot.symm (show l'.last = q from rfl) hsub
        have : l'.length = l₁.length := congrArg RelSeries.length heq
        simp [l', h1len] at this
      -- Since A is a UFD, q₁ = Ideal.span {a}
      obtain ⟨a, ha_eq⟩ := height_one_prime_isPrincipal_of_ufd (q₁ := q₁.asIdeal) h0q1 hq1_min
      -- Pick b ∈ q \ q₁
      obtain ⟨b, hbq, hbq1⟩ := SetLike.exists_of_lt hq1q
      -- Localize at q
      let B := Localization.AtPrime q.asIdeal
      haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing q.asIdeal.primeCompl B inferInstance
      let f : A →+* B := algebraMap A B
      let iso := IsLocalization.AtPrime.orderIsoOfPrime B q.asIdeal
      have hmap_max : Ideal.map f q.asIdeal = IsLocalRing.maximalIdeal B :=
        Localization.AtPrime.map_eq_maximalIdeal
      have haq : a ∈ q.asIdeal := hq1q.le (ha_eq ▸ Ideal.mem_span_singleton_self a)
      have hfa_m : f a ∈ IsLocalRing.maximalIdeal B := by
        rw [← hmap_max]
        exact Ideal.mem_map_of_mem f haq
      have hfb_m : f b ∈ IsLocalRing.maximalIdeal B := by
        rw [← hmap_max]
        exact Ideal.mem_map_of_mem f hbq
      have hfab_min : ∀ Q : Ideal B, Q.IsPrime → f a ∈ Q → f b ∈ Q →
          Q = IsLocalRing.maximalIdeal B := by
        intro Q hQ hfaQ hfbQ
        have hcom := (iso ⟨Q, hQ⟩).2
        have hq1_le : q₁.asIdeal ≤ Q.comap f := by
          rw [ha_eq, Ideal.span_singleton_le_iff_mem]; exact hfaQ
        have hq1_lt : q₁.asIdeal < Q.comap f :=
          lt_of_le_of_ne hq1_le fun h => hbq1 (h ▸ hfbQ)
        have hEq : Q.comap f = q.asIdeal := hq1_sat (Q.comap f) hcom.1 hq1_lt hcom.2
        rw [← hmap_max]
        calc Q = Ideal.map f (Q.comap f) := (IsLocalization.map_comap q.asIdeal.primeCompl B Q).symm
          _ = Ideal.map f q.asIdeal := congrArg (Ideal.map f) hEq
      -- Transport l₂ to B: ⊥ < P₁ < P₂ < m_B
      let p₁ := l₂ ⟨1, by omega⟩
      let p₂ := l₂ ⟨2, by omega⟩
      have h0p1 : pBot < p₁ := by
        rw [← hp_eq_bot, ← hl₂0]
        exact l₂.strictMono (show (0 : Fin (l₂.length + 1)) < ⟨1, by omega⟩ by
          simp [Fin.lt_def])
      have hp1p2 : p₁ < p₂ :=
        l₂.strictMono (Fin.mk_lt_mk.mpr (by decide))
      have hp2q : p₂ < q := by
        rw [← hl₂1]
        exact l₂.strictMono (show (⟨2, by omega⟩ : Fin (l₂.length + 1)) < Fin.last l₂.length by
          simp [Fin.lt_def, h2len])
      let P₁ := (iso.symm ⟨p₁.asIdeal, p₁.isPrime, (hp1p2.trans hp2q).le⟩).1
      let P₂ := (iso.symm ⟨p₂.asIdeal, p₂.isPrime, hp2q.le⟩).1
      let Pm := (iso.symm ⟨q.asIdeal, q.isPrime, le_refl _⟩).1
      let P0 := (iso.symm ⟨⊥, Ideal.bot_prime, bot_le⟩).1
      haveI hP1_prime : P₁.IsPrime := (iso.symm ⟨p₁.asIdeal, p₁.isPrime, (hp1p2.trans hp2q).le⟩).2
      haveI hP2_prime : P₂.IsPrime := (iso.symm ⟨p₂.asIdeal, p₂.isPrime, hp2q.le⟩).2
      have hP0_lt_P1 : P0 < P₁ := iso.symm.strictMono (show (⟨⊥, Ideal.bot_prime, bot_le⟩ :
          {r : Ideal A // r.IsPrime ∧ r ≤ q.asIdeal}) < ⟨p₁.asIdeal, p₁.isPrime, (hp1p2.trans hp2q).le⟩ from h0p1)
      have hP1_lt_P2 : P₁ < P₂ := iso.symm.strictMono (show (⟨p₁.asIdeal, p₁.isPrime, (hp1p2.trans hp2q).le⟩ :
          {r : Ideal A // r.IsPrime ∧ r ≤ q.asIdeal}) < ⟨p₂.asIdeal, p₂.isPrime, hp2q.le⟩ from hp1p2)
      have hP2_lt_Pm : P₂ < Pm := iso.symm.strictMono (show (⟨p₂.asIdeal, p₂.isPrime, hp2q.le⟩ :
          {r : Ideal A // r.IsPrime ∧ r ≤ q.asIdeal}) < ⟨q.asIdeal, q.isPrime, le_refl _⟩ from hp2q)
      have hPm_eq : Pm = IsLocalRing.maximalIdeal B := by
        have hcom : Pm.comap f = q.asIdeal :=
          congrArg Subtype.val (iso.apply_symm_apply ⟨q.asIdeal, q.isPrime, le_refl _⟩)
        rw [← hmap_max]
        calc Pm = Ideal.map f (Pm.comap f) := (IsLocalization.map_comap q.asIdeal.primeCompl B Pm).symm
          _ = Ideal.map f q.asIdeal := congrArg (Ideal.map f) hcom
      rw [hPm_eq] at hP2_lt_Pm
      have h0_lt_P1 : (⊥ : Ideal B) < P₁ := lt_of_le_of_lt bot_le hP0_lt_P1
      -- P₂ < m_B is saturated because ringKrullDim A ≤ 3
      have hP2_sat : ∀ Q : Ideal B, Q.IsPrime → P₂ < Q → Q ≤ IsLocalRing.maximalIdeal B →
          Q = IsLocalRing.maximalIdeal B := by
        intro Q hQ hP2Q hQm
        by_contra hne
        have hQ_lt : Q < IsLocalRing.maximalIdeal B := lt_of_le_of_ne hQm hne
        have hQ_lt' : Q < Pm := hPm_eq.symm ▸ hQ_lt
        let r : PrimeSpectrum A := ⟨Q.comap f, (iso ⟨Q, hQ⟩).2.1⟩
        have hp2_lt_r : p₂ < r := by
          have := iso.strictMono (show (⟨P₂, hP2_prime⟩ : {J : Ideal B // J.IsPrime}) < ⟨Q, hQ⟩ from hP2Q)
          simpa [P₂, iso] using this
        have hr_lt_q : r < q := by
          have := iso.strictMono (show (⟨Q, hQ⟩ : {J : Ideal B // J.IsPrime}) < ⟨Pm, (iso.symm ⟨q.asIdeal, q.isPrime, le_refl _⟩).2⟩ from hQ_lt')
          simpa [Pm, iso] using this
        let l4 : LTSeries (PrimeSpectrum A) :=
          ⟨4, ![pBot, p₁, p₂, r, q], fun i => by
            fin_cases i
            · exact h0p1
            · exact hp1p2
            · exact hp2_lt_r
            · exact hr_lt_q⟩
        have := hlen_le3 l4
        simp [l4] at this
      exact no_chain_len_three_of_two_gen hfa_m hfb_m hfab_min h0_lt_P1 hP1_lt_P2 hP2_lt_Pm hP2_sat
    -- Now case split on l₁.length and l₂.length (both ≤ 3)
    intro l₁ l₂ hl₁0 hl₁1 hm₁ hl₂0 hl₂1 hm₂
    rw [RelSeries.length_toList, RelSeries.length_toList]
    congr 1
    have h1 := hlen_le3 l₁
    have h2 := hlen_le3 l₂
    -- If either has length 0, then p = q, so the other also has length 0
    have hlen0 : ∀ l : LTSeries (PrimeSpectrum A), l.head = p → l.last = q → (l.length = 0 ↔ p = q) := by
      intro l h0 h1
      constructor
      · intro hl0
        have : l.head = l.last := congrArg l.toFun (Fin.ext (by simp [hl0]))
        rw [← h0, ← h1, this]
      · intro hpq'
        by_contra hne
        have hlt : l.head < l.last := l.strictMono (show (0 : Fin (l.length + 1)) < Fin.last l.length by
          simp [Fin.lt_def]; omega)
        rw [h0, h1, hpq'] at hlt
        exact lt_irrefl q hlt
    -- If l is maximal of length 1, no chain from p to q can have length ≥ 2
    have hlen1 : ∀ (l l' : LTSeries (PrimeSpectrum A)),
        l.head = p → l.last = q →
        (∀ l'' : LTSeries (PrimeSpectrum A), l''.head = p → l''.last = q → l.toList <+ l''.toList → l'' = l) →
        l'.head = p → l'.last = q → l.length = 1 → l'.length ≥ 2 → False := by
      intro l l' hl0 hl1 hm hl'0 hl'1 hlen hlen'
      have htoList : l.toList = [p, q] := by
        apply List.ext_getElem
        · simp [RelSeries.length_toList, hlen]
        · intro i hi1 hi2
          have hi : i < 2 := by simpa using hi2
          interval_cases i
          · rw [← hl0]; simp [RelSeries.toList, RelSeries.head]
          · rw [← hl1]; simp [RelSeries.toList, RelSeries.last]
            congr 1
            exact Fin.ext (by simp [hlen])
      have hsub : l.toList <+ l'.toList := by
        rw [htoList, ← hl'0, ← hl'1]
        exact pair_sublist_toList l' (by omega)
      have heq := hm l' hl'0 hl'1 hsub
      have : l'.length = l.length := congrArg RelSeries.length heq
      omega
    by_cases hpq' : p = q
    · rw [(hlen0 l₁ hl₁0 hl₁1).mpr hpq', (hlen0 l₂ hl₂0 hl₂1).mpr hpq']
    · have h1pos : 1 ≤ l₁.length := by
        have := (hlen0 l₁ hl₁0 hl₁1).not.mpr hpq'; omega
      have h2pos : 1 ≤ l₂.length := by
        have := (hlen0 l₂ hl₂0 hl₂1).not.mpr hpq'; omega
      interval_cases h1v : l₁.length <;> interval_cases h2v : l₂.length
      · rfl
      · exact False.elim (hlen1 l₁ l₂ hl₁0 hl₁1 hm₁ hl₂0 hl₂1 h1v (by omega))
      · exact False.elim (hlen1 l₁ l₂ hl₁0 hl₁1 hm₁ hl₂0 hl₂1 h1v (by omega))
      · exact False.elim (hlen1 l₂ l₁ hl₂0 hl₂1 hm₂ hl₁0 hl₁1 h2v (by omega))
      · rfl
      · exact False.elim (h23 l₁ l₂ hl₁0 hl₁1 hm₁ hl₂0 hl₂1 h1v h2v)
      · exact False.elim (hlen1 l₂ l₁ hl₂0 hl₂1 hm₂ hl₁0 hl₁1 h2v (by omega))
      · exact False.elim (h23 l₂ l₁ hl₂0 hl₂1 hm₂ hl₁0 hl₁1 h2v h1v)
      · rfl
  -- Now existentially quantify n: if there exists a maximal chain l₀, use l₀.toList.length; else 0
  by_cases hex : ∃ l₀ : LTSeries (PrimeSpectrum A), l₀.head = p ∧ l₀.last = q ∧
      ∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l₀.toList <+ l'.toList → l' = l₀
  · obtain ⟨l₀, hl₀0, hl₀1, hm₀⟩ := hex
    exact ⟨l₀.toList.length, fun l hl0 hl1 hm => huniq_len l l₀ hl0 hl1 hm hl₀0 hl₀1 hm₀⟩
  · refine ⟨0, fun l hl0 hl1 hm => False.elim (hex ⟨l, hl0, hl1, hm⟩)⟩
