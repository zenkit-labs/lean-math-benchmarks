import Mathlib

private lemma isArtinianRing_of_isNoetherianRing_of_unique_prime
    (A : Type*) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (huniq : ∀ P : Ideal A, P.IsPrime → P = IsLocalRing.maximalIdeal A) :
    IsArtinianRing A := by
  classical
  let m : Ideal A := IsLocalRing.maximalIdeal A
  have hm_max : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
  have hm_rad : m ≤ (⊥ : Ideal A).radical := by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨_, hP⟩ => (huniq P hP).ge
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hm_rad (IsNoetherian.noetherian m)
  haveI hArt_m : IsArtinian A (A ⧸ m) := by
    haveI : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial hm_max.ne_top
    have hbot_or_top : ∀ S : Submodule A (A ⧸ m), S = ⊥ ∨ S = ⊤ := by
      intro S
      let I : Ideal A := S.comap (Submodule.mkQ m)
      have hmI : m ≤ I := by
        intro x hx
        change Submodule.mkQ m x ∈ S
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero m).mpr hx]
        exact S.zero_mem
      have hmap : Submodule.map (Submodule.mkQ m) I = S :=
        Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
      by_cases hItop : I = ⊤
      · right
        rw [← hmap, hItop, Submodule.map_top, Submodule.range_mkQ]
      · left
        have hIm : m = I := hm_max.eq_of_le hItop hmI
        rw [← hmap, ← hIm, eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hx
    haveI hfin : Finite (Submodule A (A ⧸ m)) := by
      refine Finite.of_injective (fun S : Submodule A (A ⧸ m) => (S = ⊥ : Prop)) ?_
      intro S1 S2 h12
      rcases hbot_or_top S1 with rfl | rfl <;> rcases hbot_or_top S2 with rfl | rfl
      · rfl
      · exfalso
        have hbt : (⊥ : Submodule A (A ⧸ m)) ≠ ⊤ := bot_ne_top
        exact hbt (of_eq_true (h12.symm.trans (eq_true rfl))).symm
      · exfalso
        have hbt : (⊥ : Submodule A (A ⧸ m)) ≠ ⊤ := bot_ne_top
        exact hbt (of_eq_true (h12.trans (eq_true rfl))).symm
      · rfl
    exact ⟨Finite.wellFounded_of_trans_of_irrefl _⟩
  have hInd : ∀ n : ℕ, ∀ J : Ideal A, m ^ n ≤ J → IsArtinian A (A ⧸ J) := by
    intro n
    induction n with
    | zero =>
        intro J hJ
        have hJtop : J = ⊤ := top_le_iff.mp (by simpa using hJ)
        haveI : Subsingleton (A ⧸ J) := ⟨fun a b => by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J a
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J b
          rw [Submodule.Quotient.eq, hJtop]
          trivial⟩
        haveI : Subsingleton (Submodule A (A ⧸ J)) := inferInstance
        exact ⟨Finite.wellFounded_of_trans_of_irrefl _⟩
    | succ n ih =>
        intro J hJ
        let S : Submodule A (A ⧸ J) := Submodule.map (Submodule.mkQ J) (m ^ n)
        have hArtQ : IsArtinian A ((A ⧸ J) ⧸ S) := by
          haveI : IsArtinian A (A ⧸ (J ⊔ m ^ n)) := ih (J ⊔ m ^ n) le_sup_right
          let g : A ⧸ (J ⊔ m ^ n) →ₗ[A] (A ⧸ J) ⧸ S :=
            Submodule.liftQ (J ⊔ m ^ n) ((Submodule.mkQ S).comp (Submodule.mkQ J)) (by
              rw [sup_le_iff]
              constructor
              · intro x hx
                change Submodule.mkQ S (Submodule.mkQ J x) = 0
                rw [Submodule.mkQ_apply, Submodule.mkQ_apply,
                  (Submodule.Quotient.mk_eq_zero J).mpr hx]
                rfl
              · intro x hx
                change Submodule.mkQ S (Submodule.mkQ J x) = 0
                rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
                exact ⟨x, hx, rfl⟩)
          have hg : Function.Surjective g := by
            intro y
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective S y
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J z
            exact ⟨Submodule.mkQ (J ⊔ m ^ n) x, rfl⟩
          exact isArtinian_of_surjective _ g hg
        have hArtS : IsArtinian A S := by
          obtain ⟨s, hs⟩ := IsNoetherian.noetherian (m ^ n)
          have hmem_s : ∀ a : s, (a : A) ∈ m ^ n := fun a => by
            rw [← hs]
            exact Submodule.subset_span a.2
          let φ : s → (A ⧸ m →ₗ[A] A ⧸ J) := fun a =>
            Submodule.liftQ m ((Submodule.mkQ J).comp (LinearMap.mulLeft A (a : A))) (by
              intro r hr
              change Submodule.mkQ J ((a : A) * r) = 0
              rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mul_comm]
              apply hJ
              rw [pow_succ']
              exact Ideal.mul_mem_mul hr (hmem_s a))
          let Φ : (s → (A ⧸ m)) →ₗ[A] A ⧸ J :=
            ∑ a : s, (φ a).comp (LinearMap.proj a)
          have hrange : LinearMap.range Φ = S := by
            apply le_antisymm
            · rintro _ ⟨g, rfl⟩
              simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
              refine S.sum_mem fun a _ => ?_
              obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective m (g a)
              rw [← hr]
              change Submodule.mkQ J ((a : A) * r) ∈ S
              exact ⟨(a : A) * r, Ideal.mul_mem_right r (m ^ n) (hmem_s a), rfl⟩
            · rintro _ ⟨x, hx, rfl⟩
              rw [← hs] at hx
              obtain ⟨f, hfx⟩ := mem_span_finset.mp hx
              refine ⟨fun a => Submodule.mkQ m (f (a : A)), ?_⟩
              simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
              have hterm : ∀ a : s, φ a (Submodule.mkQ m (f (a : A))) =
                  Submodule.mkQ J (f (a : A) • (a : A)) := by
                intro a
                change Submodule.mkQ J ((a : A) * f (a : A)) = Submodule.mkQ J (f (a : A) * (a : A))
                rw [mul_comm]
              simp_rw [hterm, ← map_sum]
              rw [Finset.sum_coe_sort s (fun i => f i • i), hfx]
          haveI : IsArtinian A (s → (A ⧸ m)) := isArtinian_pi'
          have hArtRange : IsArtinian A (LinearMap.range Φ) :=
            isArtinian_of_surjective _ Φ.rangeRestrict Φ.surjective_rangeRestrict
          rw [hrange] at hArtRange
          exact hArtRange
        exact (isArtinian_iff_submodule_quotient S).mpr ⟨hArtS, hArtQ⟩
  haveI : IsArtinian A (A ⧸ (⊥ : Ideal A)) := hInd k ⊥ hk
  exact isArtinian_of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl)

private lemma krull_pit_local_domain
    (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    (y : A) (hym : y ∈ IsLocalRing.maximalIdeal A)
    (hmin : ∀ Q : Ideal A, Q.IsPrime → y ∈ Q → Q = IsLocalRing.maximalIdeal A)
    (P : Ideal A) (hP : P.IsPrime) (hP_lt : P < IsLocalRing.maximalIdeal A) :
    P = ⊥ := by
  classical
  let m : Ideal A := IsLocalRing.maximalIdeal A
  let I : Ideal A := Ideal.span {y}
  let B := A ⧸ I
  have hI_le_m : I ≤ m := (Ideal.span_singleton_le_iff_mem m).mpr hym
  have hI_ne_top : I ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hI_le_m
  haveI : Nontrivial B := Ideal.Quotient.nontrivial hI_ne_top
  haveI : IsLocalRing B := ⟨fun {a b} hab => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 : x + y - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_one, hab, sub_self]
    have hunit : IsUnit (x + y) := by
      apply IsLocalRing.not_mem_maximalIdeal.mp
      intro hxy
      have h1m : (1 : A) ∈ m := by
        have := m.sub_mem hxy (hI_le_m h1)
        simpa using this
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hunit with hx | hy
    · exact Or.inl (hx.map (Ideal.Quotient.mk I))
    · exact Or.inr (hy.map (Ideal.Quotient.mk I))⟩
  haveI : IsArtinianRing B := by
    apply isArtinianRing_of_isNoetherianRing_of_unique_prime B
    intro Q hQ
    let Q' : Ideal A := Q.comap (Ideal.Quotient.mk I)
    have hQ'_prime : Q'.IsPrime := hQ.comap _
    have hyQ' : y ∈ Q' := by
      change Ideal.Quotient.mk I y ∈ Q
      have hyI : y ∈ I := Ideal.subset_span rfl
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hyI]
      exact Q.zero_mem
    have hQ'_eq : Q' = m := hmin Q' hQ'_prime hyQ'
    have hQ_max : Q.IsMaximal := by
      have hm_max : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
      rw [← hQ'_eq] at hm_max
      have hmap : Q'.map (Ideal.Quotient.mk I) = Q :=
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q
      rw [← hmap]
      have hne : Q'.map (Ideal.Quotient.mk I) ≠ ⊤ := by
        rw [hmap]
        exact hQ.ne_top
      exact (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hm_max).resolve_left hne
    exact IsLocalRing.eq_maximalIdeal hQ_max
  let ι : A →+* Localization.AtPrime P := algebraMap A (Localization.AtPrime P)
  let Psym : ℕ → Ideal A := fun n => Ideal.comap ι (Ideal.map ι (P ^ n))
  have hPsym_anti : ∀ {a b : ℕ}, a ≤ b → Psym b ≤ Psym a := by
    intro a b hab
    exact Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right hab))
  let chain : ℕ →o (Ideal B)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((Psym n).map (Ideal.Quotient.mk I)),
      fun a b hab => Ideal.map_mono (hPsym_anti hab)⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
  have hstab : (Psym n).map (Ideal.Quotient.mk I) = (Psym (n + 1)).map (Ideal.Quotient.mk I) :=
    congr_arg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n))
  have hyP : y ∉ P := by
    intro hyP
    exact hP_lt.ne (hmin P hP hyP)
  have hunit_y : IsUnit (ι y) :=
    IsLocalization.map_units (Localization.AtPrime P) (⟨y, hyP⟩ : P.primeCompl)
  have hle_sup : Psym n ≤ Psym (n + 1) ⊔ I • Psym n := by
    intro x hx
    have hx_img : Ideal.Quotient.mk I x ∈ (Psym (n + 1)).map (Ideal.Quotient.mk I) := by
      rw [← hstab]
      exact Ideal.mem_map_of_mem _ hx
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx_img
    obtain ⟨z, hz, hzx⟩ := hx_img
    have hsub : x - z ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hzx, sub_self]
    rw [Ideal.mem_span_singleton] at hsub
    obtain ⟨a, ha⟩ := hsub
    have hya : y * a ∈ Psym n := by
      rw [← ha]
      exact (Psym n).sub_mem hx (hPsym_anti (Nat.le_succ n) hz)
    have ha_mem : a ∈ Psym n := by
      change ι a ∈ Ideal.map ι (P ^ n)
      rw [← Ideal.unit_mul_mem_iff_mem _ hunit_y]
      change ι (y * a) ∈ Ideal.map ι (P ^ n) at hya
      rwa [map_mul] at hya
    have hx_eq : x = z + y * a := by linear_combination ha
    rw [hx_eq]
    exact Submodule.add_mem_sup hz (Submodule.smul_mem_smul (Ideal.subset_span rfl) ha_mem)
  have hI_jac : I ≤ (⊥ : Ideal A).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact hI_le_m
  have hPn_le : Psym n ≤ Psym (n + 1) :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (Psym n)) hI_jac hle_sup
  have hmap_le : Ideal.map ι (P ^ n) ≤ Ideal.map ι (P ^ (n + 1)) := by
    have h1 : Ideal.map ι (Psym n) = Ideal.map ι (P ^ n) :=
      IsLocalization.map_comap P.primeCompl (Localization.AtPrime P) (Ideal.map ι (P ^ n))
    have h2 : Ideal.map ι (Psym (n + 1)) = Ideal.map ι (P ^ (n + 1)) :=
      IsLocalization.map_comap P.primeCompl (Localization.AtPrime P) (Ideal.map ι (P ^ (n + 1)))
    rw [← h1, ← h2]
    exact Ideal.map_mono hPn_le
  haveI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  have hmapP_ne_top : Ideal.map ι P ≠ ⊤ := by
    rw [IsLocalization.map_algebraMap_ne_top_iff_disjoint P.primeCompl (Localization.AtPrime P)]
    exact Set.disjoint_left.mpr fun a ha1 ha2 => ha1 ha2
  have hmapP_jac : Ideal.map ι P ≤ (⊥ : Ideal (Localization.AtPrime P)).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal hmapP_ne_top
  have hmap_smul : Ideal.map ι (P ^ n) ≤ Ideal.map ι P • Ideal.map ι (P ^ n) := by
    rw [smul_eq_mul, ← Ideal.map_mul, ← pow_succ']
    exact hmap_le
  have hmap_bot : Ideal.map ι (P ^ n) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (Ideal.map ι P) (Ideal.map ι (P ^ n))
      (IsNoetherian.noetherian _) hmap_smul hmapP_jac
  have hinj : Function.Injective ι :=
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  rw [eq_bot_iff]
  intro x hx
  have hxn : ι (x ^ n) ∈ Ideal.map ι (P ^ n) := Ideal.mem_map_of_mem ι (Ideal.pow_mem_pow hx n)
  rw [hmap_bot, Ideal.mem_bot] at hxn
  have hxn0 : x ^ n = 0 := hinj (by simpa using hxn)
  exact pow_eq_zero hxn0

private lemma krull_pit_domain
    (B : Type*) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (y : B) (r : Ideal B) (hr : r ∈ (Ideal.span {y}).minimalPrimes)
    (P : Ideal B) (hP : P.IsPrime) (hPr : P < r) :
    P = ⊥ := by
  haveI hr_prime : r.IsPrime := hr.1.1
  let A := Localization.AtPrime r
  let ι : B →+* A := algebraMap B A
  haveI : IsDomain A := IsLocalization.isDomain_localization r.primeCompl_le_nonZeroDivisors
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing r.primeCompl A inferInstance
  have hym : ι y ∈ IsLocalRing.maximalIdeal A := by
    have hyr : y ∈ r := hr.1.2 (Ideal.subset_span rfl)
    have hmap_le : Ideal.map ι r ≤ IsLocalRing.maximalIdeal A := by
      apply IsLocalRing.le_maximalIdeal
      rw [IsLocalization.map_algebraMap_ne_top_iff_disjoint r.primeCompl A]
      exact Set.disjoint_left.mpr fun a ha1 ha2 => ha1 ha2
    exact hmap_le (Ideal.mem_map_of_mem ι hyr)
  have hmin : ∀ Q : Ideal A, Q.IsPrime → ι y ∈ Q → Q = IsLocalRing.maximalIdeal A := by
    intro Q hQ hyQ
    have hdisj : Disjoint (r.primeCompl : Set B) (Q.comap ι : Set B) := by
      rw [Set.disjoint_left]
      intro a ha1 ha2
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q ha2 (IsLocalization.map_units A ⟨a, ha1⟩))
    have hQ_le_r : Q.comap ι ≤ r := by
      intro a ha
      by_contra har
      exact Set.disjoint_left.mp hdisj har ha
    have hy_comap : Ideal.span {y} ≤ Q.comap ι :=
      (Ideal.span_singleton_le_iff_mem _).mpr hyQ
    have hQ_eq_r : Q.comap ι = r :=
      le_antisymm hQ_le_r (hr.2 ⟨hQ.comap ι, hy_comap⟩ hQ_le_r)
    have hmax_comap : (IsLocalRing.maximalIdeal A).comap ι = r := by
      have hm_le : (IsLocalRing.maximalIdeal A).comap ι ≤ r := by
        intro a ha
        by_contra har
        exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
          (Ideal.eq_top_of_isUnit_mem _ ha (IsLocalization.map_units A (⟨a, har⟩ : r.primeCompl)))
      have hr_le : r ≤ (IsLocalRing.maximalIdeal A).comap ι := by
        intro a ha
        have hmap_le : Ideal.map ι r ≤ IsLocalRing.maximalIdeal A := by
          apply IsLocalRing.le_maximalIdeal
          rw [IsLocalization.map_algebraMap_ne_top_iff_disjoint r.primeCompl A]
          exact Set.disjoint_left.mpr fun x hx1 hx2 => hx1 hx2
        exact hmap_le (Ideal.mem_map_of_mem ι ha)
      exact le_antisymm hm_le hr_le
    rw [← IsLocalization.map_comap r.primeCompl A Q,
      ← IsLocalization.map_comap r.primeCompl A (IsLocalRing.maximalIdeal A),
      hQ_eq_r, hmax_comap]
  have hP_disj : Disjoint (r.primeCompl : Set B) (P : Set B) :=
    Set.disjoint_left.mpr fun a ha1 ha2 => ha1 (hPr.le ha2)
  have hP'_prime : (Ideal.map ι P).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint r.primeCompl A P hP hP_disj
  have hP'_lt : Ideal.map ι P < IsLocalRing.maximalIdeal A := by
    apply lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP'_prime.ne_top)
    intro heq
    have hcomap := congr_arg (Ideal.comap ι) heq
    rw [IsLocalization.comap_map_of_isPrime_disjoint r.primeCompl A P hP hP_disj] at hcomap
    have hr_le : r ≤ (IsLocalRing.maximalIdeal A).comap ι := by
      intro a ha
      have hmap_le : Ideal.map ι r ≤ IsLocalRing.maximalIdeal A := by
        apply IsLocalRing.le_maximalIdeal
        rw [IsLocalization.map_algebraMap_ne_top_iff_disjoint r.primeCompl A]
        exact Set.disjoint_left.mpr fun x hx1 hx2 => hx1 hx2
      exact hmap_le (Ideal.mem_map_of_mem ι ha)
    exact hPr.not_le (hcomap ▸ hr_le)
  have hP'_bot : Ideal.map ι P = ⊥ :=
    krull_pit_local_domain A (ι y) hym hmin (Ideal.map ι P) hP'_prime hP'_lt
  have hinj : Function.Injective ι :=
    IsLocalization.injective A r.primeCompl_le_nonZeroDivisors
  rw [eq_bot_iff]
  intro x hx
  have hx0 : ι x ∈ Ideal.map ι P := Ideal.mem_map_of_mem ι hx
  rw [hP'_bot, Ideal.mem_bot] at hx0
  exact hinj (by simpa using hx0)

private lemma unique_nonzero_prime_of_mem_all_nonzero_primes
    (B : Type*) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]
    (c : B) (hc0 : c ≠ 0) (hcm : c ∈ IsLocalRing.maximalIdeal B)
    (hall : ∀ P : Ideal B, P.IsPrime → P ≠ ⊥ → c ∈ P) :
    ∀ P : Ideal B, P.IsPrime → P ≠ ⊥ → P = IsLocalRing.maximalIdeal B := by
  classical
  let m : Ideal B := IsLocalRing.maximalIdeal B
  have hm_max : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal B
  let I : Ideal B := Ideal.span {c}
  have hI_le_m : I ≤ m := (Ideal.span_singleton_le_iff_mem m).mpr hcm
  have hfin : I.minimalPrimes.Finite := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact (minimalPrimes.finite_of_isNoetherianRing (B ⧸ I)).image _
  let S : Finset (Ideal B) := hfin.toFinset
  have hcov : (m : Set B) ⊆ ⋃ Q ∈ (S : Set (Ideal B)), (Q : Set B) := by
    intro y hy
    by_cases hy0 : y = 0
    · obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes
        (ne_top_of_le_ne_top hm_max.ne_top hI_le_m)
      refine Set.mem_biUnion (hfin.mem_toFinset.mpr hQ) ?_
      rw [hy0]
      exact Q.zero_mem
    · have hy_le : Ideal.span {y} ≤ m := (Ideal.span_singleton_le_iff_mem m).mpr hy
      obtain ⟨r, hr, _⟩ := Ideal.exists_minimalPrimes_le (J := m) hy_le
      have hr_prime : r.IsPrime := hr.1.1
      have hr_ne_bot : r ≠ ⊥ := by
        intro hbot
        apply hy0
        have hyr : y ∈ r := hr.1.2 (Ideal.subset_span rfl)
        rwa [hbot, Ideal.mem_bot] at hyr
      have hI_le_r : I ≤ r := (Ideal.span_singleton_le_iff_mem r).mpr (hall r hr_prime hr_ne_bot)
      obtain ⟨Q, hQ, hQr⟩ := Ideal.exists_minimalPrimes_le (J := r) hI_le_r
      have hQ_prime : Q.IsPrime := hQ.1.1
      have hQ_ne_bot : Q ≠ ⊥ := by
        intro hbot
        apply hc0
        have hcQ : c ∈ Q := hQ.1.2 (Ideal.subset_span rfl)
        rwa [hbot, Ideal.mem_bot] at hcQ
      have hQ_eq_r : Q = r := by
        by_contra hne
        have hlt : Q < r := lt_of_le_of_ne hQr hne
        exact hQ_ne_bot (krull_pit_domain B y r hr Q hQ_prime hlt)
      refine Set.mem_biUnion (hfin.mem_toFinset.mpr hQ) ?_
      rw [hQ_eq_r]
      exact hr.1.2 (Ideal.subset_span rfl)
  have havoid := (Ideal.subset_union_prime (f := id) (⊥ : Ideal B) (⊥ : Ideal B)
    (fun Q hQ _ _ => (hfin.mem_toFinset.mp hQ).1.1)).mp hcov
  obtain ⟨Q, hQS, hmQ⟩ := havoid
  have hQ_min : Q ∈ I.minimalPrimes := hfin.mem_toFinset.mp hQS
  have hQ_eq_m : Q = m := (hm_max.eq_of_le hQ_min.1.1.ne_top hmQ).symm
  have hm_min : m ∈ I.minimalPrimes := hQ_eq_m ▸ hQ_min
  intro P hP hP_ne_bot
  by_contra hne
  have hlt : P < m := lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP.ne_top) hne
  exact hP_ne_bot (krull_pit_domain B c m hm_min P hP hlt)

/--
Let $A$ be a Noetherian local ring with maximal ideal $\mathfrak{m}$.
For any $f\in \mathfrak{m}$ such that $f$ is not nilpotent, $A_f$ is Jacobson.
-/
theorem localization_jacobson_of_one_lt_ringKrullDim (R : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (f : R) (hf : f ∈ IsLocalRing.maximalIdeal R) (ne0 : ¬ IsNilpotent f) :
    IsJacobsonRing (Localization.Away f) := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  apply le_antisymm _ Ideal.le_jacobson
  intro x hx
  by_contra hxP
  let ι : R →+* Localization.Away f := algebraMap R (Localization.Away f)
  let p : Ideal R := P.comap ι
  have hp_prime : p.IsPrime := hP.comap ι
  have hfp : f ∉ p := by
    intro hfp
    have hunit : IsUnit (ι f) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hfp hunit)
  obtain ⟨g, s, hxeq⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) x
  have hgp : g ∉ p := by
    intro hgp
    apply hxP
    rw [← hxeq]
    have hmul : IsLocalization.mk' (Localization.Away f) g s * ι s.1 = ι g :=
      IsLocalization.mk'_spec (Localization.Away f) g s
    have hunit : IsUnit (ι s.1) :=
      IsLocalization.map_units (Localization.Away f) s
    rw [← Ideal.unit_mul_mem_iff_mem P hunit, mul_comm, hmul]
    exact hgp
  have hfgp : f * g ∉ p := fun h => (hp_prime.mem_or_mem h).elim hfp hgp
  let Lfg := Localization.Away (f * g)
  let ιfg : R →+* Lfg := algebraMap R Lfg
  have hdisj_fg : Disjoint (Submonoid.powers (f * g) : Set R) (p : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    exact hfgp (hp_prime.mem_of_pow_mem k hmem)
  have hmap_ne_top : Ideal.map ιfg p ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers (f * g)) Lfg p).mpr
      hdisj_fg
  obtain ⟨M', hM'_max, hleM'⟩ := Ideal.exists_le_maximal _ hmap_ne_top
  let q : Ideal R := M'.comap ιfg
  have hq_prime : q.IsPrime := hM'_max.isPrime.comap ιfg
  have hpq : p ≤ q := Ideal.map_le_iff_le_comap.mp hleM'
  have hfgq : f * g ∉ q := by
    intro hfgq
    have hunit : IsUnit (ιfg (f * g)) := IsLocalization.Away.algebraMap_isUnit (S := Lfg) (f * g)
    exact hM'_max.ne_top (Ideal.eq_top_of_isUnit_mem M' hfgq hunit)
  have hfq : f ∉ q := fun h => hfgq (q.mul_mem_right g h)
  have hgq : g ∉ q := fun h => hfgq (q.mul_mem_left f h)
  have hq_max : ∀ q' : Ideal R, q'.IsPrime → q < q' → f * g ∈ q' := by
    intro q' hq'_prime hlt
    by_contra hfgq'
    have hdisj' : Disjoint (Submonoid.powers (f * g) : Set R) (q' : Set R) := by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ hmem
      exact hfgq' (hq'_prime.mem_of_pow_mem k hmem)
    have hmap'_ne_top : Ideal.map ιfg q' ≠ ⊤ :=
      (IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers (f * g)) Lfg q').mpr
        hdisj'
    have hM'_le : M' ≤ Ideal.map ιfg q' := by
      rw [← IsLocalization.map_comap (Submonoid.powers (f * g)) Lfg M']
      exact Ideal.map_mono hlt.le
    have hM'_eq : M' = Ideal.map ιfg q' :=
      hM'_max.eq_of_le hmap'_ne_top hM'_le
    have hcomap_eq : q = q' := by
      have := congr_arg (Ideal.comap ιfg) hM'_eq
      rwa [IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers (f * g)) Lfg q'
        hq'_prime hdisj'] at this
    exact hlt.ne hcomap_eq
  let B := R ⧸ q
  haveI : Ideal.IsPrime q := hq_prime
  haveI : IsDomain B := Ideal.Quotient.isDomain q
  haveI : IsLocalRing B := ⟨fun {a b} hab => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 : x + y - 1 ∈ q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_one, hab, sub_self]
    have hunit : IsUnit (x + y) := by
      apply IsLocalRing.not_mem_maximalIdeal.mp
      intro hxy
      have h1m : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        have := (IsLocalRing.maximalIdeal R).sub_mem hxy (IsLocalRing.le_maximalIdeal hq_prime.ne_top h1)
        simpa only [sub_sub_cancel] using this
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hunit with hx | hy
    · exact Or.inl (hx.map (Ideal.Quotient.mk q))
    · exact Or.inr (hy.map (Ideal.Quotient.mk q))⟩
  let c : B := Ideal.Quotient.mk q (f * g)
  have hc0 : c ≠ 0 := fun h => hfgq (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hcm : c ∈ IsLocalRing.maximalIdeal B := by
    have hfgm : f * g ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.maximalIdeal R).mul_mem_right g hf
    have hm_ne_top : (IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk q) ≠ ⊤ := by
      intro htop
      have h1 : (1 : B) ∈ (IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk q) := by
        rw [htop]; trivial
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      obtain ⟨r, hr, hr1⟩ := h1
      have hsub : 1 - r ∈ q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hr1, sub_self]
      have h1m : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        have := (IsLocalRing.maximalIdeal R).add_mem (IsLocalRing.le_maximalIdeal hq_prime.ne_top hsub) hr
        simpa only [sub_add_cancel] using this
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
    exact IsLocalRing.le_maximalIdeal hm_ne_top (Ideal.mem_map_of_mem _ hfgm)
  have hall : ∀ Q : Ideal B, Q.IsPrime → Q ≠ ⊥ → c ∈ Q := by
    intro Q hQ hQ_ne_bot
    let q' : Ideal R := Q.comap (Ideal.Quotient.mk q)
    have hq'_prime : q'.IsPrime := hQ.comap _
    have hq_lt : q < q' := by
      apply lt_of_le_of_ne
      · intro a ha
        change Ideal.Quotient.mk q a ∈ Q
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        exact Q.zero_mem
      · intro heq
        apply hQ_ne_bot
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        have ha : a ∈ q := heq ▸ hy
        rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
        exact ha
    exact hq_max q' hq'_prime hq_lt
  have huniqB := unique_nonzero_prime_of_mem_all_nonzero_primes B c hc0 hcm hall
  have hq_coheight_one : ∀ q' : Ideal R, q'.IsPrime → q < q' → f ∈ q' := by
    intro q' hq'_prime hlt
    let Q : Ideal B := q'.map (Ideal.Quotient.mk q)
    have hker_le : RingHom.ker (Ideal.Quotient.mk q) ≤ q' := by
      rw [Ideal.mk_ker]
      exact hlt.le
    haveI : q'.IsPrime := hq'_prime
    have hQ_prime : Q.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker_le
    have hQ_ne_bot : Q ≠ ⊥ := by
      intro hbot
      apply hlt.ne
      apply le_antisymm hlt.le
      intro a ha
      have haQ : Ideal.Quotient.mk q a ∈ Q := Ideal.mem_map_of_mem _ ha
      rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at haQ
      exact haQ
    have hQ_eq : Q = IsLocalRing.maximalIdeal B := huniqB Q hQ_prime hQ_ne_bot
    have hQ_max : Q.IsMaximal := hQ_eq ▸ IsLocalRing.maximalIdeal.isMaximal B
    have hq'_max : q'.IsMaximal := by
      have hcomap : Q.comap (Ideal.Quotient.mk q) = q' := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
          Ideal.mk_ker, sup_eq_left.mpr hlt.le]
      rw [← hcomap]
      exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hq'_eq : q' = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hq'_max
    rw [hq'_eq]
    exact hf
  have hdisj_f : Disjoint (Submonoid.powers f : Set R) (q : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    exact hfq (hq_prime.mem_of_pow_mem k hmem)
  let M : Ideal (Localization.Away f) := Ideal.map ι q
  have hM_prime : M.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) (Localization.Away f) q
      hq_prime hdisj_f
  have hM_comap : M.comap ι = q :=
    IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers f) (Localization.Away f) q
      hq_prime hdisj_f
  have hM_max : M.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => hM_prime.ne_top (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one), ?_⟩
    intro N a hMN haM haN
    by_contra h1N
    have hN_ne_top : N ≠ ⊤ := fun htop => h1N (htop ▸ trivial)
    obtain ⟨N', hN'_max, hNN'⟩ := Ideal.exists_le_maximal N hN_ne_top
    let q' : Ideal R := N'.comap ι
    have hq'_prime : q'.IsPrime := hN'_max.isPrime.comap ι
    have hfq' : f ∉ q' := by
      intro hfq'
      have hunit : IsUnit (ι f) :=
        IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
      exact hN'_max.ne_top (Ideal.eq_top_of_isUnit_mem N' hfq' hunit)
    have hq_lt' : q < q' := by
      apply lt_of_le_of_ne
      · rw [← hM_comap]
        exact Ideal.comap_mono (hMN.trans hNN')
      · intro heq
        have hMN' : M = N' := by
          rw [← IsLocalization.map_comap (Submonoid.powers f) (Localization.Away f) M,
            ← IsLocalization.map_comap (Submonoid.powers f) (Localization.Away f) N',
            hM_comap, heq]
        exact haM (hMN' ▸ hNN' haN)
    exact hfq' (hq_coheight_one q' hq'_prime hq_lt')
  have hPM : P ≤ M := by
    rw [← IsLocalization.map_comap (Submonoid.powers f) (Localization.Away f) P]
    exact Ideal.map_mono hpq
  have hxM : x ∈ M := (Ideal.mem_sInf.mp hx) ⟨hPM, hM_max⟩
  have hgM : ι g ∈ M := by
    have hmul : x * ι s.1 = ι g := by
      rw [← hxeq]
      exact IsLocalization.mk'_spec (Localization.Away f) g s
    rw [← hmul]
    exact M.mul_mem_right _ hxM
  exact hgq (hM_comap ▸ hgM)
