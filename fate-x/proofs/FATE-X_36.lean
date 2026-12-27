import Mathlib

private lemma exists_nonzero_functional {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] : ∃ (ψ : V → K), (∀ x y, ψ (x + y) = ψ x + ψ y) ∧
    (∀ (c : K) (x : V), ψ (c • x) = c * ψ x) ∧ ∃ v₀ : V, ψ v₀ ≠ 0 := by
  haveI : Module.Free K V := Module.Free.of_divisionRing K V
  let B := Module.Free.chooseBasis K V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hrepr_ne : B.repr v₀ ≠ 0 := fun h0 => hv₀ (B.repr.injective (by simpa using h0))
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hrepr_ne
  exact ⟨fun v => B.coord i₀ v, fun x y => map_add (B.coord i₀) x y,
    fun c x => map_smul (B.coord i₀) c x, v₀, hi₀⟩

private lemma clear_denominators {R K M : Type} [CommRing R] [CommRing K]
    [AddCommGroup M] [Module R M] (p : Ideal R) [p.IsPrime]
    (s : Finset M) (φ : R →+* K) (g : M → K)
    (hdenom : ∀ m ∈ s, ∃ (r : R) (u : p.primeCompl), φ (u : R) * g m = φ r) :
    ∃ t : p.primeCompl, ∀ a ∈ s, ∃ r : R, φ (t : R) * g a = φ r := by
  classical
  choose r_m u_m hru_m using hdenom
  refine ⟨∏ m ∈ s.attach, u_m m.1 m.2, fun a ha => ?_⟩
  have hmem : (⟨a, ha⟩ : {a // a ∈ s}) ∈ s.attach := Finset.mem_attach _ _
  have hdiv : ((u_m a ha : p.primeCompl) : R) ∣ ((∏ m ∈ s.attach, u_m m.1 m.2 : p.primeCompl) : R) := by
    rw [Submonoid.coe_finset_prod]
    exact Finset.dvd_prod_of_mem (fun b : {b // b ∈ s} => ((u_m b.1 b.2 : p.primeCompl) : R)) hmem
  obtain ⟨c, hc⟩ := hdiv
  refine ⟨c * r_m a ha, ?_⟩
  rw [hc, map_mul, mul_comm (φ ((u_m a ha : p.primeCompl) : R)), mul_assoc, hru_m a ha, ← map_mul]

private lemma lift_to_quotient {R K M : Type} [CommRing R] [CommRing K]
    [AddCommGroup M] [Module R M] (p : Ideal R) [p.IsPrime]
    (s : Finset M) (hs : Submodule.span R (s : Set M) = ⊤)
    (φ : R →+* K) (hkerφ : ∀ r : R, φ r = 0 ↔ r ∈ p)
    (hmul0 : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0)
    (g : M → K) (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hg_smul : ∀ (r : R) (x : M), g (r • x) = φ r * g x)
    (hg_ne : ∃ m₀ : M, g m₀ ≠ 0)
    (t : p.primeCompl) (ht : ∀ a ∈ s, ∃ r : R, φ (t : R) * g a = φ r) :
    ∃ h : M →ₗ[R] R ⧸ p, ∃ m₀ : M, h m₀ ≠ 0 := by
  classical
  have hrange : ∀ m : M, ∃ r : R, φ (t : R) * g m = φ r := by
    intro m
    have hm : m ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · exact fun a ha => ht a ha
    · refine ⟨0, ?_⟩
      have hg0 : g 0 = 0 := by
        have h1 : (0 : R) • (0 : M) = 0 := zero_smul R (0 : M)
        rw [← h1, hg_smul, map_zero, zero_mul]
      rw [hg0, mul_zero, map_zero]
    · rintro x₁ x₂ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
      exact ⟨r₁ + r₂, by rw [hg_add, mul_add, hr₁, hr₂, map_add]⟩
    · rintro c x₁ _ ⟨r₁, hr₁⟩
      exact ⟨c * r₁, by rw [hg_smul, map_mul, ← hr₁, mul_left_comm]⟩
  let j : (R ⧸ p) →+* K := Ideal.Quotient.lift p φ (fun r hr => (hkerφ r).mpr hr)
  have hj_inj : Function.Injective j := by
    intro a b hab
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hsub : φ (r₁ - r₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
    exact Ideal.Quotient.eq.mpr ((hkerφ (r₁ - r₂)).mp hsub)
  let h : M →ₗ[R] R ⧸ p :=
    { toFun := fun m => Ideal.Quotient.mk p (Classical.choose (hrange m))
      map_add' := fun m₁ m₂ => hj_inj (by
        simp only [map_add, j, Ideal.Quotient.lift_mk]
        rw [← Classical.choose_spec (hrange (m₁ + m₂)), ← Classical.choose_spec (hrange m₁),
            ← Classical.choose_spec (hrange m₂), hg_add, mul_add])
      map_smul' := fun c m => hj_inj (by
        simp only [RingHom.id_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul,
          j, Ideal.Quotient.lift_mk]
        rw [← Classical.choose_spec (hrange (c • m)), ← Classical.choose_spec (hrange m), hg_smul,
          mul_left_comm]) }
  obtain ⟨m₀, hm₀⟩ := hg_ne
  refine ⟨h, m₀, fun h0 => ?_⟩
  have hj0 : j (h m₀) = 0 := by rw [h0, map_zero]
  have hspec : j (h m₀) = φ (t : R) * g m₀ := by
    simpa [h, j] using (Classical.choose_spec (hrange m₀)).symm
  rw [hspec] at hj0
  have ht0 : φ (t : R) ≠ 0 := fun h0' => t.2 ((hkerφ (t : R)).mp h0')
  exact hm₀ ((hmul0 _ _ hj0).resolve_left ht0)

/--
If \( R \) is Noetherian and \( M \) and \( N \) are finitely generated \( R \)-modules, show that
\[
\operatorname{Ass} \operatorname{Hom}_R(M, N) = \operatorname{Supp} M \cap \operatorname{Ass} N,
\]
where \( \operatorname{Supp} M \) is the set of all primes containing the annihilator of \( M \).-/
theorem associatedPrimes_hom_eq_support_inter_associatedPrimes (R : Type) [CommRing R]
    [IsNoetherianRing R] (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.Finite R M] [Module.Finite R N] : associatedPrimes R (M →ₗ[R] N) =
    {p | p ∈ associatedPrimes R N ∧ Module.annihilator R M ≤ p} := by
  classical
  ext p
  simp only [Set.mem_setOf_eq, AssociatePrimes.mem_iff]
  constructor
  · rintro ⟨hp, f, hf⟩
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
    have hann : Module.annihilator R M ≤ p := by
      intro r hr
      rw [hf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      ext m
      change r • f m = 0
      rw [← map_smul, Module.mem_annihilator.mp hr m, map_zero]
    refine ⟨⟨hp, ?_⟩, hann⟩
    have hprod_le : (∏ m ∈ s, LinearMap.ker (LinearMap.toSpanSingleton R N (f m))) ≤ p := by
      have hinter : (∏ m ∈ s, LinearMap.ker (LinearMap.toSpanSingleton R N (f m))) ≤
          ⨅ m ∈ s, LinearMap.ker (LinearMap.toSpanSingleton R N (f m)) := by
        refine le_iInf₂ (fun m hm => ?_)
        exact Ideal.prod_le_inf.trans (Finset.inf_le hm)
      refine hinter.trans ?_
      intro r hr
      rw [hf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      ext x
      have hx : x ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro m hm
        have hrm := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hr m) hm
        exact hrm
      · simp
      · intro x₁ x₂ _ _ h₁ h₂
        change (r • f) (x₁ + x₂) = 0
        rw [map_add]
        have h₁' : (r • f) x₁ = 0 := by simpa using h₁
        have h₂' : (r • f) x₂ = 0 := by simpa using h₂
        change (r • f) x₁ + (r • f) x₂ = 0
        rw [h₁', h₂', add_zero]
      · intro a x₁ _ h₁
        change (r • f) (a • x₁) = 0
        rw [map_smul]
        have h₁' : (r • f) x₁ = 0 := by simpa using h₁
        change a • (r • f) x₁ = 0
        rw [h₁', smul_zero]
    obtain ⟨m, hm, hle⟩ := (hp.prod_le).mp hprod_le
    refine ⟨f m, le_antisymm ?_ hle⟩
    intro r hr
    rw [hf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    have := LinearMap.congr_fun hr m
    simpa using this
  · rintro ⟨⟨hp, y, hy⟩, hann⟩
    haveI : p.IsPrime := hp
    let ι_y : (R ⧸ p) →ₗ[R] N :=
      p.liftQ (LinearMap.toSpanSingleton R N y) (by rw [← hy])
    have hι_inj : Function.Injective ι_y := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hr : r ∈ LinearMap.ker (LinearMap.toSpanSingleton R N y) := hz
      rw [← hy] at hr
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hr
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
    let R_p := Localization.AtPrime p
    let M_p := LocalizedModule p.primeCompl M
    let m_p := IsLocalRing.maximalIdeal R_p
    haveI : Module.Finite R_p M_p := by
      refine ⟨⟨s.image (fun m => LocalizedModule.mk m 1), ?_⟩⟩
      rw [eq_top_iff]
      intro x _
      refine LocalizedModule.induction_on (fun m u => ?_) x
      have hm : m ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
      revert u
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · intro a ha u
        have h1 : LocalizedModule.mk a u = (IsLocalization.mk' R_p 1 u) • LocalizedModule.mk a 1 := by
          rw [LocalizedModule.mk'_smul_mk]
          simp
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ ha))
      · intro u
        rw [LocalizedModule.zero_mk]
        exact Submodule.zero_mem _
      · intro x₁ x₂ _ _ h₁ h₂ u
        have hadd : LocalizedModule.mk (x₁ + x₂) u = LocalizedModule.mk x₁ u + LocalizedModule.mk x₂ u := by
          rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp [smul_add, mul_smul]
        rw [hadd]
        exact Submodule.add_mem _ (h₁ u) (h₂ u)
      · intro c x₁ _ h₁ u
        have hsmul : LocalizedModule.mk (c • x₁) u = (algebraMap R R_p c) • LocalizedModule.mk x₁ u := by
          rw [← IsLocalization.mk'_one (M := p.primeCompl) R_p c, LocalizedModule.mk'_smul_mk]
          simp
        rw [hsmul]
        exact Submodule.smul_mem _ _ (h₁ u)
    haveI : Nontrivial M_p := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hkill : ∀ m ∈ s, ∃ u : p.primeCompl, (u : R) • m = 0 := by
        intro m _
        have h0 : LocalizedModule.mk m (1 : p.primeCompl) = LocalizedModule.mk 0 1 :=
          Subsingleton.elim _ _
        rw [LocalizedModule.mk_eq] at h0
        obtain ⟨u, hu⟩ := h0
        exact ⟨u, by simpa using hu⟩
      choose u hu using hkill
      let t : p.primeCompl := ∏ m ∈ s.attach, u m.1 m.2
      have ht_ann : (t : R) ∈ Module.annihilator R M := by
        rw [Module.mem_annihilator]
        intro x
        have hx : x ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro m hm
          have hmem : (⟨m, hm⟩ : {m // m ∈ s}) ∈ s.attach := Finset.mem_attach _ _
          have hdiv : ((u m hm : p.primeCompl) : R) ∣ (t : R) := by
            have hcoe : (t : R) = ∏ a ∈ s.attach, ((u a.1 a.2 : p.primeCompl) : R) := by
              simp [t]
            rw [hcoe]
            exact Finset.dvd_prod_of_mem _ hmem
          obtain ⟨q, hq⟩ := hdiv
          rw [hq, mul_comm, mul_smul, hu m hm, smul_zero]
        · simp
        · intro x₁ x₂ _ _ h₁ h₂; rw [smul_add, h₁, h₂, add_zero]
        · intro a x₁ _ h₁; rw [smul_comm, h₁, smul_zero]
      exact t.2 (hann ht_ann)
    have hm_ne_top : (m_p • (⊤ : Submodule R_p M_p)) ≠ ⊤ := by
      intro heq
      have hbot : (⊤ : Submodule R_p M_p) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m_p ⊤ Module.Finite.fg_top
          heq.symm.le (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
      exact top_ne_bot hbot
    let K := R_p ⧸ m_p
    let V := M_p ⧸ (m_p • (⊤ : Submodule R_p M_p))
    haveI : Nontrivial V := Submodule.Quotient.nontrivial_of_lt_top _ (lt_top_iff_ne_top.mpr hm_ne_top)
    have hkill_mp : ∀ (r : R_p), r ∈ m_p → ∀ v : V, r • v = 0 := by
      intro r hr v
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr trivial)
    let smulKV : K → V → V := fun k v => Quotient.liftOn k (fun a => a • v) (fun a b hab => by
      have hmem : a - b ∈ m_p := Ideal.Quotient.eq.mp (Quotient.sound hab)
      have h0 : (a - b) • v = 0 := hkill_mp (a - b) hmem v
      rw [sub_smul, sub_eq_zero] at h0
      exact h0)
    have hsmulKV : ∀ (a : R_p) (v : V), smulKV (Ideal.Quotient.mk m_p a) v = a • v := fun _ _ => rfl
    let instFieldK : Field K := Ideal.Quotient.field m_p
    let instModKV : @Module K V instFieldK.toSemiring _ :=
      { smul := smulKV
        one_smul := fun v => one_smul R_p v
        mul_smul := fun k₁ k₂ v => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective k₁
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective k₂
          change (a * b) • v = a • (b • v)
          exact mul_smul a b v
        smul_zero := fun k => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective k
          exact smul_zero a
        smul_add := fun k v₁ v₂ => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective k
          exact smul_add a v₁ v₂
        add_smul := fun k₁ k₂ v => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective k₁
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective k₂
          exact add_smul a b v
        zero_smul := fun v => zero_smul R_p v }
    obtain ⟨ψ, hψ_add, hψ_smul, v₀, hψ_ne⟩ :=
      @exists_nonzero_functional K V instFieldK _ instModKV _
    have hψ_smul' : ∀ (a : R_p) (v : V), ψ (a • v) = Ideal.Quotient.mk m_p a * ψ v :=
      fun a v => hψ_smul (Ideal.Quotient.mk m_p a) v
    let toV : M → V := fun m => Submodule.Quotient.mk (LocalizedModule.mk m 1)
    have htoV_add : ∀ m₁ m₂ : M, toV (m₁ + m₂) = toV m₁ + toV m₂ := fun m₁ m₂ => by
      dsimp only [toV]
      have : LocalizedModule.mk (m₁ + m₂) (1 : p.primeCompl) =
          LocalizedModule.mk m₁ 1 + LocalizedModule.mk m₂ 1 := by
        rw [LocalizedModule.mk_add_mk]; simp
      rw [this, Submodule.Quotient.mk_add]
    have htoV_smul : ∀ (r : R) (m : M), toV (r • m) = (algebraMap R R_p r) • toV m := fun r m => by
      dsimp only [toV]
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      rw [← IsLocalization.mk'_one (M := p.primeCompl) R_p r, LocalizedModule.mk'_smul_mk]
      simp
    let φ : R →+* K := (Ideal.Quotient.mk m_p).comp (algebraMap R R_p)
    let g : M → K := fun m => ψ (toV m)
    have hg_add : ∀ m₁ m₂ : M, g (m₁ + m₂) = g m₁ + g m₂ := fun m₁ m₂ => by
      dsimp only [g]; rw [htoV_add, hψ_add]
    have hg_smul : ∀ (r : R) (m : M), g (r • m) = φ r * g m := fun r m => by
      dsimp only [g]; rw [htoV_smul, hψ_smul']; rfl
    have hkerφ : ∀ r : R, φ r = 0 ↔ r ∈ p := fun r => by
      change Ideal.Quotient.mk m_p (algebraMap R R_p r) = 0 ↔ r ∈ p
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact IsLocalization.AtPrime.to_map_mem_maximal_iff (S := R_p) p r
    have hmul0 : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0 := fun a b hab => by
      by_contra hne
      push_neg at hne
      haveI : Nontrivial K := ⟨⟨a, 0, hne.1⟩⟩
      letI := instFieldK
      exact hne.2 ((mul_eq_zero.mp hab).resolve_left hne.1)
    have hg_ne : ∃ m₀ : M, g m₀ ≠ 0 := by
      obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective _ v₀
      revert hx₀
      refine LocalizedModule.induction_on (fun m₀ u₀ hx₀ => ?_) x₀
      refine ⟨m₀, ?_⟩
      intro hgm
      have h1 : (algebraMap R R_p (u₀ : R)) • LocalizedModule.mk m₀ u₀ = LocalizedModule.mk m₀ 1 := by
        rw [← IsLocalization.mk'_one (M := p.primeCompl) R_p (u₀ : R), LocalizedModule.mk'_smul_mk,
          LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, one_mul]
        rfl
      have h2 : φ (u₀ : R) * ψ v₀ = 0 := by
        rw [← hx₀]
        change Ideal.Quotient.mk m_p (algebraMap R R_p (u₀ : R)) * ψ (Submodule.Quotient.mk (LocalizedModule.mk m₀ u₀)) = 0
        rw [← hψ_smul', ← Submodule.Quotient.mk_smul, h1]
        exact hgm
      have hu0 : φ (u₀ : R) ≠ 0 := fun h0 => u₀.2 ((hkerφ (u₀ : R)).mp h0)
      exact hψ_ne ((hmul0 _ _ h2).resolve_left hu0)
    have hdenom : ∀ m ∈ s, ∃ (r : R) (u : p.primeCompl), φ (u : R) * g m = φ r := by
      intro m _
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g m)
      obtain ⟨r, u, hru⟩ := IsLocalization.mk'_surjective p.primeCompl x
      refine ⟨r, u, ?_⟩
      rw [← hx, ← hru]
      change Ideal.Quotient.mk m_p (algebraMap R R_p (u : R)) * Ideal.Quotient.mk m_p (IsLocalization.mk' R_p r u) =
        Ideal.Quotient.mk m_p (algebraMap R R_p r)
      rw [← map_mul, IsLocalization.mk'_spec']
    obtain ⟨t, ht⟩ := clear_denominators p s φ g hdenom
    obtain ⟨h, hh_ne⟩ := lift_to_quotient p s hs φ hkerφ hmul0 g hg_add hg_smul hg_ne t ht
    refine ⟨hp, ι_y.comp h, ?_⟩
    ext r
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    constructor
    · intro hr
      ext m
      change r • ι_y (h m) = 0
      rw [← map_smul]
      have hrm : r • h m = 0 := by
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (h m)
        rw [← ha]
        change Ideal.Quotient.mk p r * Ideal.Quotient.mk p a = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hr, zero_mul]
      rw [hrm, map_zero]
    · intro hr
      obtain ⟨m₀, hm₀⟩ := hh_ne
      have h1 : ι_y (r • h m₀) = 0 := by
        rw [map_smul]
        have := LinearMap.congr_fun hr m₀
        simpa using this
      have h2 : r • h m₀ = 0 := hι_inj (by simpa using h1)
      have h3 : Ideal.Quotient.mk p r * h m₀ = 0 := h2
      have h4 : Ideal.Quotient.mk p r = 0 := (mul_eq_zero.mp h3).resolve_right hm₀
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h4
