import Mathlib

open TensorProduct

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
            ⟨r₁, hsI ▸ hr₁⟩ + ⟨r₂, hsI ▸ hr₂⟩ := rfl
        rw [this, tmul_add]
        exact Submodule.add_mem _ h₁ h₂)
      (fun c r' hr' h' => by
        dsimp only at h' ⊢
        have : (⟨c • r', hsI ▸ Submodule.smul_mem _ c hr'⟩ : I) =
            c • (⟨r', hsI ▸ hr'⟩ : I) := rfl
        rw [this, tmul_smul, ← algebraMap_smul S c]
        exact Submodule.smul_mem _ (algebraMap R S c) h') hr
  exact hmem a.1 ha

private lemma mem_pow_smul_top_of_ker_quot {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (P I : Ideal R) (n k : ℕ) (hAR : I ⊓ P ^ k ≤ P ^ n • I)
    (hflat_k : Module.Flat (R ⧸ P ^ k) ((R ⧸ P ^ k) ⊗[R] M))
    (x : M ⊗[R] I) (hx : I.subtype.lTensor M x = 0) :
    x ∈ P ^ n • (⊤ : Submodule R (M ⊗[R] I)) := by
  let Rk := R ⧸ P ^ k
  let Mk := Rk ⊗[R] M
  let qk : R →+* Rk := Ideal.Quotient.mk (P ^ k)
  let J : Ideal Rk := Ideal.map qk I
  let π : I →ₗ[R] J :=
    { toFun := fun a => ⟨qk a.1, Ideal.mem_map_of_mem qk a.2⟩
      map_add' := fun a b => Subtype.ext (map_add qk a.1 b.1)
      map_smul' := fun r a => by
        apply Subtype.ext
        change qk (r * a.1) = r • qk a.1
        rw [map_mul]
        rfl }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    rw [Ideal.mem_map_iff_of_surjective qk Ideal.Quotient.mk_surjective] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨⟨a, ha⟩, rfl⟩
  let K : Submodule R I := LinearMap.ker π
  have h_exact : Function.Exact K.subtype π := LinearMap.exact_subtype_ker_map π
  let eJ : Mk ⊗[Rk] J ≃ₗ[R] M ⊗[R] J :=
    ((TensorProduct.comm Rk Mk J).restrictScalars R) ≪≫ₗ
      ((AlgebraTensorModule.cancelBaseChange R Rk Rk J M).restrictScalars R) ≪≫ₗ
      (TensorProduct.comm R J M)
  let eR : Mk ⊗[Rk] Rk ≃ₗ[R] M ⊗[R] Rk :=
    ((TensorProduct.comm Rk Mk Rk).restrictScalars R) ≪≫ₗ
      ((AlgebraTensorModule.cancelBaseChange R Rk Rk Rk M).restrictScalars R) ≪≫ₗ
      (TensorProduct.comm R Rk M)
  let πR : R →ₗ[R] Rk := (Ideal.Quotient.mkₐ R (P ^ k)).toLinearMap
  have hcomm : ∀ z : M ⊗[R] I,
      J.subtype.lTensor Mk (eJ.symm (π.lTensor M z)) =
        eR.symm (πR.lTensor M (I.subtype.lTensor M z)) := by
    intro z
    refine TensorProduct.induction_on z
      (by rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero])
      (fun m a => ?_)
      (fun u v hu hv => by rw [map_add, map_add, map_add, hu, hv, map_add, map_add, map_add])
    simp only [eJ, eR, π, πR, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.restrictScalars_symm_apply, LinearMap.lTensor_tmul,
      TensorProduct.comm_symm_tmul, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    rfl
  have hinj_k : Function.Injective (J.subtype.lTensor Mk) :=
    Module.Flat.iff_lTensor_injective'.mp hflat_k J
  have hπx : π.lTensor M x = 0 := by
    apply eJ.symm.injective
    apply hinj_k
    rw [hcomm x, hx, map_zero, map_zero, map_zero, map_zero]
  have hl_exact : Function.Exact (K.subtype.lTensor M) (π.lTensor M) :=
    lTensor_exact M h_exact hπ_surj
  obtain ⟨y, hy⟩ := hl_exact x |>.mp hπx
  rw [← hy]
  refine TensorProduct.induction_on y (by rw [map_zero]; exact Submodule.zero_mem _) (fun m a => ?_)
    (fun u v hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv)
  simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype]
  have ha_ker : qk a.1.1 = 0 := by
    have := a.2
    rw [LinearMap.mem_ker] at this
    exact congrArg Subtype.val this
  have ha_Pk : a.1.1 ∈ P ^ k := Ideal.Quotient.eq_zero_iff_mem.mp ha_ker
  have ha_PnI : a.1.1 ∈ P ^ n • I := hAR ⟨a.1.2, ha_Pk⟩
  have hmem_Pn : ∀ r ∈ P ^ n • I,
      ∃ hr : r ∈ I, m ⊗ₜ[R] (⟨r, hr⟩ : I) ∈
        P ^ n • (⊤ : Submodule R (M ⊗[R] I)) := by
    intro r hr
    refine Submodule.smul_induction_on hr (fun p hp b hb => ?_) (fun r₁ r₂ h₁ h₂ => ?_)
    · refine ⟨I.smul_mem p hb, ?_⟩
      have : (⟨p • b, I.smul_mem p hb⟩ : I) = p • (⟨b, hb⟩ : I) := rfl
      rw [this, tmul_smul]
      exact Submodule.smul_mem_smul hp Submodule.mem_top
    · rcases h₁ with ⟨hr₁, h₁⟩
      rcases h₂ with ⟨hr₂, h₂⟩
      refine ⟨I.add_mem hr₁ hr₂, ?_⟩
      have : (⟨r₁ + r₂, I.add_mem hr₁ hr₂⟩ : I) = ⟨r₁, hr₁⟩ + ⟨r₂, hr₂⟩ := rfl
      rw [this, tmul_add]
      exact Submodule.add_mem _ h₁ h₂
  obtain ⟨_, hmem⟩ := hmem_Pn a.1.1 ha_PnI
  exact hmem

/--
Suppose that $(R, \mathfrak{P})$ is a local Noetherian ring,
and let $(S, \mathfrak{Q})$ be a local Noetherian $R$-algebra such that $\mathfrak{P}S \subseteq \mathfrak{Q}$.
If $M$ is a finitely generated $S$-module, show that $M$ is flat as an $R$-module
if $M / \mathfrak{P}^n M$ is flat as an $R / \mathfrak{P}^n$-module for every $n$.-/
theorem flat_of_flat_over_quotient (R S : Type) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S]
    (h_map : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ≤ IsLocalRing.maximalIdeal S)
    (M : Type) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M] [Module.Finite S M]
    (h_flat_quotient : ∀ (n : ℕ), Module.Flat (R ⧸ (IsLocalRing.maximalIdeal R) ^ n) ((R ⧸ (IsLocalRing.maximalIdeal R) ^ n) ⊗[R] M)) :
    Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_injective]
  intro I hI
  rw [injective_iff_map_eq_zero]
  intro x hx
  haveI : Module.Finite S (M ⊗[R] I) := finite_tensorProduct_of_fg I hI
  set P := IsLocalRing.maximalIdeal R
  set Q := IsLocalRing.maximalIdeal S
  have hkrull : (⨅ n : ℕ, Q ^ n • (⊤ : Submodule S (M ⊗[R] I))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing Q (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  suffices hmem_all : ∀ n : ℕ, x ∈ Q ^ n • (⊤ : Submodule S (M ⊗[R] I)) by
    have hx_bot : x ∈ (⊥ : Submodule S (M ⊗[R] I)) := by
      rw [← hkrull, Submodule.mem_iInf]
      exact hmem_all
    exact (Submodule.mem_bot S).mp hx_bot
  intro n
  suffices hx_Pn : x ∈ P ^ n • (⊤ : Submodule R (M ⊗[R] I)) by
    have hmap_pow : Ideal.map (algebraMap R S) (P ^ n) ≤ Q ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono h_map n
    refine Submodule.smul_induction_on hx_Pn (fun r hr y _ => ?_)
      (fun u v hu hv => Submodule.add_mem _ hu hv)
    rw [← algebraMap_smul S r y]
    exact Submodule.smul_mem_smul (hmap_pow (Ideal.mem_map_of_mem _ hr)) Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul P (M := R) I
  set k := n + c
  have hAR : I ⊓ P ^ k ≤ P ^ n • I := by
    have h1 := hc k (Nat.le_add_left c n)
    have hk_sub : k - c = n := Nat.add_sub_cancel n c
    rw [hk_sub] at h1
    have htop : P ^ k • (⊤ : Ideal R) = P ^ k := by
      rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    rw [htop] at h1
    rw [inf_comm, h1]
    exact smul_mono_right (P ^ n) inf_le_right
  exact mem_pow_smul_top_of_ker_quot P I n k hAR (h_flat_quotient k) x hx
