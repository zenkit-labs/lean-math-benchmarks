import Mathlib

open TensorProduct

private lemma rank_baseChange_eq_of_free
    (R S M : Type) [CommRing R] [Nontrivial R] [Field S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] :
    Module.rank S (S ⊗[R] M) = Module.rank R M := by
  let b := Module.Free.chooseBasis R M
  haveI : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  let bS := b.baseChange S
  rw [rank_eq_card_basis bS, rank_eq_card_basis b]

private lemma exists_one_tmul_residue (R M : Type) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (z : IsLocalRing.ResidueField R ⊗[R] M) :
    ∃ m : M, (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] m = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul s m =>
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective s
    refine ⟨r • m, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨mx, rfl⟩ := hx
    obtain ⟨my, rfl⟩ := hy
    exact ⟨mx + my, by rw [TensorProduct.tmul_add]⟩

private lemma finiteDimensional_of_rank_eq_nat (K V : Type) [Field K]
    [AddCommGroup V] [Module K V] {r : ℕ} (h : Module.rank K V = r) :
    FiniteDimensional K V := by
  change Module.Finite K V
  rw [← Module.rank_lt_aleph0_iff, h]
  exact Cardinal.nat_lt_aleph0 r

private lemma algebraMap_eq_zero_of_surj_rank_eq
    (R K M : Type) [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] {r : ℕ}
    (φ : (Fin r → R) →ₗ[R] M) (hsurj : Function.Surjective φ)
    (hrank : Module.rank K (K ⊗[R] M) = r)
    {v : Fin r → R} (hv : φ v = 0) (j : Fin r) :
    algebraMap R K (v j) = 0 := by
  let ψ : K ⊗[R] (Fin r → R) →ₗ[K] K ⊗[R] M := φ.baseChange K
  have hψ_surj : Function.Surjective ψ := by
    have hEq : (ψ : K ⊗[R] (Fin r → R) → K ⊗[R] M) = φ.lTensor K :=
      LinearMap.baseChange_eq_ltensor φ
    rw [hEq]
    exact LinearMap.lTensor_surjective K hsurj
  let bDom : Basis (Fin r) K (K ⊗[R] (Fin r → R)) := (Pi.basisFun R (Fin r)).baseChange K
  haveI : FiniteDimensional K (K ⊗[R] (Fin r → R)) := FiniteDimensional.of_fintype_basis bDom
  haveI : FiniteDimensional K (K ⊗[R] M) := finiteDimensional_of_rank_eq_nat K (K ⊗[R] M) hrank
  have hfin_dom : Module.finrank K (K ⊗[R] (Fin r → R)) = r := by
    rw [Module.finrank_eq_card_basis bDom, Fintype.card_fin]
  have hfin_cod : Module.finrank K (K ⊗[R] M) = r :=
    Module.finrank_eq_of_rank_eq hrank
  have hψ_inj : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_dom.trans hfin_cod.symm)).mpr
      hψ_surj
  have htv : (1 : K) ⊗ₜ[R] v = 0 := by
    apply hψ_inj
    rw [map_zero, LinearMap.baseChange_tmul, hv, TensorProduct.tmul_zero]
  have hrepr0 : bDom.repr ((1 : K) ⊗ₜ[R] v) j = 0 := by
    rw [htv, map_zero]
    rfl
  rw [Basis.baseChange_repr_tmul] at hrepr0
  simpa [Pi.basisFun_repr, Algebra.smul_def] using hrepr0

/--
Let $A$ be a reduced local ring with residue field $k$ and finite set $\Sigma$ of minimal primes.
For each $\mathfrak{p}\in\Sigma$, set $K(\mathfrak{p})=\mathrm{Frac}(A/\mathfrak{p})$.
Let $P$ be a finitely generated module. Show that $P$ is free of rank $r$ if and only if
$\dim_k(P\otimes_A k) = r$ and $\dim_{K(\mathfrak{p})}(P\otimes_A K(\mathfrak{p})) = r$ for each $\mathfrak{p}\in\Sigma$.-/
theorem free_of_rank_iff (R : Type) [CommRing R] [IsLocalRing R] [IsReduced R]
    (h : (minimalPrimes R).Finite) (r : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Free R M ∧ Module.rank R M = r ↔
    (Module.rank (IsLocalRing.ResidueField R) ((IsLocalRing.ResidueField R) ⊗[R] M) = r ∧
    ∀ p ∈ minimalPrimes R,
    Module.rank (FractionRing (R ⧸ p)) ((FractionRing (R ⧸ p)) ⊗[R] M) = r) := by
  have _ := h
  constructor
  · rintro ⟨hfree, hrank⟩
    refine ⟨?_, ?_⟩
    · rw [rank_baseChange_eq_of_free R (IsLocalRing.ResidueField R) M, hrank]
    · intro p hp
      haveI : p.IsPrime := Ideal.minimalPrimes_isPrime hp
      rw [rank_baseChange_eq_of_free R (FractionRing (R ⧸ p)) M, hrank]
  · rintro ⟨hk, hgen⟩
    let k := IsLocalRing.ResidueField R
    haveI : FiniteDimensional k (k ⊗[R] M) := finiteDimensional_of_rank_eq_nat k (k ⊗[R] M) hk
    have hfin_k : Module.finrank k (k ⊗[R] M) = r := Module.finrank_eq_of_rank_eq hk
    let b : Basis (Fin r) k (k ⊗[R] M) := Module.finBasisOfFinrankEq k (k ⊗[R] M) hfin_k
    have hlift : ∀ i : Fin r, ∃ m : M, (1 : k) ⊗ₜ[R] m = b i := fun i =>
      exists_one_tmul_residue R M (b i)
    choose m hm using hlift
    let φ : (Fin r → R) →ₗ[R] M :=
      { toFun := fun v => ∑ i : Fin r, v i • m i
        map_add' := fun v w => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    have hsurj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top]
      have hle : (⊤ : Submodule R M) ≤ LinearMap.range φ ⊔ (IsLocalRing.maximalIdeal R) • ⊤ := by
        intro x _
        have hrepr : (1 : k) ⊗ₜ[R] x = ∑ i : Fin r, b.repr ((1 : k) ⊗ₜ[R] x) i • b i :=
          (b.sum_repr ((1 : k) ⊗ₜ[R] x)).symm
        have hc : ∀ i : Fin r, ∃ c : R, IsLocalRing.residue R c = b.repr ((1 : k) ⊗ₜ[R] x) i :=
          fun i => IsLocalRing.residue_surjective _
        choose c hc using hc
        have hzero : (1 : k) ⊗ₜ[R] (x - φ c) = 0 := by
          rw [TensorProduct.tmul_sub]
          have hφc : (1 : k) ⊗ₜ[R] φ c = ∑ i : Fin r, b.repr ((1 : k) ⊗ₜ[R] x) i • b i := by
            dsimp [φ]
            rw [TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [TensorProduct.tmul_smul, ← hm i, ← hc i]
            change (c i • (1 : k)) ⊗ₜ[R] m i = IsLocalRing.residue R (c i) • ((1 : k) ⊗ₜ[R] m i)
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← Algebra.algebraMap_eq_smul_one]
            rfl
          rw [hφc, ← hrepr, sub_self]
        have hmem_smul : x - φ c ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M) := by
          let I := IsLocalRing.maximalIdeal R
          let e : (R ⧸ I) ⊗[R] M ≃ₗ[R] M ⧸ (I • (⊤ : Submodule R M)) :=
            TensorProduct.quotTensorEquivQuotSMul M I
          have hzero' : ((Ideal.Quotient.mk I 1 : R ⧸ I) ⊗ₜ[R] (x - φ c)) = 0 := hzero
          have h0 : e ((Ideal.Quotient.mk I 1 : R ⧸ I) ⊗ₜ[R] (x - φ c)) = 0 := by
            rw [hzero', map_zero]
          have h1 : e ((Ideal.Quotient.mk I 1 : R ⧸ I) ⊗ₜ[R] (x - φ c)) =
              Submodule.Quotient.mk (x - φ c) := by
            simpa [e] using TensorProduct.quotTensorEquivQuotSMul_mk_tmul I (1 : R) (x - φ c)
          have hq : (Submodule.Quotient.mk (x - φ c) : M ⧸ (I • (⊤ : Submodule R M))) = 0 := by
            rw [← h1]
            exact h0
          exact (Submodule.Quotient.mk_eq_zero _).mp hq
        have hx : x = φ c + (x - φ c) := by abel
        rw [hx]
        exact Submodule.add_mem_sup ⟨c, rfl⟩ hmem_smul
      have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson (⊥ : Ideal R) := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      have htop : (⊤ : Submodule R M) ≤ LinearMap.range φ :=
        Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hjac hle
      exact top_le_iff.mp htop
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      funext j
      have hmem : ∀ p ∈ minimalPrimes R, v j ∈ p := by
        intro p hp
        haveI : p.IsPrime := Ideal.minimalPrimes_isPrime hp
        have halg : algebraMap R (FractionRing (R ⧸ p)) (v j) = 0 :=
          algebraMap_eq_zero_of_surj_rank_eq R (FractionRing (R ⧸ p)) M φ hsurj (hgen p hp) hv j
        have hq0 : Ideal.Quotient.mk p (v j) = 0 := by
          apply IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p))
          rw [map_zero]
          exact halg
        exact Ideal.Quotient.eq_zero_iff_mem.mp hq0
      have hrad : v j ∈ (⊥ : Ideal R).radical := by
        rw [← Ideal.sInf_minimalPrimes]
        exact Ideal.mem_sInf.mpr hmem
      obtain ⟨n, hn⟩ := hrad
      rw [Ideal.mem_bot] at hn
      exact IsReduced.eq_zero (v j) ⟨n, hn⟩
    let e : (Fin r → R) ≃ₗ[R] M := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
    refine ⟨Module.Free.of_equiv e, ?_⟩
    rw [← e.rank_eq, rank_fun']
    simp
