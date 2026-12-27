import Mathlib

open IntermediateField RatFunc

private lemma isGalois_artin_schreier_deg4
    (k F K : Type*) [Field k] [Fintype k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    (hkcard : Fintype.card k = 4) (h2k : (2 : k) = 0)
    (t : K) (aF : F) (haF : algebraMap F K aF = t ^ 4 + t)
    (hgen : ∀ A : Subalgebra F K, t ∈ A → (∀ z ∈ A, z⁻¹ ∈ A) → A = ⊤) :
    IsGalois F K := by
  classical
  have hc4_add : ∀ c : k, c ^ 4 + c = 0 := by
    intro c
    have hc4 : c ^ 4 = c := by
      simpa [hkcard] using FiniteField.pow_card c
    rw [hc4]
    calc
      c + c = (2 : k) * c := by ring
      _ = 0 := by rw [h2k, zero_mul]
  have h2K : (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap k K) 2, h2k, map_zero]
  have h2F : (2 : F) = 0 := by
    rw [← map_ofNat (algebraMap k F) 2, h2k, map_zero]
  let p : Polynomial F := Polynomial.X ^ 4 + Polynomial.X - Polynomial.C aF
  have hp_deg : p.natDegree = 4 := by
    have hlt : (Polynomial.X - Polynomial.C aF : Polynomial F).natDegree <
        (Polynomial.X ^ 4 : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (Polynomial.X - Polynomial.C aF : Polynomial F).natDegree ≤ 1 := by
        calc
          (Polynomial.X - Polynomial.C aF : Polynomial F).natDegree
              ≤ max (Polynomial.X : Polynomial F).natDegree
                (Polynomial.C aF : Polynomial F).natDegree := Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by simp [Polynomial.natDegree_X, Polynomial.natDegree_C]
      omega
    have heq : p = Polynomial.X ^ 4 + (Polynomial.X - Polynomial.C aF) := by
      dsimp only [p]
      ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp_deg
    norm_num at hp_deg
  have hp_sep : p.Separable := by
    have h4F : ((4 : ℕ) : F) = 0 := by
      calc
        ((4 : ℕ) : F) = (2 : F) * (2 : F) := by norm_num
        _ = 0 := by rw [h2F, zero_mul]
    have hderiv : Polynomial.derivative p = 1 := by
      dsimp only [p]
      rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_C, h4F, map_zero, zero_mul, zero_add,
        sub_zero]
    show IsCoprime p (Polynomial.derivative p)
    rw [hderiv]
    exact isCoprime_one_right
  have hq_eq : p.map (algebraMap F K) =
      Polynomial.X ^ 4 + Polynomial.X - Polynomial.C (t ^ 4 + t) := by
    dsimp only [p]
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, haF]
  have hq_deg : (p.map (algebraMap F K)).natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hp_deg]
  have hq_ne : p.map (algebraMap F K) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hq_deg
    norm_num at hq_deg
  have hroot_shift : ∀ c : k,
      Polynomial.IsRoot (p.map (algebraMap F K)) (t + algebraMap k K c) := by
    intro c
    rw [Polynomial.IsRoot, hq_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    have hadd4 : (t + algebraMap k K c) ^ 4 =
        t ^ 4 + (algebraMap k K c) ^ 4 := by
      calc
        (t + algebraMap k K c) ^ 4
            = t ^ 4 + (algebraMap k K c) ^ 4 +
              (2 : K) * (2 * t ^ 3 * algebraMap k K c +
                3 * t ^ 2 * (algebraMap k K c) ^ 2 +
                2 * t * (algebraMap k K c) ^ 3) := by ring
        _ = t ^ 4 + (algebraMap k K c) ^ 4 := by rw [h2K, zero_mul, add_zero]
    rw [hadd4]
    have hc4 : (algebraMap k K c) ^ 4 + algebraMap k K c = 0 := by
      rw [← map_pow, ← map_add, hc4_add c, map_zero]
    calc
      t ^ 4 + (algebraMap k K c) ^ 4 + (t + algebraMap k K c) - (t ^ 4 + t)
          = (algebraMap k K c) ^ 4 + algebraMap k K c := by ring
      _ = 0 := hc4
  haveI : Polynomial.IsSplittingField F K p := by
    refine Polynomial.IsSplittingField.mk ?_ ?_
    · rw [← Polynomial.splits_id_iff_splits, Polynomial.splits_iff_card_roots]
      let S : Finset K := Finset.univ.image (fun c : k => t + algebraMap k K c)
      have hScard : S.card = 4 := by
        rw [Finset.card_image_of_injective]
        · exact hkcard
        · intro c₁ c₂ h
          exact (algebraMap k K).injective (add_left_cancel h)
      have hSsub : S.val ≤ (p.map (algebraMap F K)).roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro r hr
        rw [Finset.mem_val, Finset.mem_image] at hr
        rcases hr with ⟨c, _, rfl⟩
        rw [Polynomial.mem_roots hq_ne]
        exact hroot_shift c
      have hle : 4 ≤ (p.map (algebraMap F K)).roots.card := by
        rw [← hScard]
        exact Multiset.card_le_card hSsub
      have hge : (p.map (algebraMap F K)).roots.card ≤ 4 := by
        rw [← hq_deg]
        exact Polynomial.card_roots' _
      omega
    · let A : Subalgebra F K := Algebra.adjoin F (p.rootSet K)
      have ht_root : t ∈ p.rootSet K := by
        rw [Polynomial.mem_rootSet_of_ne hp_ne]
        have h0 := hroot_shift 0
        rw [map_zero, add_zero] at h0
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact h0
      have ht_mem : t ∈ A := Algebra.subset_adjoin ht_root
      have hA_int : ∀ z ∈ A, IsIntegral F z := by
        intro z hz
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
        · intro r hr
          rw [Polynomial.mem_rootSet_of_ne hp_ne] at hr
          exact IsAlgebraic.isIntegral ⟨p, hp_ne, hr⟩
        · intro c
          exact isIntegral_algebraMap
        · intro x y _ _ hx hy
          exact hx.add hy
        · intro x y _ _ hx hy
          exact hx.mul hy
      have hinv_of_poly : ∀ d : ℕ, ∀ f : Polynomial F, f.natDegree = d → f ≠ 0 →
          ∀ z ∈ A, z ≠ 0 → Polynomial.aeval z f = 0 → z⁻¹ ∈ A := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro f hfd hf0 z hz hz0 hzf
          by_cases hc0 : f.coeff 0 = 0
          · have hX : Polynomial.X * f.divX = f := by
              have := Polynomial.X_mul_divX_add f
              rw [hc0, map_zero, add_zero] at this
              exact this
            have hdiv0 : f.divX ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hX
              exact hf0 hX.symm
            have hdiv_eval : Polynomial.aeval z f.divX = 0 := by
              have : z * Polynomial.aeval z f.divX = 0 := by
                have h1 := congrArg (Polynomial.aeval z) hX
                rw [map_mul, Polynomial.aeval_X, hzf] at h1
                exact h1
              exact (mul_eq_zero.mp this).resolve_left hz0
            have hlt : f.divX.natDegree < d := by
              have hdeg : f.natDegree = f.divX.natDegree + 1 := by
                conv_lhs => rw [← hX]
                exact Polynomial.natDegree_X_mul hdiv0
              omega
            exact ih f.divX.natDegree hlt f.divX rfl hdiv0 z hz hz0 hdiv_eval
          · have hsum : z * Polynomial.aeval z f.divX + algebraMap F K (f.coeff 0) = 0 := by
              have h1 := congrArg (Polynomial.aeval z) (Polynomial.X_mul_divX_add f)
              rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hzf] at h1
              exact h1
            have hc0' : algebraMap F K (f.coeff 0) ≠ 0 := by
              intro h0
              exact hc0 ((algebraMap F K).injective (by rw [h0, map_zero]))
            have hinv_eq : z⁻¹ = -(algebraMap F K (f.coeff 0))⁻¹ * Polynomial.aeval z f.divX := by
              apply inv_eq_of_mul_eq_one_right
              have hzm : z * Polynomial.aeval z f.divX = -algebraMap F K (f.coeff 0) :=
                eq_neg_of_add_eq_zero_left hsum
              calc
                z * (-(algebraMap F K (f.coeff 0))⁻¹ * Polynomial.aeval z f.divX)
                    = -(algebraMap F K (f.coeff 0))⁻¹ * (z * Polynomial.aeval z f.divX) := by ring
                _ = -(algebraMap F K (f.coeff 0))⁻¹ * (-algebraMap F K (f.coeff 0)) := by rw [hzm]
                _ = (algebraMap F K (f.coeff 0))⁻¹ * algebraMap F K (f.coeff 0) := by ring
                _ = 1 := inv_mul_cancel₀ hc0'
            rw [hinv_eq, ← map_inv₀, ← map_neg]
            have haeval_mem : ∀ g : Polynomial F, Polynomial.aeval z g ∈ A := by
              intro g
              induction g using Polynomial.induction_on' with
              | h_add g₁ g₂ hg₁ hg₂ => rw [map_add]; exact A.add_mem hg₁ hg₂
              | h_monomial n c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
                  Polynomial.aeval_C, Polynomial.aeval_X]
                exact A.mul_mem (A.algebraMap_mem c) (A.pow_mem hz n)
            exact A.mul_mem (A.algebraMap_mem _) (haeval_mem f.divX)
      have hA_inv : ∀ z ∈ A, z⁻¹ ∈ A := by
        intro z hz
        by_cases hz0 : z = 0
        · rw [hz0, inv_zero]
          exact A.zero_mem
        · rcases hA_int z hz with ⟨f, hf_monic, hf_eval⟩
          exact hinv_of_poly f.natDegree f rfl hf_monic.ne_zero z hz hz0 hf_eval
      exact hgen A ht_mem hA_inv
  exact IsGalois.of_separable_splitting_field (p := p) hp_sep

private lemma isGalois_ratFunc_adjoin_X_pow_four_add_X (k : Type*) [Field k] [Fintype k]
    (hkcard : Fintype.card k = 4) (h2k : (2 : k) = 0) :
    IsGalois k⟮(X ^ 4 + X : RatFunc k)⟯ (RatFunc k) := by
  refine isGalois_artin_schreier_deg4 k k⟮(X ^ 4 + X : RatFunc k)⟯ (RatFunc k)
    hkcard h2k RatFunc.X ⟨X ^ 4 + X, IntermediateField.mem_adjoin_simple_self _ _⟩ rfl ?_
  intro A hX hinv
  have hpoly : ∀ f : Polynomial k, algebraMap (Polynomial k) (RatFunc k) f ∈ A := by
    intro f
    induction f using Polynomial.induction_on' with
    | h_add f g hf hg =>
      rw [map_add]
      exact A.add_mem hf hg
    | h_monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_eq_C, RatFunc.algebraMap_X]
      have hc : algebraMap k (RatFunc k) c ∈ A := by
        rw [IsScalarTower.algebraMap_apply k k⟮(X ^ 4 + X : RatFunc k)⟯ (RatFunc k)]
        exact A.algebraMap_mem _
      exact A.mul_mem hc (A.pow_mem hX n)
  rw [eq_top_iff]
  intro x _
  rcases IsFractionRing.div_surjective (A := Polynomial k) x with ⟨f, g, _, rfl⟩
  rw [div_eq_mul_inv]
  exact A.mul_mem (hpoly f) (hinv _ (hpoly g))

/-- Let $\mathbb{F}_4$ be the field with $4$ elements, $t$ a transcendental over $\mathbb{F}_4$,
and $F =\mathbb{F}_4(t^4 + t)$ and $K =\mathbb{F}_4(t)$. Show that $K$ is Galois over $F$. -/
theorem isGalois_galoisField_adjoin_X_pow_four_add_X :
    IsGalois (GaloisField 2 2)⟮(X ^ 4 + X : RatFunc (GaloisField 2 2))⟯
    (RatFunc (GaloisField 2 2)) := by
  haveI : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero _ _
  exact isGalois_ratFunc_adjoin_X_pow_four_add_X (GaloisField 2 2) hcard h2
