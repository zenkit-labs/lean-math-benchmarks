import Mathlib

open IntermediateField

private lemma coeff_aeval_X_pow_mul_X_pow {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (P : Polynomial K) {i i₀ : ℕ} (hi : i < n) (hi₀ : i₀ < n) (k : ℕ) :
    (Polynomial.aeval (Polynomial.X ^ n : Polynomial K) P * Polynomial.X ^ i).coeff (n * k + i₀) =
      if i = i₀ then P.coeff k else 0 := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Polynomial.algebraMap_eq, ← pow_mul, Finset.sum_mul, mul_assoc, ← pow_add,
    Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h_eq
  · subst h_eq
    have hiff : ∀ j : ℕ, n * k + i = n * j + i ↔ j = k := by
      intro j
      constructor
      · intro h
        have h1 : n * k = n * j := Nat.add_right_cancel h
        exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) h1).symm
      · rintro rfl; rfl
    simp_rw [hiff]
    by_cases hk : k < P.natDegree + 1
    · simp [Finset.mem_range, hk]
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro j hj
        rw [Finset.mem_range] at hj
        simp [show j ≠ k by omega]
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro h
    have hmod := congr_arg (· % n) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi₀] at hmod
    exact h_eq hmod.symm

private lemma aeval_X_pow_injective {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (Polynomial.aeval (Polynomial.X ^ n : Polynomial K) :
      Polynomial K →ₐ[K] Polynomial K) := by
  intro P Q hPQ
  ext k
  have h1 := coeff_aeval_X_pow_mul_X_pow hn P (by omega : 0 < n) (by omega : 0 < n) k
  have h2 := coeff_aeval_X_pow_mul_X_pow hn Q (by omega : 0 < n) (by omega : 0 < n) k
  simp only [pow_zero, mul_one, add_zero, ↓reduceIte] at h1 h2
  rw [← h1, ← h2, hPQ]

private lemma ratFunc_X_ne_zero (K : Type*) [Field K] : (RatFunc.X : RatFunc K) ≠ 0 := by
  intro h
  rw [← RatFunc.algebraMap_X] at h
  have h0 : (Polynomial.X : Polynomial K) = 0 :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h)
  exact Polynomial.X_ne_zero h0

private lemma exists_num_denom_comp_of_mem_adjoin_X_pow {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {x : RatFunc K} (hx : x ∈ K⟮(RatFunc.X ^ n : RatFunc K)⟯) :
    ∃ P Q : Polynomial K, Q ≠ 0 ∧
      x = algebraMap (Polynomial K) (RatFunc K) (Polynomial.aeval (Polynomial.X ^ n) P) /
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.aeval (Polynomial.X ^ n) Q) := by
  let ψ_poly : Polynomial K →+* RatFunc K :=
    (algebraMap (Polynomial K) (RatFunc K)).comp
      (Polynomial.aeval (Polynomial.X ^ n : Polynomial K)).toRingHom
  have hψ_inj : Function.Injective ψ_poly :=
    (IsFractionRing.injective (Polynomial K) (RatFunc K)).comp (aeval_X_pow_injective hn)
  let ψ_ring : RatFunc K →+* RatFunc K := IsFractionRing.lift hψ_inj
  let ψ : RatFunc K →ₐ[K] RatFunc K :=
    { ψ_ring with
      commutes' := fun c => by
        change IsFractionRing.lift hψ_inj (algebraMap K (RatFunc K) c) = algebraMap K (RatFunc K) c
        rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
        rw [IsFractionRing.lift_algebraMap]
        simp [ψ_poly, RatFunc.algebraMap_C] }
  have hψ_X : ψ RatFunc.X = RatFunc.X ^ n := by
    change IsFractionRing.lift hψ_inj RatFunc.X = RatFunc.X ^ n
    rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    simp [ψ_poly, map_pow, RatFunc.algebraMap_X]
  have hle : K⟮(RatFunc.X ^ n : RatFunc K)⟯ ≤ ψ.fieldRange := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨RatFunc.X, hψ_X⟩
  obtain ⟨r, hr⟩ := hle hx
  refine ⟨r.num, r.denom, RatFunc.denom_ne_zero r, ?_⟩
  conv_lhs => rw [← hr, ← RatFunc.num_div_denom r]
  rw [map_div₀]
  change IsFractionRing.lift hψ_inj (algebraMap _ _ r.num) /
      IsFractionRing.lift hψ_inj (algebraMap _ _ r.denom) = _
  simp only [IsFractionRing.lift_algebraMap]
  rfl

private lemma aeval_X_eq_zero_imp_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (g : Polynomial K⟮(RatFunc.X ^ n : RatFunc K)⟯)
    (hdeg : g.natDegree < n)
    (hroot : Polynomial.aeval (RatFunc.X : RatFunc K) g = 0) : g = 0 := by
  let F := K⟮(RatFunc.X ^ n : RatFunc K)⟯
  have hrep : ∀ i : ℕ, ∃ P Q : Polynomial K, Q ≠ 0 ∧
      ((g.coeff i : F) : RatFunc K) =
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.aeval (Polynomial.X ^ n) P) /
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.aeval (Polynomial.X ^ n) Q) :=
    fun i => exists_num_denom_comp_of_mem_adjoin_X_pow hn (g.coeff i).2
  choose P Q hQ hcoeff using hrep
  let D : Polynomial K := ∏ j ∈ Finset.range n, Q j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hQ j)
  let A : ℕ → Polynomial K := fun i => P i * ∏ j ∈ (Finset.range n).erase i, Q j
  have hsum_zero :
      ∑ i ∈ Finset.range n, ((g.coeff i : F) : RatFunc K) * (RatFunc.X : RatFunc K) ^ i = 0 := by
    have h1 := congr_arg (Polynomial.aeval (RatFunc.X : RatFunc K))
      (Polynomial.as_sum_range' g n hdeg)
    simp only [hroot, map_sum, Polynomial.aeval_monomial, Algebra.smul_def] at h1
    exact h1.symm
  have hmul_eq : ∀ i ∈ Finset.range n,
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.aeval (Polynomial.X ^ n) D) *
        (((g.coeff i : F) : RatFunc K) * (RatFunc.X : RatFunc K) ^ i) =
      algebraMap (Polynomial K) (RatFunc K)
        (Polynomial.aeval (Polynomial.X ^ n) (A i) * Polynomial.X ^ i) := by
    intro i hi
    have hQi_ne : algebraMap (Polynomial K) (RatFunc K)
        (Polynomial.aeval (Polynomial.X ^ n) (Q i)) ≠ 0 := by
      intro h0
      have h1 : Polynomial.aeval (Polynomial.X ^ n) (Q i) = 0 :=
        IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h0)
      have h2 : Q i = 0 := aeval_X_pow_injective hn (by simpa using h1)
      exact hQ i h2
    have hD_split : D = Q i * ∏ j ∈ (Finset.range n).erase i, Q j :=
      (Finset.mul_prod_erase (Finset.range n) Q hi).symm
    rw [hcoeff i, hD_split]
    simp only [map_mul, map_pow, RatFunc.algebraMap_X, A]
    field_simp [hQi_ne]
    ring
  have hpoly_zero :
      algebraMap (Polynomial K) (RatFunc K)
        (∑ i ∈ Finset.range n, Polynomial.aeval (Polynomial.X ^ n) (A i) * Polynomial.X ^ i) = 0 := by
    rw [map_sum]
    calc
      ∑ i ∈ Finset.range n, algebraMap (Polynomial K) (RatFunc K)
          (Polynomial.aeval (Polynomial.X ^ n) (A i) * Polynomial.X ^ i)
        = ∑ i ∈ Finset.range n,
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.aeval (Polynomial.X ^ n) D) *
              (((g.coeff i : F) : RatFunc K) * (RatFunc.X : RatFunc K) ^ i) :=
          Finset.sum_congr rfl (fun i hi => (hmul_eq i hi).symm)
      _ = algebraMap (Polynomial K) (RatFunc K) (Polynomial.aeval (Polynomial.X ^ n) D) *
            ∑ i ∈ Finset.range n, ((g.coeff i : F) : RatFunc K) * (RatFunc.X : RatFunc K) ^ i := by
          rw [← Finset.mul_sum]
      _ = 0 := by rw [hsum_zero, mul_zero]
  have hpoly : ∑ i ∈ Finset.range n,
      Polynomial.aeval (Polynomial.X ^ n) (A i) * Polynomial.X ^ i = 0 :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using hpoly_zero)
  have hA_zero : ∀ i < n, A i = 0 := by
    intro i₀ hi₀
    ext k
    have hc := congr_arg (fun p : Polynomial K => p.coeff (n * k + i₀)) hpoly
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_zero] at hc
    have hterm : ∑ i ∈ Finset.range n,
        (Polynomial.aeval (Polynomial.X ^ n) (A i) * Polynomial.X ^ i).coeff (n * k + i₀) =
        (A i₀).coeff k := by
      calc
        ∑ i ∈ Finset.range n,
            (Polynomial.aeval (Polynomial.X ^ n) (A i) * Polynomial.X ^ i).coeff (n * k + i₀)
          = ∑ i ∈ Finset.range n, if i = i₀ then (A i).coeff k else 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mem_range] at hi
            exact coeff_aeval_X_pow_mul_X_pow hn (A i) hi hi₀ k
        _ = (A i₀).coeff k := by simp [Finset.mem_range, hi₀]
    rw [hterm] at hc
    exact hc
  apply Polynomial.ext
  intro i
  simp only [Polynomial.coeff_zero]
  by_cases hi : i < n
  · have hAi : P i * ∏ j ∈ (Finset.range n).erase i, Q j = 0 := hA_zero i hi
    have hprod_ne : (∏ j ∈ (Finset.range n).erase i, Q j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hQ j)
    have hPi : P i = 0 := (mul_eq_zero.mp hAi).resolve_right hprod_ne
    apply Subtype.ext
    change ((g.coeff i : F) : RatFunc K) = 0
    rw [hcoeff i, hPi]
    simp
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma minpoly_ratFunc_X {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    minpoly K⟮(RatFunc.X ^ n : RatFunc K)⟯ (RatFunc.X : RatFunc K) =
      Polynomial.X ^ n - Polynomial.C ⟨RatFunc.X ^ n, mem_adjoin_simple_self K _⟩ := by
  let F := K⟮(RatFunc.X ^ n : RatFunc K)⟯
  let a : F := ⟨RatFunc.X ^ n, mem_adjoin_simple_self K _⟩
  let f : Polynomial F := Polynomial.X ^ n - Polynomial.C a
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C a (by omega)
  have hf_root : Polynomial.aeval (RatFunc.X : RatFunc K) f = 0 := by
    simp [f, a]
  have ht_int : IsIntegral F (RatFunc.X : RatFunc K) := ⟨f, hf_monic, hf_root⟩
  have hdvd : minpoly F (RatFunc.X : RatFunc K) ∣ f := minpoly.dvd F _ hf_root
  have hdeg_ge : n ≤ (minpoly F (RatFunc.X : RatFunc K)).natDegree := by
    by_contra hlt
    push_neg at hlt
    exact minpoly.ne_zero ht_int (aeval_X_eq_zero_imp_eq_zero hn _ hlt (minpoly.aeval F _))
  have hdeg_le : (minpoly F (RatFunc.X : RatFunc K)).natDegree ≤ f.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hf_monic.ne_zero
  have hf_deg : f.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  have hdeg_le_min : f.natDegree ≤ (minpoly F (RatFunc.X : RatFunc K)).natDegree := by omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic ht_int) hf_monic hdvd hdeg_le_min).symm

private lemma ratFunc_eq_C_of_pow_eq_one {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {z : RatFunc K} (hz : z ^ n = 1) : ∃ c : K, RatFunc.C c = z ∧ c ^ n = 1 := by
  set P := z.num
  set Q := z.denom
  have hQ : Q ≠ 0 := RatFunc.denom_ne_zero z
  have hQa : algebraMap (Polynomial K) (RatFunc K) Q ≠ 0 := by
    intro h0
    exact hQ (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h0))
  have hdiv : algebraMap (Polynomial K) (RatFunc K) P /
      algebraMap (Polynomial K) (RatFunc K) Q = z := RatFunc.num_div_denom z
  have hpow : (algebraMap (Polynomial K) (RatFunc K) P /
      algebraMap (Polynomial K) (RatFunc K) Q) ^ n = 1 := by rw [hdiv, hz]
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero n hQa), ← map_pow, ← map_pow] at hpow
  have hPQ : P ^ n = Q ^ n := IsFractionRing.injective (Polynomial K) (RatFunc K) hpow
  have hcop : IsCoprime P Q := RatFunc.isCoprime_num_denom z
  have hunitP : IsUnit P := by
    have hcop1 : IsCoprime P (Q ^ n) := hcop.pow_right
    have hdvd : P ∣ Q ^ n := by rw [← hPQ]; exact dvd_pow_self P (by omega)
    rcases hcop1 with ⟨u, v, huv⟩
    rcases hdvd with ⟨w, hw⟩
    rw [hw] at huv
    exact isUnit_of_mul_eq_one P (u + v * w) (by linear_combination huv)
  have hunitQ : IsUnit Q := by
    have hcop2 : IsCoprime Q (P ^ n) := hcop.symm.pow_right
    have hdvd : Q ∣ P ^ n := by rw [hPQ]; exact dvd_pow_self Q (by omega)
    rcases hcop2 with ⟨u, v, huv⟩
    rcases hdvd with ⟨w, hw⟩
    rw [hw] at huv
    exact isUnit_of_mul_eq_one Q (u + v * w) (by linear_combination huv)
  obtain ⟨c₁, _, hc₁⟩ := Polynomial.isUnit_iff.mp hunitP
  obtain ⟨c₂, _, hc₂⟩ := Polynomial.isUnit_iff.mp hunitQ
  refine ⟨c₁ / c₂, ?_, ?_⟩
  · rw [← hdiv, ← hc₁, ← hc₂, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀]
  · have hC : RatFunc.C ((c₁ / c₂) ^ n) = RatFunc.C 1 := by
      rw [map_pow, map_div₀, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C,
        hc₁, hc₂, hdiv, hz, map_one]
    exact (RatFunc.C : K →+* RatFunc K).injective hC

private lemma adjoin_ratFunc_X_eq_top (K : Type*) [Field K] (n : ℕ) :
    (IntermediateField.adjoin K⟮(RatFunc.X ^ n : RatFunc K)⟯ {(RatFunc.X : RatFunc K)} :
      IntermediateField K⟮(RatFunc.X ^ n : RatFunc K)⟯ (RatFunc K)) = ⊤ := by
  let F := K⟮(RatFunc.X ^ n : RatFunc K)⟯
  let L := IntermediateField.adjoin F {(RatFunc.X : RatFunc K)}
  rw [eq_top_iff]
  intro x _
  have hpoly : ∀ P : Polynomial K, algebraMap (Polynomial K) (RatFunc K) P ∈ L := by
    intro P
    induction P using Polynomial.induction_on' with
    | h_add p q hp hq =>
      rw [map_add]
      exact L.add_mem hp hq
    | h_monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      apply L.mul_mem
      · have hc : RatFunc.C c ∈ F := F.algebraMap_mem c
        exact L.algebraMap_mem ⟨RatFunc.C c, hc⟩
      · exact L.pow_mem (IntermediateField.subset_adjoin F _ (Set.mem_singleton _)) k
  rw [← RatFunc.num_div_denom x]
  exact L.div_mem (hpoly x.num) (hpoly x.denom)

private lemma isGalois_X_pow_iff_dvd_card_sub_one
    {K : Type*} [Field K] [Fintype K] {p m n : ℕ} [Fact p.Prime] [CharP K p]
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hK_card : Fintype.card K = p ^ m) :
    IsGalois K⟮(RatFunc.X ^ n : RatFunc K)⟯ (RatFunc K) ↔ n ∣ p ^ m - 1 := by
  classical
  let t : RatFunc K := RatFunc.X
  let F : IntermediateField K (RatFunc K) := K⟮(t ^ n : RatFunc K)⟯
  let a : F := ⟨t ^ n, mem_adjoin_simple_self K (t ^ n)⟩
  let f : Polynomial F := Polynomial.X ^ n - Polynomial.C a
  haveI : NeZero n := ⟨by omega⟩
  have hp_prime : p.Prime := Fact.out
  have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp_prime.pos
  have hK_units_card : Fintype.card Kˣ = p ^ m - 1 := by
    rw [Fintype.card_units, hK_card]
  have ht_ne : t ≠ 0 := ratFunc_X_ne_zero K
  have ha_ne : a ≠ 0 := by
    intro ha0
    have : (a : RatFunc K) = 0 := congr_arg Subtype.val ha0
    exact pow_ne_zero n ht_ne this
  have hmin : minpoly F t = f := minpoly_ratFunc_X hn
  have hf_map : f.map (algebraMap F (RatFunc K)) = Polynomial.X ^ n - Polynomial.C (t ^ n) := by
    simp [f, a]
  constructor
  · intro hgal
    have hsplit : f.Splits (algebraMap F (RatFunc K)) := by
      rw [← hmin]; exact IsGalois.splits F t
    have hsep : f.Separable := by
      rw [← hmin]; exact IsGalois.separable F t
    let fE := f.map (algebraMap F (RatFunc K))
    have hfE_sep : fE.Separable := hsep.map
    have hfE_nodup : fE.roots.Nodup := Polynomial.nodup_roots hfE_sep
    have hfE_card : fE.roots.card = n := by
      have h1 : fE.Splits (RingHom.id (RatFunc K)) :=
        (Polynomial.splits_map_iff (algebraMap F (RatFunc K)) (RingHom.id (RatFunc K))).mpr
          (by simpa using hsplit)
      rw [Polynomial.splits_iff_card_roots.mp h1,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F (RatFunc K)).injective]
      exact Polynomial.natDegree_X_pow_sub_C
    let S : Finset (RatFunc K) := fE.roots.toFinset
    have hS_card : S.card = n := by
      rw [Multiset.toFinset_card_of_nodup hfE_nodup, hfE_card]
    have hS_root : ∀ r ∈ S, ∃ u : rootsOfUnity n K, RatFunc.C ((u : Kˣ) : K) = r / t := by
      intro r hr
      have hr_mem : r ∈ fE.roots := Multiset.mem_toFinset.mp hr
      have hr_root : fE.IsRoot r := Polynomial.isRoot_of_mem_roots hr_mem
      have hr_pow : r ^ n = t ^ n := by
        simp only [fE, hf_map, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr_root
        exact hr_root
      have hdiv_pow : (r / t) ^ n = 1 := by
        rw [div_pow, hr_pow, div_self (pow_ne_zero n ht_ne)]
      obtain ⟨c, hcC, hc_pow⟩ := ratFunc_eq_C_of_pow_eq_one hn hdiv_pow
      have hc_ne : c ≠ 0 := by
        intro hc0; rw [hc0, zero_pow (by omega)] at hc_pow; exact zero_ne_one hc_pow
      let u : Kˣ := Units.mk0 c hc_ne
      have hu : u ∈ rootsOfUnity n K := by
        rw [mem_rootsOfUnity']
        exact hc_pow
      exact ⟨⟨u, hu⟩, hcC⟩
    choose φ hφ using hS_root
    have hφ_inj : Set.InjOn (fun r : RatFunc K => if h : r ∈ S then φ r h else 1) S := by
      intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe] at hr₁ hr₂
      simp only [hr₁, hr₂, ↓reduceDIte] at heq
      have h1 := hφ r₁ hr₁
      have h2 := hφ r₂ hr₂
      rw [heq] at h1
      have hdiv_eq : r₁ / t = r₂ / t := h1.symm.trans h2
      exact (div_left_inj' ht_ne).mp hdiv_eq
    have hle_card : n ≤ Fintype.card (rootsOfUnity n K) := by
      calc n = S.card := hS_card.symm
        _ = (S.image (fun r : RatFunc K => if h : r ∈ S then φ r h else 1)).card :=
            (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ Fintype.card (rootsOfUnity n K) := Finset.card_le_univ _
    have hge_card : Fintype.card (rootsOfUnity n K) ≤ n := card_rootsOfUnity (k := n) (R := K)
    have heq_card : Fintype.card (rootsOfUnity n K) = n := le_antisymm hge_card hle_card
    have hdvd_units : Fintype.card (rootsOfUnity n K) ∣ Fintype.card Kˣ := by
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card (rootsOfUnity n K)
    rw [heq_card, hK_units_card] at hdvd_units
    exact hdvd_units
  · intro hdvd
    rw [← hK_units_card] at hdvd
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
    rw [Nat.card_eq_fintype_card] at hg
    rcases hdvd with ⟨k, hk⟩
    let ζu : Kˣ := g ^ k
    have hζu_ord : orderOf ζu = n := by
      rw [orderOf_pow, hg, hk]
      have hk_pos : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk
        · exact Nat.pos_of_ne_zero hk0
      rw [Nat.gcd_eq_right (dvd_mul_left k n), Nat.mul_div_cancel _ hk_pos]
    have hζu_prim : IsPrimitiveRoot ζu n := by
      rw [← hζu_ord]
      exact IsPrimitiveRoot.orderOf ζu
    let ζ : K := (ζu : K)
    have hζ_prim : IsPrimitiveRoot ζ n :=
      hζu_prim.map_of_injective (f := Units.coeHom K) Units.ext
    have hζE_prim : IsPrimitiveRoot (RatFunc.C ζ) n :=
      hζ_prim.map_of_injective (f := (RatFunc.C : K →+* RatFunc K))
        (RatFunc.C : K →+* RatFunc K).injective
    have hp_not_dvd : ¬ p ∣ n := by
      intro hpn
      have hd1 : p ∣ p ^ m - 1 := dvd_trans hpn ⟨k, by rw [← hK_units_card]; exact hk⟩
      have hd2 : p ∣ p ^ m := dvd_pow_self p (by omega)
      have hd3 : p ∣ 1 := by
        have hsub := Nat.dvd_sub' hd2 hd1
        rwa [Nat.sub_sub_self hpm_pos] at hsub
      exact hp_prime.not_dvd_one hd3
    have hn_ne_zero_K : (n : K) ≠ 0 := by
      intro h0
      exact hp_not_dvd ((CharP.cast_eq_zero_iff K p n).mp h0)
    have hn_ne_zero_F : (n : F) ≠ 0 := by
      intro h0
      have h1 : algebraMap K F (n : K) = 0 := by simpa using h0
      exact hn_ne_zero_K ((algebraMap K F).injective (by simpa using h1))
    have hf_sep : f.Separable := by
      rw [Polynomial.Separable]
      refine ⟨Polynomial.C (-a⁻¹), Polynomial.C (a⁻¹ * (n : F)⁻¹) * Polynomial.X, ?_⟩
      have hderiv : Polynomial.derivative f = Polynomial.C (n : F) * Polynomial.X ^ (n - 1) := by
        simp [f, Polynomial.derivative_X_pow]
      rw [hderiv]
      have hXn : Polynomial.X * Polynomial.X ^ (n - 1) = (Polynomial.X : Polynomial F) ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      change Polynomial.C (-a⁻¹) * (Polynomial.X ^ n - Polynomial.C a) +
          Polynomial.C (a⁻¹ * (n : F)⁻¹) * Polynomial.X *
            (Polynomial.C (n : F) * Polynomial.X ^ (n - 1)) = 1
      calc
        Polynomial.C (-a⁻¹) * (Polynomial.X ^ n - Polynomial.C a) +
            Polynomial.C (a⁻¹ * (n : F)⁻¹) * Polynomial.X *
              (Polynomial.C (n : F) * Polynomial.X ^ (n - 1))
          = Polynomial.C (-a⁻¹) * Polynomial.X ^ n - Polynomial.C (-a⁻¹ * a) +
              Polynomial.C (a⁻¹ * (n : F)⁻¹ * (n : F)) * (Polynomial.X * Polynomial.X ^ (n - 1)) := by
            simp only [mul_sub, map_mul]
            ring
        _ = Polynomial.C (-a⁻¹) * Polynomial.X ^ n + 1 + Polynomial.C a⁻¹ * Polynomial.X ^ n := by
            rw [hXn, neg_mul, inv_mul_cancel₀ ha_ne, mul_assoc a⁻¹, inv_mul_cancel₀ hn_ne_zero_F,
              mul_one]
            simp only [map_neg, map_one]
            ring
        _ = 1 := by
            rw [map_neg]
            ring
    have hf_split : f.Splits (algebraMap F (RatFunc K)) := by
      let fE := f.map (algebraMap F (RatFunc K))
      have hfE_ne : fE ≠ 0 := by
        change f.map (algebraMap F (RatFunc K)) ≠ 0
        rw [hf_map]
        exact Polynomial.X_pow_sub_C_ne_zero (by omega) (t ^ n)
      let roots_set : Finset (RatFunc K) :=
        (Finset.range n).image (fun i => (RatFunc.C ζ) ^ i * t)
      have h_inj : Set.InjOn (fun i => (RatFunc.C ζ) ^ i * t) (Finset.range n) := by
        intro i hi j hj heq
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        have hpow_eq : (RatFunc.C ζ) ^ i = (RatFunc.C ζ) ^ j := mul_right_cancel₀ ht_ne heq
        exact hζE_prim.pow_inj hi hj hpow_eq
      have hcard_roots_set : roots_set.card = n := by
        rw [Finset.card_image_of_injOn h_inj, Finset.card_range]
      have hsub : roots_set ⊆ fE.roots.toFinset := by
        intro r hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hfE_ne]
        rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
        change Polynomial.eval ((RatFunc.C ζ) ^ i * t) (f.map (algebraMap F (RatFunc K))) = 0
        rw [hf_map, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          mul_pow, ← pow_mul, mul_comm i n, pow_mul, hζE_prim.pow_eq_one, one_pow, one_mul,
          sub_self]
      have hle1 : n ≤ fE.roots.card := by
        calc n = roots_set.card := hcard_roots_set.symm
          _ ≤ fE.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ fE.roots.card := Multiset.toFinset_card_le _
      have hle2 : fE.roots.card ≤ fE.natDegree := Polynomial.card_roots' fE
      have hfE_deg : fE.natDegree = n := by
        change (f.map (algebraMap F (RatFunc K))).natDegree = n
        rw [hf_map]
        exact Polynomial.natDegree_X_pow_sub_C
      have hcard_eq : fE.roots.card = fE.natDegree := le_antisymm hle2 (by omega)
      have hfE_split : fE.Splits (RingHom.id (RatFunc K)) :=
        Polynomial.splits_iff_card_roots.mpr hcard_eq
      simpa [fE] using
        (Polynomial.splits_map_iff (algebraMap F (RatFunc K)) (RingHom.id (RatFunc K))).mp hfE_split
    haveI hsp : Polynomial.IsSplittingField F (RatFunc K) f := by
      refine ⟨hf_split, ?_⟩
      have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) a
      have ht_mem : t ∈ f.rootSet (RatFunc K) := by
        rw [Polynomial.mem_rootSet_of_injective (algebraMap F (RatFunc K)).injective hf_ne]
        simp [f, a]
      have ht_int : IsIntegral F t :=
        ⟨f, Polynomial.monic_X_pow_sub_C a (by omega), by simp [f, a]⟩
      have hadj_top : Algebra.adjoin F {t} = ⊤ := by
        have h1 : (IntermediateField.adjoin F {t}).toSubalgebra = Algebra.adjoin F {t} :=
          IntermediateField.adjoin_simple_toSubalgebra_of_integral ht_int
        rw [← h1, adjoin_ratFunc_X_eq_top K n]
        rfl
      rw [eq_top_iff, ← hadj_top]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ht_mem)
    exact IsGalois.of_separable_splitting_field hf_sep

/-- Let $q$ denote a power of a prime $p$. Show that the extension $\mathbb{F}_q(t^{1/n})$ over
$\mathbb{F}_q(t)$ is Galois if and only if $q \equiv 1 \bmod n$. -/
theorem isGalois_galoisField_X_pow_iff_modEq_one (p m n : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    [Fact p.Prime] :  IsGalois (GaloisField p m)⟮(RatFunc.X ^ n : RatFunc (GaloisField p m))⟯
    (RatFunc (GaloisField p m)) ↔ p ^ m ≡ 1 [MOD n] := by
  haveI : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  have hK_card : Fintype.card (GaloisField p m) = p ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m (by omega)
  have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : p.Prime).pos
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hpm_pos]
  exact isGalois_X_pow_iff_dvd_card_sub_one hn hm hK_card
