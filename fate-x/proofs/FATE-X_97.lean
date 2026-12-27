import Mathlib

open scoped Polynomial

namespace FateX97

-- ============================================================
-- Module 1: Schur's Theorem (infinitely many prime divisors)
-- ============================================================

private lemma schur_prime_divisor (q : ℤ[X]) (hq : 1 ≤ q.natDegree) (B : ℕ) :
    ∃ (p : ℕ), p.Prime ∧ B < p ∧ ∃ m : ℤ, (p : ℤ) ∣ q.eval m := by
  by_cases h0 : q.eval 0 = 0
  · obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨p, hp, by omega, 0, by simp [h0]⟩
  · let c : ℤ := q.eval 0
    have hc : c ≠ 0 := h0
    let F : ℕ := B.factorial
    have hF_pos : 0 < F := Nat.factorial_pos B
    let N : ℤ := (F : ℤ) * c
    have hN : N ≠ 0 := mul_ne_zero (by exact_mod_cast hF_pos.ne') hc
    have hX_dvd : Polynomial.X ∣ (q - Polynomial.C c) := by
      have h1 : Polynomial.X - Polynomial.C (0 : ℤ) ∣ (q - Polynomial.C c) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C]
        exact sub_self _
      simpa using h1
    rcases hX_dvd with ⟨g, hg⟩
    have hq_eq : ∀ z : ℤ, q.eval z = c + z * g.eval z := by
      intro z
      have h1 := congrArg (Polynomial.eval z) hg
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at h1
      linarith
    let qN : ℤ[X] := q.comp (Polynomial.C N * Polynomial.X)
    have hqN_deg : qN.natDegree = q.natDegree := by
      have hdeg1 : (Polynomial.C N * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul hN, Polynomial.natDegree_X]
      rw [Polynomial.natDegree_comp, hdeg1, mul_one]
    have hex_k : ∃ k : ℤ, q.eval (N * k) ≠ 0 ∧ q.eval (N * k) ≠ c ∧ q.eval (N * k) ≠ -c := by
      let r₁ : ℤ[X] := qN
      let r₂ : ℤ[X] := qN - Polynomial.C c
      let r₃ : ℤ[X] := qN + Polynomial.C c
      have hr₁ : r₁ ≠ 0 := by
        intro h; dsimp only [r₁] at h; rw [h, Polynomial.natDegree_zero] at hqN_deg; omega
      have hr₂ : r₂ ≠ 0 := by
        intro h
        have hdeg : qN.natDegree = (Polynomial.C c).natDegree := by
          rw [show qN = Polynomial.C c from sub_eq_zero.mp h]
        rw [hqN_deg, Polynomial.natDegree_C] at hdeg; omega
      have hr₃ : r₃ ≠ 0 := by
        intro h
        have hdeg : qN.natDegree = (Polynomial.C (-c)).natDegree := by
          rw [show qN = Polynomial.C (-c) from by
            rw [map_neg]; exact eq_neg_of_add_eq_zero_left h]
        rw [hqN_deg, Polynomial.natDegree_C] at hdeg; omega
      let bad : Finset ℤ := r₁.roots.toFinset ∪ r₂.roots.toFinset ∪ r₃.roots.toFinset
      obtain ⟨k, hk⟩ := Infinite.exists_not_mem_finset bad
      refine ⟨k, ?_, ?_, ?_⟩
      · intro h
        apply hk
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hr₁, Polynomial.IsRoot.def]
        simpa [r₁, qN, Polynomial.eval_comp] using h
      · intro h
        apply hk
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hr₂, Polynomial.IsRoot.def]
        simpa [r₂, qN, Polynomial.eval_comp, sub_eq_zero] using h
      · intro h
        apply hk
        refine Finset.mem_union_right _ ?_
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hr₃, Polynomial.IsRoot.def]
        simp only [r₃, qN, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        linarith
    obtain ⟨k, hk0, hkc, hknc⟩ := hex_k
    let h : ℤ := 1 + (F : ℤ) * k * g.eval (N * k)
    have hqNk : q.eval (N * k) = c * h := by
      rw [hq_eq (N * k)]
      dsimp only [N, h]
      ring
    have hh_ne : h ≠ 0 ∧ h ≠ 1 ∧ h ≠ -1 := by
      refine ⟨?_, ?_, ?_⟩
      · intro hh; rw [hh, mul_zero] at hqNk; exact hk0 hqNk
      · intro hh; rw [hh, mul_one] at hqNk; exact hkc hqNk
      · intro hh; rw [hh, mul_neg_one] at hqNk; exact hknc hqNk
    have hnat_ge : 2 ≤ h.natAbs := by
      rcases hh_ne with ⟨h0', h1', hm1'⟩
      omega
    let p : ℕ := h.natAbs.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_nat : p ∣ h.natAbs := Nat.minFac_dvd h.natAbs
    have hp_dvd_h : (p : ℤ) ∣ h := Int.natCast_dvd.mpr hp_dvd_nat
    have hp_gt : B < p := by
      by_contra hnot
      have hle : p ≤ B := not_lt.mp hnot
      have hp_dvd_F : p ∣ F := Nat.dvd_factorial hp_prime.pos hle
      have hp_dvd_F' : (p : ℤ) ∣ (F : ℤ) * k * g.eval (N * k) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_dvd_F) k) _
      have hp_dvd_1 : (p : ℤ) ∣ 1 := by
        have h1 : (1 : ℤ) = h - (F : ℤ) * k * g.eval (N * k) := by dsimp only [h]; ring
        rw [h1]
        exact dvd_sub hp_dvd_h hp_dvd_F'
      have hp_le_1 : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one (Int.natCast_dvd_natCast.mp hp_dvd_1)
      exact absurd hp_prime.two_le (by omega)
    exact ⟨p, hp_prime, hp_gt, N * k, hqNk ▸ dvd_mul_of_dvd_right hp_dvd_h c⟩

-- ============================================================
-- Module 2: Countability helpers, Uncountability of ℤ_[p], & Alg-Indep points
-- ============================================================

private lemma countable_finsupp {α β : Type} [Countable α] [Countable β] [Zero β] :
    Countable (α →₀ β) := by
  classical
  let f : (α →₀ β) → Finset (α × β) := fun g => g.support.image (fun a => (a, g a))
  have hinj : Function.Injective f := by
    intro g₁ g₂ h
    ext a
    by_cases h1 : a ∈ g₁.support
    · have hmem : (a, g₁ a) ∈ f g₂ := h ▸ Finset.mem_image_of_mem _ h1
      rcases Finset.mem_image.mp hmem with ⟨a', _, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, hg⟩
      exact hg.symm
    · have hg1 : g₁ a = 0 := Finsupp.not_mem_support_iff.mp h1
      by_contra hne
      have h2 : a ∈ g₂.support := Finsupp.mem_support_iff.mpr (by rw [← hg1]; exact Ne.symm hne)
      have hmem : (a, g₂ a) ∈ f g₁ := h.symm ▸ Finset.mem_image_of_mem _ h2
      rcases Finset.mem_image.mp hmem with ⟨a', ha', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, _⟩
      exact h1 ha'
  exact hinj.countable

private lemma countable_polynomial {E : Type} [Semiring E] [Countable E] : Countable E[X] := by
  haveI : Countable (ℕ →₀ E) := countable_finsupp
  let toF : E[X] → (ℕ →₀ E) := fun p => p.toFinsupp
  have hinj : Function.Injective toF := fun _ _ h => Polynomial.toFinsupp_injective h
  exact hinj.countable

private lemma countable_mvPolynomial_fin (m : ℕ) : Countable (MvPolynomial (Fin m) ℚ) := by
  haveI : Countable (Fin m →₀ ℕ) := countable_finsupp
  exact countable_finsupp

private lemma padicInt_norm_sub_le_max {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using PadicInt.nonarchimedean x (-y)

private lemma padicInt_uncountable (p : ℕ) [Fact p.Prime] : Uncountable ℤ_[p] := by
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  let term : (ℕ → Bool) → ℕ → ℤ_[p] := fun b k =>
    if b k then (p : ℤ_[p]) ^ k else 0
  have hnorm_term : ∀ b k, ‖term b k‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    intro b k
    dsimp only [term]
    split_ifs
    · rw [norm_pow, PadicInt.norm_p]
    · rw [norm_zero]; exact pow_nonneg hpinv_pos.le k
  have hsumm : ∀ b : ℕ → Bool, Summable (term b) := fun b =>
    Summable.of_norm_bounded (fun k => ((p : ℝ)⁻¹) ^ k)
      (summable_geometric_of_lt_one hpinv_pos.le hpinv_lt1)
      (hnorm_term b)
  let φ : (ℕ → Bool) → ℤ_[p] := fun b => ∑' k, term b k
  have hinj : Function.Injective φ := by
    intro b₁ b₂ heq
    by_contra hne
    have hex : ∃ k : ℕ, b₁ k ≠ b₂ k := by
      by_contra hnot
      apply hne
      funext k
      by_contra hk
      exact hnot ⟨k, hk⟩
    classical
    let n : ℕ := Nat.find hex
    have hn_ne : b₁ n ≠ b₂ n := Nat.find_spec hex
    have hlt_eq : ∀ k < n, b₁ k = b₂ k := fun k hk => by
      by_contra hk_ne
      exact Nat.find_min hex hk hk_ne
    have hsplit := (hsumm b₁).sub (hsumm b₂)
    have hsub : ∑' k, (term b₁ k - term b₂ k) = 0 := by
      rw [Summable.tsum_sub (hsumm b₁) (hsumm b₂), sub_eq_zero]
      exact heq
    have hsum_eq := Summable.sum_add_tsum_nat_add (n + 1) hsplit
    rw [hsub] at hsum_eq
    have hhead : ∑ i ∈ Finset.range (n + 1), (term b₁ i - term b₂ i) = term b₁ n - term b₂ n := by
      rw [Finset.sum_range_succ]
      have hprev : ∑ i ∈ Finset.range n, (term b₁ i - term b₂ i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi' : i < n := Finset.mem_range.mp hi
          dsimp only [term]; rw [hlt_eq i hi', sub_self]
      rw [hprev, zero_add]
    rw [hhead] at hsum_eq
    have hnorm_head : ‖term b₁ n - term b₂ n‖ = ((p : ℝ)⁻¹) ^ n := by
      dsimp only [term]
      cases hb1 : b₁ n <;> cases hb2 : b₂ n
      · exact absurd (hb1.trans hb2.symm) hn_ne
      · rw [if_neg (by decide), if_pos rfl, zero_sub, norm_neg, norm_pow, PadicInt.norm_p]
      · rw [if_pos rfl, if_neg (by decide), sub_zero, norm_pow, PadicInt.norm_p]
      · exact absurd (hb1.trans hb2.symm) hn_ne
    have htail_eq : term b₁ n - term b₂ n = -(∑' i, (term b₁ (i + (n + 1)) - term b₂ (i + (n + 1)))) :=
      eq_neg_of_add_eq_zero_left hsum_eq
    have htail_le : ‖∑' i, (term b₁ (i + (n + 1)) - term b₂ (i + (n + 1)))‖ ≤ ((p : ℝ)⁻¹) ^ (n + 1) := by
      have ht_summ : Summable (fun i => term b₁ (i + (n + 1)) - term b₂ (i + (n + 1))) :=
        hsplit.comp_injective (add_left_injective (n + 1))
      have htend : Filter.Tendsto (fun N => ‖∑ i ∈ Finset.range N, (term b₁ (i + (n + 1)) - term b₂ (i + (n + 1)))‖)
          Filter.atTop (nhds ‖∑' i, (term b₁ (i + (n + 1)) - term b₂ (i + (n + 1)))‖) :=
        (continuous_norm.tendsto _).comp ht_summ.hasSum.tendsto_sum_nat
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
      induction N with
      | zero => rw [Finset.range_zero, Finset.sum_empty, norm_zero]; exact pow_nonneg hpinv_pos.le _
      | succ M ih =>
        rw [Finset.sum_range_succ]
        refine le_trans (PadicInt.nonarchimedean _ _) (max_le ih ?_)
        have hstep_b : ∀ b : ℕ → Bool, ‖term b (M + (n + 1))‖ ≤ ((p : ℝ)⁻¹) ^ (n + 1) := fun b =>
          le_trans (hnorm_term b (M + (n + 1)))
            (pow_le_pow_of_le_one hpinv_pos.le hpinv_lt1.le (Nat.le_add_left _ _))
        exact le_trans (padicInt_norm_sub_le_max _ _) (max_le (hstep_b b₁) (hstep_b b₂))
    have hcontr : ((p : ℝ)⁻¹) ^ n ≤ ((p : ℝ)⁻¹) ^ (n + 1) := by
      rw [← hnorm_head, htail_eq, norm_neg]
      exact htail_le
    have hstrict : ((p : ℝ)⁻¹) ^ (n + 1) < ((p : ℝ)⁻¹) ^ n := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hpinv_pos n) hpinv_lt1
    linarith
  haveI : Uncountable (ℕ → Bool) := by
    rw [uncountable_iff_not_countable]
    intro hcnt
    haveI : Countable (ℕ → Bool) := hcnt
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    let g : ℕ → Bool := fun n => !(f n n)
    obtain ⟨n, hn⟩ := hf g
    have h1 := congrFun hn n
    dsimp only [g] at h1
    cases h : f n n <;> simp [h] at h1
  exact hinj.uncountable

private lemma countable_intermediateField_adjoin_fin {L : Type} [Field L] [Algebra ℚ L]
    {m : ℕ} (t : Fin m → L) : Countable (IntermediateField.adjoin ℚ (Set.range t)) := by
  let E := IntermediateField.adjoin ℚ (Set.range t)
  let A := Algebra.adjoin ℚ (Set.range t)
  haveI : Countable (MvPolynomial (Fin m) ℚ) := countable_mvPolynomial_fin m
  have hA_cnt : Countable A := by
    let f : MvPolynomial (Fin m) ℚ → A := fun P =>
      ⟨MvPolynomial.aeval t P, by
        change MvPolynomial.aeval t P ∈ Algebra.adjoin ℚ (Set.range t)
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨P, rfl⟩⟩
    have hf_surj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      change x ∈ Algebra.adjoin ℚ (Set.range t) at hx
      rw [Algebra.adjoin_range_eq_range_aeval] at hx
      rcases hx with ⟨P, rfl⟩
      exact ⟨P, rfl⟩
    exact hf_surj.countable
  let S : Set L := { x | ∃ a b : A, (b : L) ≠ 0 ∧ x = (a : L) / (b : L) }
  have hS_sub : (E : Set L) ⊆ S := by
    let K : IntermediateField ℚ L :=
      { carrier := S
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by push_cast; ring⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
            push_cast; field_simp⟩
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro _ ⟨a, b, hb, rfl⟩
          by_cases ha : (a : L) = 0
          · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
          · exact ⟨b, a, ha, by field_simp⟩
        algebraMap_mem' := fun q =>
          ⟨⟨algebraMap ℚ L q, Subalgebra.algebraMap_mem A q⟩, 1, one_ne_zero, by simp⟩ }
    have hle : E ≤ K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show t i ∈ S
      exact ⟨⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, 1, one_ne_zero, by simp⟩
    exact fun x hx => hle hx
  have hS_cnt : S.Countable := by
    let g : A × A → L := fun p => (p.1 : L) / (p.2 : L)
    have hsub : S ⊆ Set.range g := by
      rintro _ ⟨a, b, _, rfl⟩
      exact ⟨(a, b), rfl⟩
    exact (Set.countable_range g).mono hsub
  exact (hS_cnt.mono hS_sub).to_subtype

private lemma countable_algebraic_over_countable {E L : Type} [Field E] [Field L] [Algebra E L]
    [Countable E] : ({ x : L | IsAlgebraic E x }).Countable := by
  classical
  haveI : Countable E[X] := countable_polynomial
  have hsub : { x : L | IsAlgebraic E x } ⊆
      ⋃ (p : { p : E[X] // p ≠ 0 }), { x : L | Polynomial.aeval x p.1 = 0 } := by
    intro x hx
    rcases hx with ⟨p, hp, hpx⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpx⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun ⟨p, hp⟩ => ?_)
  have hfin : ({ x : L | Polynomial.aeval x p = 0 }).Finite := by
    have hmap : p.map (algebraMap E L) ≠ 0 := Polynomial.map_ne_zero hp
    have hsub' : { x : L | Polynomial.aeval x p = 0 } ⊆ ((p.map (algebraMap E L)).roots.toFinset : Set L) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap,
          Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hx
    exact (Finset.finite_toSet _).subset hsub'
  exact hfin.countable

private lemma eval_finSuccEquiv_aeval {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
    {m : ℕ} (x₀ : L) (t₀ : Fin m → L) (S : MvPolynomial (Fin (m + 1)) K) :
    ((MvPolynomial.finSuccEquiv K m S).map (MvPolynomial.aeval t₀).toRingHom).eval x₀ =
      MvPolynomial.aeval (Fin.cons x₀ t₀) S := by
  induction S using MvPolynomial.induction_on with
  | C a =>
    have hC : MvPolynomial.finSuccEquiv K m (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) K),
          Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Algebra.id.map_eq_id, RingHom.id_apply]
    rw [hC, Polynomial.map_C, Polynomial.eval_C]
    simp
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | mul_X p₁ j ih =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, ih]
    congr 1
    refine Fin.cases ?_ ?_ j
    · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
          MvPolynomial.aeval_X, Fin.cons_zero]
    · intro l
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
          MvPolynomial.aeval_X, Fin.cons_succ]
      simp

private lemma exists_algIndep_close_fin (p : ℕ) [Fact p.Prime] :
    ∀ (m : ℕ) (c : Fin m → ℤ),
      ∃ t : Fin m → ℤ_[p],
        (∀ i, ‖t i - (c i : ℤ_[p])‖ < 1) ∧
        AlgebraicIndependent ℚ (fun i => (t i : ℚ_[p]))
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, by
      rw [algebraicIndependent_iff_injective_aeval]
      intro P Q hPQ
      have hconst : ∀ R : MvPolynomial (Fin 0) ℚ, R = MvPolynomial.C (MvPolynomial.eval Fin.elim0 R) := by
        intro R
        apply MvPolynomial.ext; intro d
        have hd : d = 0 := by ext i; exact i.elim0
        subst hd
        rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; exfalso; apply hb; ext i; exact i.elim0
        · intro h0; simp [MvPolynomial.not_mem_support_iff.mp h0]
      rw [hconst P, hconst Q] at hPQ ⊢
      simp only [MvPolynomial.aeval_C] at hPQ
      exact congrArg MvPolynomial.C ((algebraMap ℚ ℚ_[p]).injective hPQ)⟩
  | m + 1, c => by
    obtain ⟨t₀, ht₀_close, ht₀_ind⟩ := exists_algIndep_close_fin p m (fun i => c i.succ)
    let E := IntermediateField.adjoin ℚ (Set.range (fun i : Fin m => (t₀ i : ℚ_[p])))
    haveI : Countable E := countable_intermediateField_adjoin_fin (fun i : Fin m => (t₀ i : ℚ_[p]))
    have halg_cnt : ({ x : ℚ_[p] | IsAlgebraic E x }).Countable :=
      countable_algebraic_over_countable
    let cosetMap : ℤ_[p] → ℚ_[p] := fun z => ((c 0 : ℤ_[p]) + (p : ℤ_[p]) * z : ℤ_[p])
    have hcoset_inj : Function.Injective cosetMap := by
      intro z₁ z₂ h
      have h' : (c 0 : ℤ_[p]) + (p : ℤ_[p]) * z₁ = (c 0 : ℤ_[p]) + (p : ℤ_[p]) * z₂ :=
        PadicInt.ext h
      have h'' : (p : ℤ_[p]) * z₁ = (p : ℤ_[p]) * z₂ := add_left_cancel h'
      have hp0 : (p : ℤ_[p]) ≠ 0 := by
        intro h0
        have := congrArg norm h0
        rw [PadicInt.norm_p, norm_zero] at this
        have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
        linarith
      exact mul_left_cancel₀ hp0 h''
    haveI hunc : Uncountable ℤ_[p] := padicInt_uncountable p
    have hnot_sub : ¬ Set.range cosetMap ⊆ { x : ℚ_[p] | IsAlgebraic E x } := by
      intro hsub
      have hcnt : (Set.range cosetMap).Countable := halg_cnt.mono hsub
      haveI : Countable (Set.range cosetMap) := hcnt.to_subtype
      let g : ℤ_[p] → Set.range cosetMap := fun z => ⟨cosetMap z, ⟨z, rfl⟩⟩
      have hg_inj : Function.Injective g := fun a b h =>
        hcoset_inj (congrArg (fun x : Set.range cosetMap => (x : ℚ_[p])) h)
      have hcntZ : Countable ℤ_[p] := hg_inj.countable
      exact not_countable hcntZ
    obtain ⟨_, ⟨z, rfl⟩, hz_trans⟩ := Set.not_subset.mp hnot_sub
    let x₀ : ℤ_[p] := (c 0 : ℤ_[p]) + (p : ℤ_[p]) * z
    let t : Fin (m + 1) → ℤ_[p] := Fin.cons x₀ t₀
    refine ⟨t, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [t, Fin.cons_zero, x₀, add_sub_cancel_left, norm_mul, PadicInt.norm_p]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
        exact lt_of_le_of_lt (mul_le_of_le_one_right (inv_nonneg.mpr hp_pos.le) (PadicInt.norm_le_one z)) hp1
      · intro j
        simpa [t] using ht₀_close j
    · rw [algebraicIndependent_iff_injective_aeval]
      intro P Q hPQ
      suffices hzero : ∀ R : MvPolynomial (Fin (m + 1)) ℚ,
          MvPolynomial.aeval (fun i => (t i : ℚ_[p])) R = 0 → R = 0 by
        exact sub_eq_zero.mp (hzero (P - Q) (by rw [map_sub, hPQ, sub_self]))
      intro R hR
      let R' : Polynomial (MvPolynomial (Fin m) ℚ) := MvPolynomial.finSuccEquiv ℚ m R
      have ht_cons : (fun i : Fin (m + 1) => (t i : ℚ_[p])) =
          Fin.cons (x₀ : ℚ_[p]) (fun i : Fin m => (t₀ i : ℚ_[p])) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [t]
      have hR_eval : (R'.map (MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p]))).toRingHom).eval (x₀ : ℚ_[p]) = 0 := by
        rw [eval_finSuccEquiv_aeval, ← ht_cons, hR]
      let evE : MvPolynomial (Fin m) ℚ →+* E :=
        (MvPolynomial.aeval (fun i : Fin m => (⟨(t₀ i : ℚ_[p]),
          IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E))).toRingHom
      have hevE_val : ∀ S : MvPolynomial (Fin m) ℚ,
          (evE S : ℚ_[p]) = MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p])) S := by
        intro S
        induction S using MvPolynomial.induction_on with
        | C a => simp [evE]
        | add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, map_add]
          change (evE p₁ : ℚ_[p]) + (evE p₂ : ℚ_[p]) = _
          rw [ih₁, ih₂]
        | mul_X p₁ j ih =>
          rw [map_mul, map_mul]
          change (evE p₁ : ℚ_[p]) * (evE (MvPolynomial.X j) : ℚ_[p]) = _
          rw [ih]; simp [evE]
      let RE : E[X] := R'.map evE
      have hRE_eval : Polynomial.aeval (x₀ : ℚ_[p]) RE = 0 := by
        have hmap : RE.map (algebraMap E ℚ_[p]) =
            R'.map (MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p]))).toRingHom := by
          rw [Polynomial.map_map]
          congr 1
          exact RingHom.ext hevE_val
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap]
        exact hR_eval
      have hRE_zero : RE = 0 := by
        by_contra hRE_ne
        exact hz_trans ⟨RE, hRE_ne, hRE_eval⟩
      have hR'_zero : R' = 0 := by
        have hevE_inj : Function.Injective evE := by
          intro a b hab
          have hab' : MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p])) a =
              MvPolynomial.aeval (fun i => (t₀ i : ℚ_[p])) b := by
            rw [← hevE_val a, ← hevE_val b]
            exact congrArg Subtype.val hab
          exact (algebraicIndependent_iff_injective_aeval.mp ht₀_ind) hab'
        apply Polynomial.map_injective evE hevE_inj
        rw [Polynomial.map_zero]
        exact hRE_zero
      apply (MvPolynomial.finSuccEquiv ℚ m).injective
      rw [map_zero]
      exact hR'_zero

-- ============================================================
-- Module 3: Nonzero MvPolynomial over ℤ has an integer non-root
-- ============================================================

private lemma eval_finSuccEquiv_eq {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℤ) (a : ℤ) (c₀ : Fin m → ℤ) :
    MvPolynomial.eval (Fin.cons a c₀) P = ((MvPolynomial.finSuccEquiv ℤ m P).map (MvPolynomial.eval c₀)).eval a := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have hC : MvPolynomial.finSuccEquiv ℤ m (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply ℤ (MvPolynomial (Fin m) ℤ),
          Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Algebra.id.map_eq_id, RingHom.id_apply]
    rw [MvPolynomial.eval_C, hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂]
  | mul_X p₁ j ih =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih]
    congr 1
    refine Fin.cases ?_ ?_ j
    · rw [MvPolynomial.eval_X, Fin.cons_zero, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X]
    · intro l
      rw [MvPolynomial.eval_X, Fin.cons_succ, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X]

private lemma exists_eval_ne_zero_fin :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) ℤ), P ≠ 0 → ∃ c : Fin m → ℤ, MvPolynomial.eval c P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hP
    apply MvPolynomial.ext; intro d
    have hd : d = 0 := by ext i; exact i.elim0
    subst hd
    have hev : MvPolynomial.eval Fin.elim0 P = MvPolynomial.coeff 0 P := by
      rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exfalso; apply hb; ext i; exact i.elim0
      · intro hns; simp [MvPolynomial.not_mem_support_iff.mp hns]
    simpa [hev] using h0
  | m + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin m) ℤ) := MvPolynomial.finSuccEquiv ℤ m P
    have hQ : Q ≠ 0 := fun h => hP <| by
      apply (MvPolynomial.finSuccEquiv ℤ m).injective
      rw [map_zero]; exact h
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    obtain ⟨c₀, hc₀⟩ := exists_eval_ne_zero_fin m Q.leadingCoeff hlc
    let q : ℤ[X] := Q.map (MvPolynomial.eval c₀)
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congrArg (fun r : ℤ[X] => r.coeff Q.natDegree) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hc₀ this
    obtain ⟨a, ha⟩ := Infinite.exists_not_mem_finset q.roots.toFinset
    have hqa : q.eval a ≠ 0 := by
      intro h0
      apply ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
      exact h0
    refine ⟨Fin.cons a c₀, ?_⟩
    rw [eval_finSuccEquiv_eq]
    exact hqa

-- ============================================================
-- Module 4: Cassels's Embedding Theorem
-- ============================================================

private lemma mvPoly_rat_clear_den {m : ℕ} (P : MvPolynomial (Fin m) ℚ) :
    ∃ (d : ℕ) (P' : MvPolynomial (Fin m) ℤ), d ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) P' = MvPolynomial.C (d : ℚ) * P := by
  classical
  let d : ℕ := ∏ s ∈ P.support, (P.coeff s).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => (P.coeff s).den_nz
  let P' : MvPolynomial (Fin m) ℤ :=
    ∑ s ∈ P.support, MvPolynomial.monomial s
      ((P.coeff s).num * ((∏ t ∈ P.support.erase s, (P.coeff t).den : ℕ) : ℤ))
  refine ⟨d, P', hd, ?_⟩
  apply MvPolynomial.ext; intro s
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  dsimp only [P']
  rw [MvPolynomial.coeff_sum]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single_of_mem s hs]
    · simp only [MvPolynomial.coeff_monomial, if_pos rfl]
      change (((P.coeff s).num * ((∏ t ∈ P.support.erase s, (P.coeff t).den : ℕ) : ℤ) : ℤ) : ℚ) =
        (d : ℚ) * P.coeff s
      have hd_eq : d = (P.coeff s).den * ∏ t ∈ P.support.erase s, (P.coeff t).den :=
        (Finset.mul_prod_erase P.support (fun t => (P.coeff t).den) hs).symm
      rw [hd_eq]
      push_cast
      have hmul : P.coeff s * ((P.coeff s).den : ℚ) = ((P.coeff s).num : ℚ) := Rat.mul_den_eq_num (P.coeff s)
      linear_combination -(∏ t ∈ P.support.erase s, ((P.coeff t).den : ℚ)) * hmul
    · intro t _ hts
      simp [MvPolynomial.coeff_monomial, hts]
  · rw [Finset.sum_eq_zero]
    · simp [MvPolynomial.not_mem_support_iff.mp hs]
    · intro t ht
      have hts : t ≠ s := fun h => hs (h ▸ ht)
      simp [MvPolynomial.coeff_monomial, hts]

private lemma exists_int_frac_of_algIndep {L : Type} [Field L] [Algebra ℚ L]
    {m : ℕ} {t : Fin m → L} (ht : AlgebraicIndependent ℚ t)
    (a : IntermediateField.adjoin ℚ (Set.range t)) :
    ∃ num den : MvPolynomial (Fin m) ℤ, den ≠ 0 ∧
      (a : L) * MvPolynomial.eval₂ (Int.castRingHom L) t den =
        MvPolynomial.eval₂ (Int.castRingHom L) t num := by
  let x : FractionRing (MvPolynomial (Fin m) ℚ) := ht.reprField a
  obtain ⟨p, q, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) x
  obtain ⟨dp, p', hdp, hp'⟩ := mvPoly_rat_clear_den p
  obtain ⟨dq, q', hdq, hq'⟩ := mvPoly_rat_clear_den q.1
  have hq0 : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hq'0 : q' ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hq'
    have hC0 : MvPolynomial.C (dq : ℚ) ≠ (0 : MvPolynomial (Fin m) ℚ) := by simp [hdq]
    exact (mul_ne_zero hC0 hq0) hq'.symm
  let num : MvPolynomial (Fin m) ℤ := MvPolynomial.C (dq : ℤ) * p'
  let den : MvPolynomial (Fin m) ℤ := MvPolynomial.C (dp : ℤ) * q'
  have hden0 : den ≠ 0 := mul_ne_zero (by simp [hdp]) hq'0
  refine ⟨num, den, hden0, ?_⟩
  have hlift : IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 ht) x = a :=
    ht.lift_reprField a
  have hmul : x * algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) q.1 =
      algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) p := by
    rw [← hx, mul_comm]
    exact IsLocalization.mk'_spec' (FractionRing (MvPolynomial (Fin m) ℚ)) p q
  have hmulL := congrArg (IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 ht)) hmul
  rw [map_mul, hlift, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at hmulL
  change (a : L) * MvPolynomial.aeval t q.1 = MvPolynomial.aeval t p at hmulL
  have hev_map : ∀ R : MvPolynomial (Fin m) ℤ,
      MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) R) =
      MvPolynomial.eval₂ (Int.castRingHom L) t R := by
    intro R
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1; ext n; simp
  have hdenL : MvPolynomial.eval₂ (Int.castRingHom L) t den =
      (dp : L) * ((dq : L) * MvPolynomial.aeval t q.1) := by
    rw [← hev_map, show den = MvPolynomial.C (dp : ℤ) * q' from rfl, map_mul, map_mul,
        MvPolynomial.map_C, hq', map_mul]
    simp
  have hnumL : MvPolynomial.eval₂ (Int.castRingHom L) t num =
      (dq : L) * ((dp : L) * MvPolynomial.aeval t p) := by
    rw [← hev_map, show num = MvPolynomial.C (dq : ℤ) * p' from rfl, map_mul, map_mul,
        MvPolynomial.map_C, hp', map_mul]
    simp
  rw [hdenL, hnumL]
  have : (a : L) * ((dp : L) * ((dq : L) * MvPolynomial.aeval t q.1)) =
      (dq : L) * ((dp : L) * ((a : L) * MvPolynomial.aeval t q.1)) := by ring
  rw [this, hmulL]

private lemma padicInt_eval_close {p : ℕ} [Fact p.Prime] {m : ℕ}
    {c : Fin m → ℤ} {t : Fin m → ℤ_[p]} (ht : ∀ i, ‖t i - (c i : ℤ_[p])‖ < 1)
    (Q : MvPolynomial (Fin m) ℤ) :
    ‖MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t Q - (MvPolynomial.eval c Q : ℤ_[p])‖ < 1 := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
    simp
  | add P₁ P₂ ih₁ ih₂ =>
    rw [MvPolynomial.eval₂_add, map_add, Int.cast_add]
    have hsub : (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P₁ +
        MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P₂) -
        ((MvPolynomial.eval c P₁ : ℤ_[p]) + (MvPolynomial.eval c P₂ : ℤ_[p])) =
        (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P₁ - (MvPolynomial.eval c P₁ : ℤ_[p])) +
        (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P₂ - (MvPolynomial.eval c P₂ : ℤ_[p])) := by ring
    rw [hsub]
    exact PadicInt.norm_lt_one_add ih₁ ih₂
  | mul_X P i ih =>
    rw [MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_X, Int.cast_mul]
    set A := MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t P
    set B := (MvPolynomial.eval c P : ℤ_[p])
    have hsub : A * t i - B * (c i : ℤ_[p]) = (A - B) * t i + B * (t i - (c i : ℤ_[p])) := by ring
    rw [hsub]
    apply PadicInt.norm_lt_one_add
    · rw [mul_comm]; exact PadicInt.norm_lt_one_mul ih
    · exact PadicInt.norm_lt_one_mul (ht i)

private lemma padicInt_poly_eval_close {p : ℕ} [Fact p.Prime] {m : ℕ}
    {c : Fin m → ℤ} {t : Fin m → ℤ_[p]} (ht : ∀ i, ‖t i - (c i : ℤ_[p])‖ < 1)
    (P : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ) :
    ‖(P.map (MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) t)).eval (a : ℤ_[p]) -
      (((P.map (MvPolynomial.eval c)).eval a : ℤ) : ℤ_[p])‖ < 1 := by
  let evT : MvPolynomial (Fin m) ℤ →+* ℤ_[p] := MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) t
  let evC : MvPolynomial (Fin m) ℤ →+* ℤ := MvPolynomial.eval c
  change ‖(P.map evT).eval (a : ℤ_[p]) - (((P.map evC).eval a : ℤ) : ℤ_[p])‖ < 1
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, Int.cast_add]
    have hsub : ((P₁.map evT).eval (a : ℤ_[p]) + (P₂.map evT).eval (a : ℤ_[p])) -
        ((((P₁.map evC).eval a : ℤ) : ℤ_[p]) + (((P₂.map evC).eval a : ℤ) : ℤ_[p])) =
        ((P₁.map evT).eval (a : ℤ_[p]) - (((P₁.map evC).eval a : ℤ) : ℤ_[p])) +
        ((P₂.map evT).eval (a : ℤ_[p]) - (((P₂.map evC).eval a : ℤ) : ℤ_[p])) := by ring
    rw [hsub]
    exact PadicInt.norm_lt_one_add ih₁ ih₂
  | monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Int.cast_mul, Int.cast_pow]
    change ‖MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) t r * (a : ℤ_[p]) ^ n -
        (MvPolynomial.eval c r : ℤ_[p]) * (a : ℤ_[p]) ^ n‖ < 1
    rw [← sub_mul, mul_comm]
    exact PadicInt.norm_lt_one_mul (padicInt_eval_close ht r)

private lemma poly_eval_map_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) (x : R) :
    (p.map f).eval (f x) = f (p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | monomial n r => simp [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]

private lemma mvPoly_hom_eval₂ {σ R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (x : σ → S) (p : MvPolynomial σ R) :
    g (MvPolynomial.eval₂ f x p) = MvPolynomial.eval₂ (g.comp f) (fun i => g (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.eval₂_C]
  | add p₁ p₂ ih₁ ih₂ => simp [MvPolynomial.eval₂_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih => simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, ih]

private lemma exists_nat_pow_gt {b : ℝ} (hb : 1 < b) (y : ℝ) : ∃ n : ℕ, y < b ^ n := by
  have hsub : 0 < b - 1 := sub_pos.mpr hb
  have h1 : ∀ k : ℕ, 1 + (k : ℝ) * (b - 1) ≤ b ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg k) hsub.le]
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - 1) / (b - 1))
  refine ⟨n, ?_⟩
  have h2 : y - 1 < (n : ℝ) * (b - 1) := (div_lt_iff₀ hsub).mp hn
  linarith [h1 n]

private lemma cassels_embedding {L : Type} [Field L] [CharZero L] [Algebra ℚ L]
    {m : ℕ} {t : Fin m → L} (ht : AlgebraicIndependent ℚ t)
    (θ : L) (hθ_int : IsIntegral (IntermediateField.adjoin ℚ (Set.range t)) θ)
    (hθ_top : IntermediateField.adjoin (IntermediateField.adjoin ℚ (Set.range t)) {θ} = ⊤)
    (S_L : Finset L) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), B < p ∧
      ∃ φ : L →+* ℚ_[p], ∀ z ∈ S_L, ‖φ z‖ ≤ 1 := by
  classical
  let F : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range t)
  let μ : F[X] := minpoly F θ
  have hμ_monic : μ.Monic := minpoly.monic hθ_int
  have hμ_irred : Irreducible μ := minpoly.irreducible hθ_int
  have hμ_deg : 1 ≤ μ.natDegree := by have := hμ_irred.natDegree_pos; omega
  have hμ_sep : μ.Separable := hμ_irred.separable
  have hcop : IsCoprime μ μ.derivative := hμ_sep
  rcases hcop with ⟨U, V, hUV⟩
  have hex_rz : ∀ z ∈ S_L, ∃ r : F[X], Polynomial.aeval θ r = z := by
    intro z _
    have hz_mem : z ∈ (IntermediateField.adjoin F ({θ} : Set L)).toSubalgebra := by
      show z ∈ IntermediateField.adjoin F ({θ} : Set L)
      rw [hθ_top]; exact IntermediateField.mem_top
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_integral hθ_int,
        Algebra.adjoin_singleton_eq_range_aeval] at hz_mem
    exact hz_mem
  let rOf : L → F[X] := fun z => if h : z ∈ S_L then (hex_rz z h).choose else 0
  let polys : Finset F[X] := {μ, U, V} ∪ S_L.image rOf
  let coeffs : Finset F := polys.biUnion (fun f => f.support.image f.coeff)
  have hfrac : ∀ a : F, ∃ num den : MvPolynomial (Fin m) ℤ, den ≠ 0 ∧
      (a : L) * MvPolynomial.eval₂ (Int.castRingHom L) t den =
        MvPolynomial.eval₂ (Int.castRingHom L) t num :=
    fun a => exists_int_frac_of_algIndep ht a
  let numOf : F → MvPolynomial (Fin m) ℤ := fun a => (hfrac a).choose
  let denOf : F → MvPolynomial (Fin m) ℤ := fun a => (hfrac a).choose_spec.choose
  have hdenOf_ne : ∀ a : F, denOf a ≠ 0 := fun a => (hfrac a).choose_spec.choose_spec.1
  have hfrac_eq : ∀ a : F, (a : L) * MvPolynomial.eval₂ (Int.castRingHom L) t (denOf a) =
      MvPolynomial.eval₂ (Int.castRingHom L) t (numOf a) :=
    fun a => (hfrac a).choose_spec.choose_spec.2
  let D₀ : MvPolynomial (Fin m) ℤ := ∏ a ∈ coeffs, denOf a
  have hD₀_ne : D₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hdenOf_ne a
  let cleared : F → MvPolynomial (Fin m) ℤ := fun a =>
    if h : a ∈ coeffs then numOf a * ∏ b ∈ coeffs.erase a, denOf b else 0
  have hcleared_eq : ∀ a ∈ coeffs,
      MvPolynomial.eval₂ (Int.castRingHom L) t (cleared a) =
        MvPolynomial.eval₂ (Int.castRingHom L) t D₀ * (a : L) := by
    intro a ha
    dsimp only [cleared]
    rw [dif_pos ha, MvPolynomial.eval₂_mul]
    have hD₀_split : D₀ = denOf a * ∏ b ∈ coeffs.erase a, denOf b :=
      (Finset.mul_prod_erase coeffs denOf ha).symm
    rw [hD₀_split, MvPolynomial.eval₂_mul, ← hfrac_eq a]
    ring
  let liftPoly : F[X] → (MvPolynomial (Fin m) ℤ)[X] := fun f =>
    ∑ i ∈ f.support, Polynomial.monomial i (cleared (f.coeff i))
  have hlift_coeff : ∀ f ∈ polys, ∀ i,
      MvPolynomial.eval₂ (Int.castRingHom L) t ((liftPoly f).coeff i) =
        MvPolynomial.eval₂ (Int.castRingHom L) t D₀ * ((f.coeff i : F) : L) := by
    intro f hf i
    dsimp only [liftPoly]
    rw [Polynomial.finset_sum_coeff]
    by_cases hi : i ∈ f.support
    · rw [Finset.sum_eq_single_of_mem i hi]
      · rw [Polynomial.coeff_monomial_same]
        exact hcleared_eq (f.coeff i) (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem _ hi⟩)
      · intro j _ hji; rw [Polynomial.coeff_monomial, if_neg hji]
    · rw [Finset.sum_eq_zero, MvPolynomial.eval₂_zero, Polynomial.not_mem_support_iff.mp hi]
      · simp
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Polynomial.coeff_monomial, if_neg hji]
  let P : (MvPolynomial (Fin m) ℤ)[X] := liftPoly μ
  let U₀ : (MvPolynomial (Fin m) ℤ)[X] := liftPoly U
  let V₀ : (MvPolynomial (Fin m) ℤ)[X] := liftPoly V
  have hμ_mem : μ ∈ polys := Finset.mem_union_left _ (by simp)
  have hU_mem : U ∈ polys := Finset.mem_union_left _ (by simp)
  have hV_mem : V ∈ polys := Finset.mem_union_left _ (by simp)
  have hevL_inj : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom L) t) := by
    intro A B hAB
    have hmap : ∀ R : MvPolynomial (Fin m) ℤ,
        MvPolynomial.eval₂Hom (Int.castRingHom L) t R =
        MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) R) := by
      intro R
      change MvPolynomial.eval₂ (Int.castRingHom L) t R = _
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      congr 1; ext n; simp
    rw [hmap A, hmap B] at hAB
    have hQ := (algebraicIndependent_iff_injective_aeval.mp ht) hAB
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hQ
  have hP_deg : P.natDegree = μ.natDegree := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      apply hevL_inj
      rw [map_zero]
      change MvPolynomial.eval₂ (Int.castRingHom L) t (P.coeff i) = 0
      rw [hlift_coeff μ hμ_mem i, Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      simp
    · apply Polynomial.le_natDegree_of_ne_zero
      intro h0
      have h1 := hlift_coeff μ hμ_mem μ.natDegree
      rw [h0, MvPolynomial.eval₂_zero, hμ_monic.coeff_natDegree] at h1
      simp only [OneMemClass.coe_one, mul_one] at h1
      exact hD₀_ne (hevL_inj (by rw [map_zero]; exact h1.symm))
  have hP_lc : P.leadingCoeff = D₀ := by
    apply hevL_inj
    change MvPolynomial.eval₂ (Int.castRingHom L) t (P.coeff P.natDegree) =
      MvPolynomial.eval₂ (Int.castRingHom L) t D₀
    rw [hP_deg, hlift_coeff μ hμ_mem μ.natDegree, hμ_monic.coeff_natDegree]
    simp
  have hBezout : U₀ * P + V₀ * P.derivative = Polynomial.C (D₀ ^ 2) := by
    have hmapL : (U₀ * P + V₀ * P.derivative).map (MvPolynomial.eval₂Hom (Int.castRingHom L) t) =
        (Polynomial.C (D₀ ^ 2)).map (MvPolynomial.eval₂Hom (Int.castRingHom L) t) := by
      have hlift_map : ∀ f ∈ polys,
          (liftPoly f).map (MvPolynomial.eval₂Hom (Int.castRingHom L) t) =
            Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * f.map (algebraMap F L) := by
        intro f hf
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
        exact hlift_coeff f hf i
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
          hlift_map U hU_mem, hlift_map μ hμ_mem, hlift_map V hV_mem, Polynomial.map_C]
      have hderiv : (Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) *
          μ.map (algebraMap F L)).derivative =
          Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) *
            (μ.derivative).map (algebraMap F L) := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_map]
      rw [hderiv]
      have hUVL := congrArg (Polynomial.map (algebraMap F L)) hUV
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one] at hUVL
      have hfactor :
          Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * U.map (algebraMap F L) *
            (Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * μ.map (algebraMap F L)) +
          Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * V.map (algebraMap F L) *
            (Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) * μ.derivative.map (algebraMap F L)) =
          Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀) ^ 2 *
            (U.map (algebraMap F L) * μ.map (algebraMap F L) +
             V.map (algebraMap F L) * μ.derivative.map (algebraMap F L)) := by ring
      rw [hfactor, hUVL, mul_one, ← Polynomial.C_pow]
      change Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t D₀ ^ 2) =
        Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom L) t (D₀ ^ 2))
      rw [MvPolynomial.eval₂_pow]
    exact Polynomial.map_injective _ hevL_inj hmapL
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_fin m D₀ hD₀_ne
  let q : ℤ[X] := P.map (MvPolynomial.eval c)
  have hq_deg : q.natDegree = μ.natDegree := by
    have hlc_ne : MvPolynomial.eval c P.leadingCoeff ≠ 0 := by rw [hP_lc]; exact hc
    have h1 : q.natDegree = P.natDegree := by
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      dsimp only [q]
      rw [Polynomial.coeff_map]
      exact hlc_ne
    rw [h1, hP_deg]
  have hq_deg1 : 1 ≤ q.natDegree := hq_deg ▸ hμ_deg
  let B' : ℕ := max B (MvPolynomial.eval c D₀).natAbs
  obtain ⟨p, hp_prime, hp_gt, m₀, hm₀_dvd⟩ := schur_prime_divisor q hq_deg1 B'
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt_B : B < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_ndvd_D : ¬ ((p : ℤ) ∣ MvPolynomial.eval c D₀) := by
    intro hdvd
    have hle : p ≤ (MvPolynomial.eval c D₀).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp hdvd)
    have hgt : (MvPolynomial.eval c D₀).natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
    omega
  have hp_ndvd_q' : ¬ ((p : ℤ) ∣ q.derivative.eval m₀) := by
    intro hdvd
    have hB_c := congrArg (Polynomial.map (MvPolynomial.eval c)) hBezout
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
        Polynomial.map_C] at hB_c
    have hB_ev := congrArg (Polynomial.eval m₀) hB_c
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, map_pow] at hB_ev
    have hdvd_sq : (p : ℤ) ∣ (MvPolynomial.eval c D₀) ^ 2 := by
      have hB_ev' : (U₀.map (MvPolynomial.eval c)).eval m₀ * q.eval m₀ +
          (V₀.map (MvPolynomial.eval c)).eval m₀ * q.derivative.eval m₀ = (MvPolynomial.eval c D₀) ^ 2 := hB_ev
      rw [← hB_ev']
      exact dvd_add (dvd_mul_of_dvd_right hm₀_dvd _) (dvd_mul_of_dvd_right hdvd _)
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp_prime
    exact hp_ndvd_D (hp_int.dvd_of_dvd_pow hdvd_sq)
  obtain ⟨tStar, htStar_close, htStar_ind⟩ := exists_algIndep_close_fin p m c
  let evZ : MvPolynomial (Fin m) ℤ →+* ℤ_[p] := MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) tStar
  let PStar : ℤ_[p][X] := P.map evZ
  have hPStar_eval : ‖PStar.eval (m₀ : ℤ_[p])‖ < 1 := by
    have hclose := padicInt_poly_eval_close htStar_close P m₀
    have hqm : ‖((q.eval m₀ : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).mpr hm₀_dvd
    have heq : PStar.eval (m₀ : ℤ_[p]) =
        (PStar.eval (m₀ : ℤ_[p]) - ((q.eval m₀ : ℤ) : ℤ_[p])) + ((q.eval m₀ : ℤ) : ℤ_[p]) := by ring
    rw [heq]
    exact PadicInt.norm_lt_one_add hclose hqm
  have hPStar_deriv : ‖PStar.derivative.eval (m₀ : ℤ_[p])‖ = 1 := by
    have hclose := padicInt_poly_eval_close htStar_close P.derivative m₀
    have hq'm : ‖((q.derivative.eval m₀ : ℤ) : ℤ_[p])‖ = 1 := by
      have h1 : ¬ ‖((q.derivative.eval m₀ : ℤ) : ℤ_[p])‖ < 1 :=
        mt (PadicInt.norm_int_lt_one_iff_dvd _).mp hp_ndvd_q'
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h1)
    have hder_eq : PStar.derivative = P.derivative.map evZ := Polynomial.derivative_map P evZ
    have hqder_eq : q.derivative = P.derivative.map (MvPolynomial.eval c) :=
      Polynomial.derivative_map P (MvPolynomial.eval c)
    rw [hder_eq]
    rw [hqder_eq] at hq'm
    have hlt : ‖(P.derivative.map evZ).eval (m₀ : ℤ_[p]) -
        (((P.derivative.map (MvPolynomial.eval c)).eval m₀ : ℤ) : ℤ_[p])‖ <
        ‖(((P.derivative.map (MvPolynomial.eval c)).eval m₀ : ℤ) : ℤ_[p])‖ := by
      rw [hq'm]; exact hclose
    have hadd_eq : (P.derivative.map evZ).eval (m₀ : ℤ_[p]) =
        ((P.derivative.map evZ).eval (m₀ : ℤ_[p]) -
          (((P.derivative.map (MvPolynomial.eval c)).eval m₀ : ℤ) : ℤ_[p])) +
        (((P.derivative.map (MvPolynomial.eval c)).eval m₀ : ℤ) : ℤ_[p]) := by ring
    rw [hadd_eq, PadicInt.norm_add_eq_max_of_ne (ne_of_lt hlt), max_eq_right hlt.le, hq'm]
  have hhensel_cond : ‖PStar.eval (m₀ : ℤ_[p])‖ < ‖PStar.derivative.eval (m₀ : ℤ_[p])‖ ^ 2 := by
    rw [hPStar_deriv, one_pow]; exact hPStar_eval
  obtain ⟨θStar, hθStar_root, _, _, _⟩ := hensels_lemma hhensel_cond
  have hD₀_norm : ‖evZ D₀‖ = 1 := by
    have hclose := padicInt_eval_close htStar_close D₀
    have hDc : ‖(MvPolynomial.eval c D₀ : ℤ_[p])‖ = 1 := by
      have h1 : ¬ ‖(MvPolynomial.eval c D₀ : ℤ_[p])‖ < 1 :=
        mt (PadicInt.norm_int_lt_one_iff_dvd _).mp hp_ndvd_D
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h1)
    have hlt : ‖evZ D₀ - (MvPolynomial.eval c D₀ : ℤ_[p])‖ < ‖(MvPolynomial.eval c D₀ : ℤ_[p])‖ := by
      rw [hDc]; exact hclose
    have heq : evZ D₀ = (evZ D₀ - (MvPolynomial.eval c D₀ : ℤ_[p])) + (MvPolynomial.eval c D₀ : ℤ_[p]) := by ring
    rw [heq, PadicInt.norm_add_eq_max_of_ne (ne_of_lt hlt), max_eq_right hlt.le, hDc]
  have hD₀_Qp_ne : ((evZ D₀ : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_zero] at this
    change ‖evZ D₀‖ = 0 at this
    linarith [hD₀_norm]
  let ψ_frac : FractionRing (MvPolynomial (Fin m) ℚ) →ₐ[ℚ] ℚ_[p] :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.2 htStar_ind)
  let reprF : F →+* FractionRing (MvPolynomial (Fin m) ℚ) :=
    { toFun := ht.reprField
      map_one' := map_one ht.reprField
      map_mul' := map_mul ht.reprField
      map_zero' := map_zero ht.reprField
      map_add' := map_add ht.reprField }
  let φ_F : F →+* ℚ_[p] := ψ_frac.toRingHom.comp reprF
  have hmem_F : ∀ R : MvPolynomial (Fin m) ℤ, MvPolynomial.eval₂ (Int.castRingHom L) t R ∈ F := by
    intro R
    have h1 : MvPolynomial.eval₂ (Int.castRingHom L) t R =
        MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) R) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have hring : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L := RingHom.ext fun n => by simp
      rw [hring]
    rw [h1]
    have hmem : MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) R) ∈ Algebra.adjoin ℚ (Set.range t) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨MvPolynomial.map (Int.castRingHom ℚ) R, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range t) hmem
  have hφ_F_eval : ∀ R : MvPolynomial (Fin m) ℤ,
      φ_F ⟨MvPolynomial.eval₂ (Int.castRingHom L) t R, hmem_F R⟩ = ((evZ R : ℤ_[p]) : ℚ_[p]) := by
    intro R
    let RQ : MvPolynomial (Fin m) ℚ := MvPolynomial.map (Int.castRingHom ℚ) R
    let xF : F := ⟨MvPolynomial.eval₂ (Int.castRingHom L) t R, hmem_F R⟩
    have hrepr : ht.reprField xF =
        algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) RQ := by
      apply (IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 ht)).injective
      rw [ht.lift_reprField xF, IsFractionRing.lift_algebraMap]
      change MvPolynomial.eval₂ (Int.castRingHom L) t R = MvPolynomial.aeval t RQ
      dsimp only [RQ]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have hring : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L := RingHom.ext fun n => by simp
      rw [hring]
    dsimp only [φ_F, reprF]
    rw [RingHom.comp_apply]
    change ψ_frac (ht.reprField xF) = _
    rw [hrepr]
    change IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 htStar_ind) (algebraMap _ _ RQ) = _
    rw [IsFractionRing.lift_algebraMap]
    dsimp only [RQ, evZ]
    change MvPolynomial.aeval (fun i => (tStar i : ℚ_[p])) (MvPolynomial.map (Int.castRingHom ℚ) R) = _
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    change MvPolynomial.eval₂ _ _ R =
      algebraMap ℤ_[p] ℚ_[p] (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) tStar R)
    rw [mvPoly_hom_eval₂]
    have hring : (algebraMap ℚ ℚ_[p]).comp (Int.castRingHom ℚ) =
        (algebraMap ℤ_[p] ℚ_[p]).comp (Int.castRingHom ℤ_[p]) := RingHom.ext fun n => by simp
    rw [hring]
    rfl
  have hlift_φF : ∀ f ∈ polys,
      ((liftPoly f).map evZ).map (algebraMap ℤ_[p] ℚ_[p]) =
        Polynomial.C ((evZ D₀ : ℤ_[p]) : ℚ_[p]) * f.map φ_F := by
    intro f hf
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 := hlift_coeff f hf i
    have hF_eq : (⟨MvPolynomial.eval₂ (Int.castRingHom L) t ((liftPoly f).coeff i),
        hmem_F ((liftPoly f).coeff i)⟩ : F) =
        ⟨MvPolynomial.eval₂ (Int.castRingHom L) t D₀, hmem_F D₀⟩ * f.coeff i := Subtype.ext h1
    have hφ_eq := congrArg φ_F hF_eq
    rw [map_mul, hφ_F_eval, hφ_F_eval] at hφ_eq
    exact hφ_eq
  have hμ_root : μ.eval₂ φ_F (θStar : ℚ_[p]) = 0 := by
    have hP_Qp := hlift_φF μ hμ_mem
    have hev := congrArg (Polynomial.eval (θStar : ℚ_[p])) hP_Qp
    rw [Polynomial.eval_mul, Polynomial.eval_C] at hev
    have hLHS : (PStar.map (algebraMap ℤ_[p] ℚ_[p])).eval (θStar : ℚ_[p]) = 0 := by
      change (PStar.map (algebraMap ℤ_[p] ℚ_[p])).eval (algebraMap ℤ_[p] ℚ_[p] θStar) = 0
      rw [poly_eval_map_hom, hθStar_root, map_zero]
    have hev' : (((liftPoly μ).map evZ).map (algebraMap ℤ_[p] ℚ_[p])).eval (θStar : ℚ_[p]) =
        ((evZ D₀ : ℤ_[p]) : ℚ_[p]) * (μ.map φ_F).eval (θStar : ℚ_[p]) := hev
    rw [show (liftPoly μ).map evZ = PStar from rfl, hLHS] at hev'
    rw [Polynomial.eval₂_eq_eval_map]
    exact (mul_eq_zero.mp hev'.symm).resolve_left hD₀_Qp_ne
  let eq1 : IntermediateField.adjoin F ({θ} : Set L) ≃ₐ[F] AdjoinRoot μ :=
    (IntermediateField.adjoinRootEquivAdjoin F hθ_int).symm
  let eq2 : L ≃ₐ[F] IntermediateField.adjoin F ({θ} : Set L) :=
    (IntermediateField.topEquiv.symm).trans (IntermediateField.equivOfEq hθ_top.symm)
  let φ : L →+* ℚ_[p] := (AdjoinRoot.lift φ_F (θStar : ℚ_[p]) hμ_root).comp
    (eq1.toRingHom.comp eq2.toRingHom)
  have hφ_F_compat : ∀ a : F, φ (a : L) = φ_F a := by
    intro a
    change AdjoinRoot.lift φ_F (θStar : ℚ_[p]) hμ_root (eq1 (eq2 (algebraMap F L a))) = φ_F a
    rw [AlgEquiv.commutes eq2, AlgEquiv.commutes eq1]
    exact AdjoinRoot.lift_of _
  have hφ_θ : φ θ = (θStar : ℚ_[p]) := by
    change AdjoinRoot.lift φ_F (θStar : ℚ_[p]) hμ_root (eq1 (eq2 θ)) = (θStar : ℚ_[p])
    have heq2 : eq2 θ = IntermediateField.AdjoinSimple.gen F θ := rfl
    rw [heq2]
    have heq1 : eq1 (IntermediateField.AdjoinSimple.gen F θ) = AdjoinRoot.root μ :=
      IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen F hθ_int
    rw [heq1]
    exact AdjoinRoot.lift_root _
  refine ⟨p, ⟨hp_prime⟩, hp_gt_B, φ, ?_⟩
  intro z hz
  have hz_mem : rOf z ∈ polys := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  have hrz_eval : Polynomial.aeval θ (rOf z) = z := by
    dsimp only [rOf]; rw [dif_pos hz]; exact (hex_rz z hz).choose_spec
  have hrz_φ : φ z = ((rOf z).map φ_F).eval (θStar : ℚ_[p]) := by
    conv_lhs => rw [← hrz_eval]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hφ_θ, Polynomial.eval₂_eq_eval_map]
    have hcomp : φ.comp (algebraMap F L) = φ_F := RingHom.ext hφ_F_compat
    rw [hcomp]
  have hR_Qp := hlift_φF (rOf z) hz_mem
  have hev := congrArg (Polynomial.eval (θStar : ℚ_[p])) hR_Qp
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← hrz_φ] at hev
  have hLHS_le : ‖(((liftPoly (rOf z)).map evZ).map (algebraMap ℤ_[p] ℚ_[p])).eval (θStar : ℚ_[p])‖ ≤ 1 := by
    change ‖(((liftPoly (rOf z)).map evZ).map (algebraMap ℤ_[p] ℚ_[p])).eval (algebraMap ℤ_[p] ℚ_[p] θStar)‖ ≤ 1
    rw [poly_eval_map_hom]
    exact PadicInt.norm_le_one (((liftPoly (rOf z)).map evZ).eval θStar)
  rw [hev, norm_mul] at hLHS_le
  have hD₀_Qp_norm : ‖((evZ D₀ : ℤ_[p]) : ℚ_[p])‖ = 1 := hD₀_norm
  rw [hD₀_Qp_norm, one_mul] at hLHS_le
  exact hLHS_le

-- ============================================================
-- Module 5: p-adic Dynamics (Escape + Isometry Recurrence)
-- ============================================================

private lemma padic_poly_escape {p : ℕ} [Fact p.Prime] (g : ℚ_[p][X])
    (hdeg : 2 ≤ g.natDegree)
    (hcoeff : ∀ n, ‖g.coeff n‖ ≤ 1) (hlc : ‖g.leadingCoeff‖ = 1)
    {x : ℚ_[p]} (hx : 1 < ‖x‖) :
    ‖g.eval x‖ = ‖x‖ ^ g.natDegree := by
  have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx
  have hsplit : g.eval x = g.leadingCoeff * x ^ g.natDegree +
      ∑ i ∈ Finset.range g.natDegree, g.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  rw [hsplit]
  have hlead : ‖g.leadingCoeff * x ^ g.natDegree‖ = ‖x‖ ^ g.natDegree := by
    rw [norm_mul, hlc, one_mul, norm_pow]
  have hrest : ‖∑ i ∈ Finset.range g.natDegree, g.coeff i * x ^ i‖ < ‖x‖ ^ g.natDegree := by
    have hterm : ∀ i ∈ Finset.range g.natDegree, ‖g.coeff i * x ^ i‖ ≤ ‖x‖ ^ (g.natDegree - 1) := by
      intro i hi
      have hilt : i ≤ g.natDegree - 1 := by have := Finset.mem_range.mp hi; omega
      rw [norm_mul, norm_pow]
      calc ‖g.coeff i‖ * ‖x‖ ^ i
          ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right (hcoeff i) (by positivity)
        _ = ‖x‖ ^ i := one_mul _
        _ ≤ ‖x‖ ^ (g.natDegree - 1) := pow_le_pow_right₀ hx.le hilt
    have hsum_le : ∀ s : Finset ℕ, (∀ i ∈ s, ‖g.coeff i * x ^ i‖ ≤ ‖x‖ ^ (g.natDegree - 1)) →
        ‖∑ i ∈ s, g.coeff i * x ^ i‖ ≤ ‖x‖ ^ (g.natDegree - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; rw [Finset.sum_empty, norm_zero]; positivity
      | @insert a s' ha ih =>
        intro hs'
        rw [Finset.sum_insert ha]
        exact le_trans (padicNormE.nonarchimedean _ _)
          (max_le (hs' a (Finset.mem_insert_self a s')) (ih fun i hi => hs' i (Finset.mem_insert_of_mem hi)))
    exact lt_of_le_of_lt (hsum_le _ hterm) (pow_lt_pow_right₀ hx (by omega))
  have hne : ‖g.leadingCoeff * x ^ g.natDegree‖ ≠ ‖∑ i ∈ Finset.range g.natDegree, g.coeff i * x ^ i‖ := by
    rw [hlead]; exact ne_of_gt hrest
  rw [padicNormE.add_eq_max_of_ne hne, hlead, max_eq_left hrest.le]

private lemma padic_poly_escape_iter {p : ℕ} [Fact p.Prime] (g : ℚ_[p][X])
    (hdeg : 2 ≤ g.natDegree)
    (hcoeff : ∀ n, ‖g.coeff n‖ ≤ 1) (hlc : ‖g.leadingCoeff‖ = 1)
    {x : ℚ_[p]} (hx : 1 < ‖x‖) :
    ∀ m : ℕ, ‖g.eval^[m] x‖ = ‖x‖ ^ (g.natDegree ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    have ihm := padic_poly_escape_iter g hdeg hcoeff hlc hx m
    have hgt1 : 1 < ‖g.eval^[m] x‖ := by
      rw [ihm]
      exact one_lt_pow₀ hx (pow_pos (by omega) m).ne'
    rw [padic_poly_escape g hdeg hcoeff hlc hgt1, ihm, ← pow_mul, pow_succ]

private lemma padicInt_isometry {p : ℕ} [Fact p.Prime] (g : ℤ_[p][X]) {b : ℤ_[p]}
    (hder : ‖g.derivative.eval b‖ = 1)
    {x y : ℤ_[p]} (hx : ‖x - b‖ < 1) (hy : ‖y - b‖ < 1) :
    ‖g.eval x - g.eval y‖ = ‖x - y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  · obtain ⟨q, hq⟩ := g.binomExpansion y (x - y)
    have hadd : y + (x - y) = x := by ring
    rw [hadd] at hq
    have hdiff : g.eval x - g.eval y = g.derivative.eval y * (x - y) + q * (x - y) ^ 2 := by
      linear_combination hq
    rw [hdiff]
    have hder_y : ‖g.derivative.eval y‖ = 1 := by
      have hdist : ‖g.derivative.eval y - g.derivative.eval b‖ < 1 :=
        lt_of_le_of_lt (padic_polynomial_dist g.derivative y b) hy
      have heq : g.derivative.eval y = (g.derivative.eval y - g.derivative.eval b) + g.derivative.eval b := by ring
      rw [heq, PadicInt.norm_add_eq_max_of_ne (by rw [hder]; exact ne_of_lt hdist),
          hder, max_eq_right hdist.le]
    have hxy_lt1 : ‖x - y‖ < 1 := by
      have : x - y = (x - b) + (-(y - b)) := by ring
      rw [this]
      exact PadicInt.norm_lt_one_add hx (by rwa [norm_neg])
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have h1 : ‖g.derivative.eval y * (x - y)‖ = ‖x - y‖ := by
      rw [norm_mul, hder_y, one_mul]
    have h2 : ‖q * (x - y) ^ 2‖ < ‖x - y‖ := by
      rw [norm_mul, norm_pow]
      calc ‖q‖ * ‖x - y‖ ^ 2
          ≤ 1 * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right (PadicInt.norm_le_one q) (by positivity)
        _ = ‖x - y‖ * ‖x - y‖ := by ring
        _ < 1 * ‖x - y‖ := mul_lt_mul_of_pos_right hxy_lt1 hxy_pos
        _ = ‖x - y‖ := one_mul _
    rw [PadicInt.norm_add_eq_max_of_ne (by rw [h1]; exact ne_of_gt h2), h1, max_eq_left h2.le]

private lemma padicInt_mvPoly_lip {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (Q : MvPolynomial σ ℤ_[p]) {x y : σ → ℤ_[p]} {r : ℝ} (hr : 0 ≤ r)
    (hxy : ∀ i, ‖x i - y i‖ ≤ r) :
    ‖MvPolynomial.eval x Q - MvPolynomial.eval y Q‖ ≤ r := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hr]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    have : (MvPolynomial.eval x P₁ + MvPolynomial.eval x P₂) -
        (MvPolynomial.eval y P₁ + MvPolynomial.eval y P₂) =
        (MvPolynomial.eval x P₁ - MvPolynomial.eval y P₁) +
        (MvPolynomial.eval x P₂ - MvPolynomial.eval y P₂) := by ring
    rw [this]
    exact le_trans (PadicInt.nonarchimedean _ _) (max_le ih₁ ih₂)
  | mul_X P i ih =>
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    set A := MvPolynomial.eval x P
    set B := MvPolynomial.eval y P
    have : A * x i - B * y i = (A - B) * x i + B * (x i - y i) := by ring
    rw [this]
    refine le_trans (PadicInt.nonarchimedean _ _) (max_le ?_ ?_)
    · rw [norm_mul]
      exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) ih
    · rw [norm_mul]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) (hxy i)

private lemma padicInt_appr_close {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} {N : ℕ}
    (h : x.appr N = y.appr N) : ‖x - y‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
  have hx := PadicInt.appr_spec N x
  have hy := PadicInt.appr_spec N y
  rw [h] at hx
  have hsub : x - y ∈ Ideal.span {(p : ℤ_[p]) ^ N} := by
    have : x - y = (x - (y.appr N : ℤ_[p])) - (y - (y.appr N : ℤ_[p])) := by ring
    rw [this]
    exact Ideal.sub_mem _ hx hy
  rw [Ideal.mem_span_singleton] at hsub
  rcases hsub with ⟨z, hz⟩
  rw [hz, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one z)

-- ============================================================
-- Module 6: Iterated MvPolynomial.aeval & Core p-adic Step
-- ============================================================

private lemma aeval_iter_eq {τ k : Type} [Field k] (f : τ → k[X]) (a : τ → k) :
    ∀ (m : ℕ) (p : MvPolynomial τ k),
      (((MvPolynomial.aeval (fun i ↦ (f i).toMvPolynomial i)) ^ m) p).aeval a =
      p.aeval (fun i => (f i).eval^[m] (a i))
  | 0, p => by simp
  | m + 1, p => by
    have hstep : ∀ (x : τ → k) (q : MvPolynomial τ k),
        ((MvPolynomial.aeval (fun i ↦ (f i).toMvPolynomial i)) q).aeval x =
        q.aeval (fun i => (f i).eval (x i)) := by
      intro x q
      let Φ₁ : MvPolynomial τ k →ₐ[k] k :=
        (MvPolynomial.aeval x).comp (MvPolynomial.aeval (fun i ↦ (f i).toMvPolynomial i))
      let Φ₂ : MvPolynomial τ k →ₐ[k] k := MvPolynomial.aeval (fun i => (f i).eval (x i))
      have heq : Φ₁ = Φ₂ := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [Φ₁, Φ₂, AlgHom.comp_apply, MvPolynomial.aeval_X]
        have hcomp : ∀ r : k[X], MvPolynomial.aeval x (r.toMvPolynomial i) = r.eval (x i) := by
          intro r
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
                Polynomial.toMvPolynomial_X, map_mul, map_pow, MvPolynomial.aeval_C,
                MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X]
            rfl
        exact hcomp (f i)
      exact AlgHom.congr_fun heq q
    have hpow : ((MvPolynomial.aeval (fun i ↦ (f i).toMvPolynomial i)) ^ (m + 1)) p =
        (MvPolynomial.aeval (fun i ↦ (f i).toMvPolynomial i))
          (((MvPolynomial.aeval (fun i ↦ (f i).toMvPolynomial i)) ^ m) p) := by
      rw [pow_succ']; rfl
    rw [hpow, hstep, aeval_iter_eq f (fun i => (f i).eval (a i)) m p]
    rfl

private lemma padic_elim_var {τ K : Type} [Fintype τ] [DecidableEq τ] [Field K]
    (fK : τ → K[X]) (hfK_deg : ∀ i, 2 ≤ (fK i).natDegree)
    (aK : τ → K) (j : τ)
    (p : ℕ) [Fact p.Prime] (φK : K →+* ℚ_[p])
    (hf_coeff : ∀ i n, ‖((fK i).map φK).coeff n‖ ≤ 1)
    (hf_lc : ∀ i, ‖((fK i).map φK).leadingCoeff‖ = 1)
    (ha_j : ‖φK (aK j)‖ = (p : ℝ))
    (aZp βZp : { i : τ // i ≠ j } → ℤ_[p])
    (haZp_coe : ∀ i : { i : τ // i ≠ j }, (aZp i : ℚ_[p]) = φK (aK i.1))
    (ha_close : ∀ i : { i : τ // i ≠ j }, ‖aZp i - βZp i‖ < 1)
    (hβ_fix : ∀ i : { i : τ // i ≠ j }, ((fK i.1).map φK).eval (βZp i : ℚ_[p]) = (βZp i : ℚ_[p]))
    (hβ_der : ∀ i : { i : τ // i ≠ j }, ‖(((fK i.1).map φK).derivative).eval (βZp i : ℚ_[p])‖ = 1)
    (q : MvPolynomial τ K) (hq_ne : q ≠ 0) (hj_var : j ∈ q.vars)
    (hq_van : ∀ m : ℕ, MvPolynomial.aeval (fun i => (fK i).eval^[m] (aK i)) q = 0) :
    ∃ qD : MvPolynomial τ K, qD ≠ 0 ∧ qD.vars ⊆ q.vars.erase j ∧
      ∀ m : ℕ, MvPolynomial.aeval (fun i => (fK i).eval^[m] (aK i)) qD = 0 := by
  classical
  let σ := { i : τ // i ≠ j }
  let D : ℕ := q.degreeOf j
  have hle_degOf : ∀ d ∈ q.support, d j ≤ D := fun d hd => by
    dsimp only [D]
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun d => d j) hd
  have hD_pos : 1 ≤ D := by
    rw [MvPolynomial.mem_vars] at hj_var
    obtain ⟨d, hd_supp, hj_d⟩ := hj_var
    have hj_pos : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_d)
    have hle := hle_degOf d hd_supp
    omega
  let restrictExp : (τ →₀ ℕ) → (σ →₀ ℕ) := fun d =>
    Finsupp.comapDomain Subtype.val d Subtype.val_injective.injOn
  have hrestrict_inj : ∀ d₁ d₂ : τ →₀ ℕ, d₁ j = d₂ j → restrictExp d₁ = restrictExp d₂ → d₁ = d₂ := by
    intro d₁ d₂ hj_eq hres
    ext i
    by_cases hij : i = j
    · exact hij ▸ hj_eq
    · have h1 := Finsupp.ext_iff.mp hres ⟨i, hij⟩
      simpa [restrictExp] using h1
  let coeffPoly : ℕ → MvPolynomial σ K := fun e =>
    ∑ d ∈ q.support.filter (fun d => d j = e),
      MvPolynomial.monomial (restrictExp d) (q.coeff d)
  let qD_σ : MvPolynomial σ K := coeffPoly D
  have hqD_σ_ne : qD_σ ≠ 0 := by
    have hex_d : ∃ d ∈ q.support, d j = D := by
      have hne_supp : q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hq_ne
      have hdeg_eq : D = q.support.sup (fun d => d j) := by
        dsimp only [D]; rw [MvPolynomial.degreeOf_eq_sup]
      obtain ⟨d, hd_mem, hd_max⟩ := Finset.exists_mem_eq_sup q.support hne_supp (fun d => d j)
      exact ⟨d, hd_mem, (hdeg_eq.trans hd_max).symm⟩
    obtain ⟨d₀, hd₀_supp, hd₀_j⟩ := hex_d
    intro h0
    have hc := congrArg (MvPolynomial.coeff (restrictExp d₀)) h0
    rw [MvPolynomial.coeff_zero] at hc
    dsimp only [qD_σ, coeffPoly] at hc
    rw [MvPolynomial.coeff_sum] at hc
    have hd₀_filt : d₀ ∈ q.support.filter (fun d => d j = D) :=
      Finset.mem_filter.mpr ⟨hd₀_supp, hd₀_j⟩
    rw [Finset.sum_eq_single_of_mem d₀ hd₀_filt] at hc
    · simp only [MvPolynomial.coeff_monomial, if_pos rfl] at hc
      exact (MvPolynomial.mem_support_iff.mp hd₀_supp) hc
    · intro d hd hdd₀
      have hne_res : restrictExp d ≠ restrictExp d₀ := fun heq =>
        hdd₀ (hrestrict_inj d d₀ ((Finset.mem_filter.mp hd).2.trans hd₀_j.symm) heq)
      simp [MvPolynomial.coeff_monomial, hne_res]
  let qD : MvPolynomial τ K := MvPolynomial.rename Subtype.val qD_σ
  have hqD_ne : qD ≠ 0 := fun h0 => by
    apply hqD_σ_ne
    apply MvPolynomial.rename_injective Subtype.val Subtype.val_injective
    rw [map_zero]; exact h0
  have hqD_vars_sub : qD.vars ⊆ q.vars.erase j := by
    intro i hi
    have hsub_ren := MvPolynomial.vars_rename (f := (Subtype.val : σ → τ)) qD_σ
    obtain ⟨⟨i', hi'⟩, hi'_var, rfl⟩ := Finset.mem_image.mp (hsub_ren hi)
    refine Finset.mem_erase.mpr ⟨hi', ?_⟩
    rw [MvPolynomial.mem_vars] at hi'_var
    obtain ⟨e, he_supp, hi'_e⟩ := hi'_var
    have he_coeff : qD_σ.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he_supp
    dsimp only [qD_σ, coeffPoly] at he_coeff
    rw [MvPolynomial.coeff_sum] at he_coeff
    obtain ⟨d, hd_filt, hd_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero he_coeff
    have he_eq : restrictExp d = e := by
      by_contra hnot
      rw [MvPolynomial.coeff_monomial, if_neg hnot] at hd_nz
      exact hd_nz rfl
    have hd_supp : d ∈ q.support := (Finset.mem_filter.mp hd_filt).1
    have hi'_d : d i' ≠ 0 := by
      have := Finsupp.mem_support_iff.mp hi'_e
      rw [← he_eq] at this
      simpa [restrictExp] using this
    exact (MvPolynomial.mem_vars i').mpr ⟨d, hd_supp, Finsupp.mem_support_iff.mpr hi'_d⟩
  let fQp : τ → ℚ_[p][X] := fun i => (fK i).map φK
  let fZp : τ → ℤ_[p][X] := fun i =>
    ∑ n ∈ (fQp i).support, Polynomial.monomial n ⟨(fQp i).coeff n, hf_coeff i n⟩
  have hfZp_map : ∀ i, (fZp i).map (algebraMap ℤ_[p] ℚ_[p]) = fQp i := by
    intro i; ext n
    rw [Polynomial.coeff_map]; dsimp only [fZp]; rw [Polynomial.finset_sum_coeff]
    by_cases hn : n ∈ (fQp i).support
    · rw [Finset.sum_eq_single_of_mem n hn]
      · rw [Polynomial.coeff_monomial_same]; rfl
      · intro m _ hmn; rw [Polynomial.coeff_monomial, if_neg hmn]
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.not_mem_support_iff.mp hn]
      · intro m hm; rw [Polynomial.coeff_monomial, if_neg (fun h : m = n => hn (h ▸ hm))]
  have hfZp_coe : ∀ i (z : ℤ_[p]), (((fZp i).eval z : ℤ_[p]) : ℚ_[p]) = (fQp i).eval (z : ℚ_[p]) := by
    intro i z
    have h1 := poly_eval_map_hom (algebraMap ℤ_[p] ℚ_[p]) (fZp i) z
    rw [hfZp_map i] at h1
    exact h1.symm
  let xQp : ℕ → τ → ℚ_[p] := fun m i => (fQp i).eval^[m] (φK (aK i))
  have hxQp_eq : ∀ m i, xQp m i = φK ((fK i).eval^[m] (aK i)) := by
    intro m i
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [xQp] at ih ⊢
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact poly_eval_map_hom φK (fK i) _
  have hdeg_j : 2 ≤ (fQp j).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective φK.injective]; exact hfK_deg j
  have hx_j_norm : ∀ m, ‖xQp m j‖ = (p : ℝ) ^ ((fQp j).natDegree ^ m) := fun m => by
    have hgt1 : 1 < ‖φK (aK j)‖ := by rw [ha_j]; exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [padic_poly_escape_iter (fQp j) hdeg_j (hf_coeff j) (hf_lc j) hgt1 m, ha_j]
  have hβ_fix_Zp : ∀ i : σ, (fZp i.1).eval (βZp i) = βZp i := fun i =>
    PadicInt.ext ((hfZp_coe i.1 (βZp i)).trans (hβ_fix i))
  have hβ_der_Zp : ∀ i : σ, ‖(fZp i.1).derivative.eval (βZp i)‖ = 1 := fun i => by
    have hder_map : (fZp i.1).derivative.map (algebraMap ℤ_[p] ℚ_[p]) = (fQp i.1).derivative := by
      rw [← hfZp_map i.1, Polynomial.derivative_map]
    have h1 := poly_eval_map_hom (algebraMap ℤ_[p] ℚ_[p]) (fZp i.1).derivative (βZp i)
    rw [hder_map] at h1
    change ‖algebraMap ℤ_[p] ℚ_[p] ((fZp i.1).derivative.eval (βZp i))‖ = 1
    rw [← h1]
    exact hβ_der i
  let yZp : ℕ → σ → ℤ_[p] := fun m i => (fZp i.1).eval^[m] (aZp i)
  have hyZp_coe : ∀ m (i : σ), (yZp m i : ℚ_[p]) = xQp m i.1 := by
    intro m i
    induction m with
    | zero => exact haZp_coe i
    | succ m ih =>
      dsimp only [yZp, xQp]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfZp_coe, ih]
  have hyZp_close : ∀ m (i : σ), ‖yZp m i - βZp i‖ < 1 := by
    intro m i
    induction m with
    | zero => exact ha_close i
    | succ m ih =>
      dsimp only [yZp]
      rw [Function.iterate_succ_apply', ← hβ_fix_Zp i]
      exact lt_of_le_of_lt (padic_polynomial_dist (fZp i.1) _ _) ih
  have hyZp_iso : ∀ (m l : ℕ) (i : σ), ‖yZp (m + 1) i - yZp (l + 1) i‖ = ‖yZp m i - yZp l i‖ := by
    intro m l i
    dsimp only [yZp]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact padicInt_isometry (fZp i.1) (hβ_der_Zp i) (hyZp_close m i) (hyZp_close l i)
  have hyZp_shift : ∀ (s t m : ℕ) (i : σ), ‖yZp (s + m) i - yZp (t + m) i‖ = ‖yZp s i - yZp t i‖ := by
    intro s t m i
    induction m with
    | zero => simp
    | succ m ih => rw [← Nat.add_assoc, ← Nat.add_assoc, hyZp_iso, ih]
  let qQp : ℕ → MvPolynomial σ ℚ_[p] := fun e => MvPolynomial.map φK (coeffPoly e)
  have hqQp_van : ∀ m : ℕ,
      ∑ e ∈ Finset.range (D + 1),
        MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp e) * (xQp m j) ^ e = 0 := by
    intro m
    have hLHS : ∑ e ∈ Finset.range (D + 1),
        MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp e) * (xQp m j) ^ e =
        φK (MvPolynomial.aeval (fun i => (fK i).eval^[m] (aK i)) q) := by
      have h1 : φK (MvPolynomial.aeval (fun i => (fK i).eval^[m] (aK i)) q) =
          MvPolynomial.eval₂ φK (xQp m) q := by
        rw [MvPolynomial.aeval_def, mvPoly_hom_eval₂]
        have hcomp : φK.comp (algebraMap K K) = φK := RingHom.ext fun _ => by simp
        rw [hcomp]
        have hx : (fun i => φK ((fK i).eval^[m] (aK i))) = xQp m := funext fun i => (hxQp_eq m i).symm
        rw [hx]
      rw [h1, MvPolynomial.eval₂_eq']
      rw [← Finset.sum_fiberwise_of_maps_to (s := q.support) (t := Finset.range (D + 1))
        (g := fun d => d j) (fun d hd => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_degOf d hd)))]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [qQp, coeffPoly]
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdj : d j = e := (Finset.mem_filter.mp hd).2
      rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, mul_assoc]
      congr 1
      rw [← hdj]
      have hprod1 : ∏ i ∈ (restrictExp d).support, (yZp m i : ℚ_[p]) ^ (restrictExp d) i =
          ∏ i : σ, (xQp m i.1) ^ d i.1 := by
        rw [← Finset.prod_subset (Finset.subset_univ _)]
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [hyZp_coe m i]; rfl
        · intro i _ hi
          have h0 : d i.1 = 0 := by simpa [restrictExp] using Finsupp.not_mem_support_iff.mp hi
          simp [h0]
      rw [Finsupp.prod, hprod1]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => xQp m i ^ d i) (Finset.mem_univ j), mul_comm]
      congr 1
      refine Finset.prod_bij (fun (i : σ) _ => i.1)
        (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩)
        (fun i₁ _ i₂ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hLHS, hq_van m, map_zero]
  have hex_M₀ : ∃ M₀ : ℕ, ∀ e ∈ Finset.range (D + 1), ∀ s, ‖(qQp e).coeff s‖ ≤ (p : ℝ) ^ M₀ := by
    let allCoeffs : Finset ℚ_[p] :=
      (Finset.range (D + 1)).biUnion (fun e => (qQp e).support.image (qQp e).coeff)
    let B_val : ℝ := 1 + ∑ c ∈ allCoeffs, ‖c‖
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨M₀, hM₀⟩ := exists_nat_pow_gt hp_gt1 B_val
    refine ⟨M₀, fun e he s => ?_⟩
    by_cases hs : s ∈ (qQp e).support
    · have hc_mem : (qQp e).coeff s ∈ allCoeffs :=
        Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image_of_mem _ hs⟩
      have hle1 : ‖(qQp e).coeff s‖ ≤ ∑ c ∈ allCoeffs, ‖c‖ :=
        Finset.single_le_sum (fun c _ => norm_nonneg c) hc_mem
      dsimp only [B_val] at hM₀
      linarith
    · rw [MvPolynomial.not_mem_support_iff.mp hs, norm_zero]; positivity
  obtain ⟨M₀, hM₀⟩ := hex_M₀
  have hqQp_bound : ∀ m : ℕ, ∀ e ∈ Finset.range (D + 1),
      ‖MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp e)‖ ≤ (p : ℝ) ^ M₀ := by
    intro m e he
    rw [MvPolynomial.eval_eq']
    have hterm : ∀ s ∈ (qQp e).support,
        ‖(qQp e).coeff s * ∏ i : σ, (yZp m i : ℚ_[p]) ^ s i‖ ≤ (p : ℝ) ^ M₀ := by
      intro s _
      rw [norm_mul]
      have hprod_le : ‖∏ i : σ, (yZp m i : ℚ_[p]) ^ s i‖ ≤ 1 := by
        rw [norm_prod]
        refine Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => ?_)
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _)
      exact le_trans (mul_le_of_le_one_right (norm_nonneg _) hprod_le) (hM₀ e he s)
    have hsum_le : ∀ (t : Finset (σ →₀ ℕ)),
        (∀ s ∈ t, ‖(qQp e).coeff s * ∏ i : σ, (yZp m i : ℚ_[p]) ^ s i‖ ≤ (p : ℝ) ^ M₀) →
        ‖∑ s ∈ t, (qQp e).coeff s * ∏ i : σ, (yZp m i : ℚ_[p]) ^ s i‖ ≤ (p : ℝ) ^ M₀ := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t' ha ih =>
        intro ht'
        rw [Finset.sum_insert ha]
        exact le_trans (padicNormE.nonarchimedean _ _)
          (max_le (ht' a (Finset.mem_insert_self a t')) (ih fun s hs => ht' s (Finset.mem_insert_of_mem hs)))
    exact hsum_le (qQp e).support hterm
  have hQint_coeff : ∀ s, ‖(p : ℚ_[p]) ^ M₀ * (qQp D).coeff s‖ ≤ 1 := fun s => by
    rw [norm_mul, norm_pow, padicNormE.norm_p]
    have hle := hM₀ D (Finset.mem_range.mpr (Nat.lt_succ_self D)) s
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ M₀ := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    calc ((p : ℝ)⁻¹) ^ M₀ * ‖(qQp D).coeff s‖
        ≤ ((p : ℝ)⁻¹) ^ M₀ * (p : ℝ) ^ M₀ := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by rw [inv_pow, inv_mul_cancel₀ hp_pos.ne']
  let Q_int : MvPolynomial σ ℤ_[p] :=
    ∑ s ∈ (qQp D).support, MvPolynomial.monomial s ⟨(p : ℚ_[p]) ^ M₀ * (qQp D).coeff s, hQint_coeff s⟩
  have hQint_eval : ∀ m : ℕ,
      ((MvPolynomial.eval (yZp m) Q_int : ℤ_[p]) : ℚ_[p]) =
        (p : ℚ_[p]) ^ M₀ * MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp D) := by
    intro m
    dsimp only [Q_int]
    change algebraMap ℤ_[p] ℚ_[p] (MvPolynomial.eval (yZp m) _) = _
    rw [map_sum, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.eval_monomial, map_mul, Finsupp.prod, map_prod]
    have hprod_eq : (∏ i ∈ s.support, algebraMap ℤ_[p] ℚ_[p] (yZp m i ^ s i)) =
        ∏ i : σ, (yZp m i : ℚ_[p]) ^ s i := by
      rw [← Finset.prod_subset (Finset.subset_univ _)]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow]; rfl
      · intro i _ hi
        have h0 : s i = 0 := Finsupp.not_mem_support_iff.mp hi
        simp [h0]
    rw [hprod_eq]
    change ((p : ℚ_[p]) ^ M₀ * (qQp D).coeff s) * _ = _
    rw [mul_assoc]
  have hQint_decay : ∀ m : ℕ,
      ‖MvPolynomial.eval (yZp m) Q_int‖ ≤ (p : ℝ) ^ (-(((fQp j).natDegree ^ m : ℕ) : ℤ)) := by
    intro m
    have hvan := hqQp_van m
    rw [Finset.sum_range_succ] at hvan
    have hlead_eq : MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp D) * (xQp m j) ^ D =
        -(∑ e ∈ Finset.range D,
          MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp e) * (xQp m j) ^ e) :=
      eq_neg_of_add_eq_zero_right hvan
    have hxj_gt1 : 1 < ‖xQp m j‖ := by
      rw [hx_j_norm m]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      exact one_lt_pow₀ hp1 (pow_pos (by omega) m).ne'
    have hsum_le : ‖∑ e ∈ Finset.range D,
        MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp e) * (xQp m j) ^ e‖ ≤
        (p : ℝ) ^ M₀ * ‖xQp m j‖ ^ (D - 1) := by
      have hterm : ∀ e ∈ Finset.range D,
          ‖MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp e) * (xQp m j) ^ e‖ ≤
            (p : ℝ) ^ M₀ * ‖xQp m j‖ ^ (D - 1) := by
        intro e he
        have hilt : e ≤ D - 1 := by have := Finset.mem_range.mp he; omega
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hqQp_bound m e (Finset.mem_range.mpr (by omega)))
          (pow_le_pow_right₀ hxj_gt1.le hilt) (by positivity) (by positivity)
      have haux : ∀ (t : Finset ℕ),
          (∀ e ∈ t, ‖MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp e) * (xQp m j) ^ e‖ ≤
            (p : ℝ) ^ M₀ * ‖xQp m j‖ ^ (D - 1)) →
          ‖∑ e ∈ t, MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp e) * (xQp m j) ^ e‖ ≤
            (p : ℝ) ^ M₀ * ‖xQp m j‖ ^ (D - 1) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp; positivity
        | @insert a t' ha ih =>
          intro ht'
          rw [Finset.sum_insert ha]
          exact le_trans (padicNormE.nonarchimedean _ _)
            (max_le (ht' a (Finset.mem_insert_self a t')) (ih fun e he => ht' e (Finset.mem_insert_of_mem he)))
      exact haux (Finset.range D) hterm
    have hqD_le : ‖MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp D)‖ * ‖xQp m j‖ ^ D ≤
        (p : ℝ) ^ M₀ * ‖xQp m j‖ ^ (D - 1) := by
      rw [← norm_pow, ← norm_mul, hlead_eq, norm_neg]
      exact hsum_le
    have hxj_pos : 0 < ‖xQp m j‖ := lt_trans zero_lt_one hxj_gt1
    have hpow_eq : ‖xQp m j‖ ^ D = ‖xQp m j‖ ^ (D - 1) * ‖xQp m j‖ := by
      rw [← pow_succ, Nat.sub_add_cancel hD_pos]
    rw [hpow_eq] at hqD_le
    have hqD_le2 : ‖MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp D)‖ * ‖xQp m j‖ ≤ (p : ℝ) ^ M₀ := by
      have hpos' : 0 < ‖xQp m j‖ ^ (D - 1) := pow_pos hxj_pos _
      nlinarith
    have hQint_norm : ‖MvPolynomial.eval (yZp m) Q_int‖ =
        ((p : ℝ) ^ M₀)⁻¹ * ‖MvPolynomial.eval (fun i : σ => (yZp m i : ℚ_[p])) (qQp D)‖ := by
      change ‖((MvPolynomial.eval (yZp m) Q_int : ℤ_[p]) : ℚ_[p])‖ = _
      rw [hQint_eval m, norm_mul, norm_pow, padicNormE.norm_p, inv_pow]
    rw [hQint_norm]
    have hpM_pos : (0 : ℝ) < (p : ℝ) ^ M₀ := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    have hinv_eq : (p : ℝ) ^ (-(((fQp j).natDegree ^ m : ℕ) : ℤ)) = ‖xQp m j‖⁻¹ := by
      rw [hx_j_norm m, zpow_neg, zpow_natCast]
    rw [hinv_eq, inv_mul_le_iff₀ hpM_pos, le_mul_inv_iff₀ hxj_pos]
    linarith
  have hQint_zero : ∀ m₀ : ℕ, MvPolynomial.eval (yZp m₀) Q_int = 0 := by
    intro m₀
    have hnorm_le_all : ∀ N : ℕ, ‖MvPolynomial.eval (yZp m₀) Q_int‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      intro N
      let approx : ℕ → (σ → Fin (p ^ N)) := fun m i => ⟨(yZp m i).appr N, (yZp m i).appr_lt N⟩
      obtain ⟨s, t, hst_ne, hst_eq⟩ := Finite.exists_ne_map_eq_of_infinite approx
      have hex_lt : ∃ s₁ t₁ : ℕ, s₁ < t₁ ∧ approx s₁ = approx t₁ := by
        rcases lt_or_gt_of_ne hst_ne with h | h
        · exact ⟨s, t, h, hst_eq⟩
        · exact ⟨t, s, h, hst_eq.symm⟩
      obtain ⟨s₁, t₁, hs₁t₁, happrox_eq⟩ := hex_lt
      let r : ℕ := t₁ - s₁
      have hr_pos : 1 ≤ r := by omega
      have ht₁_eq : t₁ = r + s₁ := by omega
      have h0r_close : ∀ i : σ, ‖yZp 0 i - yZp r i‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
        intro i
        rw [← hyZp_shift 0 r s₁ i, zero_add, ← ht₁_eq]
        exact padicInt_appr_close (congrArg Fin.val (congrFun happrox_eq i))
      have hur_close : ∀ (u : ℕ) (i : σ), ‖yZp m₀ i - yZp (m₀ + u * r) i‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
        intro u i
        induction u with
        | zero => simp
        | succ u ih =>
          have hstep : ‖yZp (m₀ + u * r) i - yZp (m₀ + (u + 1) * r) i‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
            have h1 : m₀ + (u + 1) * r = r + (m₀ + u * r) := by ring
            have h2 : m₀ + u * r = 0 + (m₀ + u * r) := (zero_add _).symm
            rw [h1]
            nth_rw 1 [h2]
            rw [hyZp_shift 0 r (m₀ + u * r) i]
            exact h0r_close i
          have hsplit : yZp m₀ i - yZp (m₀ + (u + 1) * r) i =
              (yZp m₀ i - yZp (m₀ + u * r) i) + (yZp (m₀ + u * r) i - yZp (m₀ + (u + 1) * r) i) := by ring
          rw [hsplit]
          exact le_trans (PadicInt.nonarchimedean _ _) (max_le ih hstep)
      have hlip := padicInt_mvPoly_lip Q_int (r := (p : ℝ) ^ (-(N : ℤ))) (by positivity) (hur_close N)
      have hdecay := hQint_decay (m₀ + N * r)
      have hpow_ge : N ≤ (fQp j).natDegree ^ (m₀ + N * r) := by
        have h1 : N ≤ m₀ + N * r := by
          have : N ≤ N * r := Nat.le_mul_of_pos_right N (by omega)
          omega
        have h2 : m₀ + N * r < 2 ^ (m₀ + N * r) := Nat.lt_two_pow_self
        have h3 : 2 ^ (m₀ + N * r) ≤ (fQp j).natDegree ^ (m₀ + N * r) := Nat.pow_le_pow_left hdeg_j _
        omega
      have hdecay' : ‖MvPolynomial.eval (yZp (m₀ + N * r)) Q_int‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
        refine le_trans hdecay ?_
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        exact zpow_le_zpow_right₀ hp1 (by omega)
      have hsplit : MvPolynomial.eval (yZp m₀) Q_int =
          (MvPolynomial.eval (yZp m₀) Q_int - MvPolynomial.eval (yZp (m₀ + N * r)) Q_int) +
          MvPolynomial.eval (yZp (m₀ + N * r)) Q_int := by ring
      rw [hsplit]
      exact le_trans (PadicInt.nonarchimedean _ _) (max_le hlip hdecay')
    exact Classical.by_contradiction fun hne => by
      have hpos : 0 < ‖MvPolynomial.eval (yZp m₀) Q_int‖ := norm_pos_iff.mpr hne
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      obtain ⟨N, hN⟩ := exists_nat_pow_gt hp1 (‖MvPolynomial.eval (yZp m₀) Q_int‖⁻¹)
      have hle := hnorm_le_all N
      rw [zpow_neg, zpow_natCast] at hle
      have hlt : ((p : ℝ) ^ N)⁻¹ < ‖MvPolynomial.eval (yZp m₀) Q_int‖ := by
        rw [inv_lt_comm₀ (by positivity) hpos]
        exact hN
      linarith
  refine ⟨qD, hqD_ne, hqD_vars_sub, fun m₀ => ?_⟩
  apply φK.injective
  rw [map_zero]
  have hpM_ne : (p : ℚ_[p]) ^ M₀ ≠ 0 := pow_ne_zero M₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h0 : (p : ℚ_[p]) ^ M₀ * MvPolynomial.eval (fun i : σ => (yZp m₀ i : ℚ_[p])) (qQp D) = 0 := by
    rw [← hQint_eval m₀, hQint_zero m₀, PadicInt.coe_zero]
  have h1 : MvPolynomial.eval (fun i : σ => (yZp m₀ i : ℚ_[p])) (qQp D) = 0 :=
    (mul_eq_zero.mp h0).resolve_left hpM_ne
  have h2 : φK (MvPolynomial.aeval (fun i => (fK i).eval^[m₀] (aK i)) qD) =
      MvPolynomial.eval (fun i : σ => (yZp m₀ i : ℚ_[p])) (qQp D) := by
    dsimp only [qD, qQp, qD_σ]
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_def, mvPoly_hom_eval₂,
        MvPolynomial.eval_map]
    have hcomp : φK.comp (algebraMap K K) = φK := RingHom.ext fun _ => by simp
    rw [hcomp]
    have hx : (fun i : σ => φK (((fun i => (fK i).eval^[m₀] (aK i)) ∘ Subtype.val) i)) =
        (fun i : σ => (yZp m₀ i : ℚ_[p])) := funext fun i => by
      rw [Function.comp_apply, hyZp_coe m₀ i, hxQp_eq m₀ i.1]
    rw [hx]
  rw [h2, h1]

private lemma exists_splitting_fixed_points {τ K : Type} [Fintype τ] [Field K] [CharZero K]
    (fK : τ → K[X]) (hfK_deg : ∀ i, 2 ≤ (fK i).natDegree) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (β : τ → L), ∀ i, Polynomial.aeval (β i) (fK i) = β i ∧
        Polynomial.aeval (β i) (fK i).derivative ≠ 0 := by
  classical
  let gK : τ → K[X] := fun i => fK i - Polynomial.X
  let dK : τ → K[X] := fun i => EuclideanDomain.gcd (gK i) (fK i).derivative
  let hK : τ → K[X] := fun i => gK i / dK i
  have hgK_deg : ∀ i, (gK i).natDegree = (fK i).natDegree := fun i => by
    dsimp only [gK]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    have := hfK_deg i
    rw [Polynomial.natDegree_X]; omega
  have hgK_ne : ∀ i, gK i ≠ 0 := fun i h0 => by
    have := hgK_deg i; rw [h0, Polynomial.natDegree_zero] at this; have := hfK_deg i; omega
  have hfK'_ne : ∀ i, (fK i).derivative ≠ 0 := fun i h0 => by
    have hdeg := hfK_deg i
    have hcoeff : ((fK i).derivative).coeff ((fK i).natDegree - 1) =
        ((fK i).natDegree : K) * (fK i).leadingCoeff := by
      rw [Polynomial.coeff_derivative]
      have h1 : (fK i).natDegree - 1 + 1 = (fK i).natDegree := by omega
      rw [h1, Polynomial.leadingCoeff]
      have hcast : (((fK i).natDegree - 1 : ℕ) : K) + 1 = ((fK i).natDegree : K) := by
        exact_mod_cast h1
      rw [← hcast]; ring
    rw [h0, Polynomial.coeff_zero] at hcoeff
    have hlc : (fK i).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega)
    have hnat : ((fK i).natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hnat hlc hcoeff.symm
  have hdK_dvd_g : ∀ i, dK i ∣ gK i := fun i => EuclideanDomain.gcd_dvd_left _ _
  have hdK_dvd_f' : ∀ i, dK i ∣ (fK i).derivative := fun i => EuclideanDomain.gcd_dvd_right _ _
  have hdK_ne : ∀ i, dK i ≠ 0 := fun i h0 => hgK_ne i (zero_dvd_iff.mp (h0 ▸ hdK_dvd_g i))
  have hhK_mul : ∀ i, dK i * hK i = gK i := fun i =>
    EuclideanDomain.mul_div_cancel' (hdK_ne i) (hdK_dvd_g i)
  have hhK_ne : ∀ i, hK i ≠ 0 := fun i h0 => by
    have := hhK_mul i; rw [h0, mul_zero] at this; exact hgK_ne i this.symm
  have hhK_deg : ∀ i, 1 ≤ (hK i).natDegree := fun i => by
    have h1 := congrArg Polynomial.natDegree (hhK_mul i)
    rw [Polynomial.natDegree_mul (hdK_ne i) (hhK_ne i), hgK_deg i] at h1
    have hdle : (dK i).natDegree ≤ (fK i).derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd (hdK_dvd_f' i) (hfK'_ne i)
    have hf'le : (fK i).derivative.natDegree ≤ (fK i).natDegree - 1 :=
      Polynomial.natDegree_derivative_le (fK i)
    have hfd_i := hfK_deg i
    omega
  let H : K[X] := ∏ i : τ, hK i
  have hH_ne : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hhK_ne i
  let L := Polynomial.SplittingField H
  have hH_splits : Polynomial.Splits (algebraMap K L) H := Polynomial.SplittingField.splits H
  have hhi_splits : ∀ i : τ, Polynomial.Splits (algebraMap K L) (hK i) := fun i =>
    Polynomial.splits_of_splits_of_dvd (algebraMap K L) hH_ne hH_splits
      (Finset.dvd_prod_of_mem hK (Finset.mem_univ i))
  have hex_β : ∀ i : τ, ∃ β : L,
      Polynomial.aeval β (fK i) = β ∧ Polynomial.aeval β (fK i).derivative ≠ 0 := by
    intro i
    have hdeg_ne : (hK i).degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
      have := hhK_deg i; omega
    obtain ⟨β, hβ_root⟩ := Polynomial.exists_root_of_splits (algebraMap K L) (hhi_splits i) hdeg_ne
    have hβ_h : Polynomial.aeval β (hK i) = 0 := hβ_root
    have hβ_g : Polynomial.aeval β (gK i) = 0 := by
      rw [← hhK_mul i, map_mul, hβ_h, mul_zero]
    have hβ_fix : Polynomial.aeval β (fK i) = β := by
      have : Polynomial.aeval β (fK i - Polynomial.X) = 0 := hβ_g
      rw [map_sub, Polynomial.aeval_X] at this
      exact sub_eq_zero.mp this
    refine ⟨β, hβ_fix, ?_⟩
    intro hder0
    have hdvd_h : Polynomial.X - Polynomial.C β ∣ (hK i).map (algebraMap K L) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map,
          ← Polynomial.aeval_def]
      exact hβ_h
    have hdvd_d : Polynomial.X - Polynomial.C β ∣ (dK i).map (algebraMap K L) := by
      have hgcd_map : Associated ((dK i).map (algebraMap K L))
          (EuclideanDomain.gcd ((gK i).map (algebraMap K L)) ((fK i).derivative.map (algebraMap K L))) := by
        refine associated_of_dvd_dvd ?_ ?_
        · exact EuclideanDomain.dvd_gcd (Polynomial.map_dvd _ (hdK_dvd_g i))
            (Polynomial.map_dvd _ (hdK_dvd_f' i))
        · have hbez := EuclideanDomain.gcd_eq_gcd_ab (gK i) (fK i).derivative
          have hmap := congrArg (Polynomial.map (algebraMap K L)) hbez
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul] at hmap
          dsimp only [dK]; rw [hmap]
          exact dvd_add
            (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
            (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
      have hdvd_gL : Polynomial.X - Polynomial.C β ∣ (gK i).map (algebraMap K L) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map,
            ← Polynomial.aeval_def]
        exact hβ_g
      have hdvd_f'L : Polynomial.X - Polynomial.C β ∣ (fK i).derivative.map (algebraMap K L) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map,
            ← Polynomial.aeval_def]
        exact hder0
      exact (hgcd_map.dvd_iff_dvd_right).mpr (EuclideanDomain.dvd_gcd hdvd_gL hdvd_f'L)
    have hdvd_sq : (Polynomial.X - Polynomial.C β) ^ 2 ∣ (gK i).map (algebraMap K L) := by
      rw [← hhK_mul i, Polynomial.map_mul, sq]
      exact mul_dvd_mul hdvd_d hdvd_h
    rcases hdvd_sq with ⟨Q, hQ⟩
    have hderiv := congrArg Polynomial.derivative hQ
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one] at hderiv
    have heval := congrArg (Polynomial.eval β) hderiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_pow two_ne_zero, zero_mul,
      add_zero] at heval
    have hrhs0 : ((2 : ℕ) : L) * (0 : L) ^ (2 - 1) * Q.eval β = 0 := by simp
    rw [hrhs0] at heval
    have hg'_eval : ((gK i).map (algebraMap K L)).derivative.eval β = -1 := by
      dsimp only [gK]
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.derivative_map]
      have : ((fK i).derivative.map (algebraMap K L)).eval β = 0 := by
        rwa [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      rw [this, zero_sub]
    rw [hg'_eval] at heval
    exact neg_ne_zero.mpr one_ne_zero heval
  exact ⟨L, inferInstance, inferInstance, inferInstance, fun i => (hex_β i).choose,
    fun i => (hex_β i).choose_spec⟩

private lemma exists_cassels_primes_for_fg {k L : Type} [Field k] [CharZero k]
    [Field L] [CharZero L] [Algebra ℚ L]
    (S : Finset k)
    [Algebra (IntermediateField.adjoin ℚ (S : Set k)) L]
    [IsScalarTower ℚ (IntermediateField.adjoin ℚ (S : Set k)) L]
    [FiniteDimensional (IntermediateField.adjoin ℚ (S : Set k)) L]
    (S_L : Finset L) (r : ℕ) :
    ∃ (p : Fin r → ℕ) (_ : ∀ j, Fact (p j).Prime),
      StrictMono p ∧
      ∀ j : Fin r, ∃ φ : L →+* ℚ_[p j], ∀ z ∈ S_L, ‖φ z‖ ≤ 1 := by
  classical
  let K : IntermediateField ℚ k := IntermediateField.adjoin ℚ (S : Set k)
  let S_L0 : Finset L := S.attach.image (fun x => algebraMap K L ⟨x.1, IntermediateField.subset_adjoin ℚ _ x.2⟩)
  let indSets : Finset (Finset L) :=
    S_L0.powerset.filter (fun T => AlgebraicIndependent ℚ (fun x : T => (x : L)))
  have hind_ne : indSets.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    rw [algebraicIndependent_iff_injective_aeval]
    intro P Q hPQ
    have hconst : ∀ R : MvPolynomial (∅ : Finset L) ℚ,
        R = MvPolynomial.C (MvPolynomial.eval (fun x => absurd x.2 (Finset.not_mem_empty _)) R) := by
      intro R
      apply MvPolynomial.ext; intro d
      have hd : d = 0 := by ext ⟨_, hx⟩; exact absurd hx (Finset.not_mem_empty _)
      subst hd
      rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exfalso; apply hb; ext ⟨_, hx⟩; exact absurd hx (Finset.not_mem_empty _)
      · intro h0; simp [MvPolynomial.not_mem_support_iff.mp h0]
    rw [hconst P, hconst Q] at hPQ ⊢
    simp only [MvPolynomial.aeval_C] at hPQ
    exact congrArg MvPolynomial.C ((algebraMap ℚ L).injective hPQ)
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image indSets Finset.card hind_ne
  have hT_sub : T ⊆ S_L0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_ind : AlgebraicIndependent ℚ (fun x : T => (x : L)) := (Finset.mem_filter.mp hT_mem).2
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let t : Fin T.card → L := fun i => (eT i : L)
  have ht_ind : AlgebraicIndependent ℚ t := hT_ind.comp eT eT.injective
  let F : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range t)
  have hS_alg : ∀ x ∈ S_L0, IsAlgebraic F x := by
    intro x hx
    by_cases hxT : x ∈ T
    · have hxF : x ∈ F := IntermediateField.subset_adjoin ℚ (Set.range t)
        ⟨eT.symm ⟨x, hxT⟩, by simp [t]⟩
      exact isAlgebraic_algebraMap (R := F) (⟨x, hxF⟩ : F)
    · let T' : Finset L := insert x T
      have hnot_ind : ¬ AlgebraicIndependent ℚ (fun y : T' => (y : L)) := by
        intro hind
        have hmem : T' ∈ indSets :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hT_sub), hind⟩
        have hle := hT_max T' hmem
        have hcard : T'.card = T.card + 1 := Finset.card_insert_of_not_mem hxT
        omega
      let eOpt : Option (Fin T.card) ≃ T' :=
        { toFun := fun o => match o with
            | none => ⟨x, Finset.mem_insert_self x T⟩
            | some i => ⟨t i, Finset.mem_insert_of_mem (eT i).2⟩
          invFun := fun y => if h : y.1 = x then none
            else some (eT.symm ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h⟩)
          left_inv := fun o => by
            cases o with
            | none => simp
            | some i =>
              have hne : t i ≠ x := fun h => hxT (h ▸ (eT i).2)
              simp [hne, t]
          right_inv := fun y => by
            by_cases h : y.1 = x
            · apply Subtype.ext; simp [h]
            · apply Subtype.ext; simp [h, t] }
      have hnot_opt : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin T.card) => (eOpt o : L)) := by
        intro hind
        have hcomp := hind.comp eOpt.symm eOpt.symm.injective
        exact hnot_ind (by convert hcomp using 1; ext y; simp)
      rw [algebraicIndependent_iff] at hnot_opt
      push_neg at hnot_opt
      obtain ⟨P, hP_eval, hP_ne⟩ := hnot_opt
      let Q : Polynomial (MvPolynomial (Fin T.card) ℚ) := MvPolynomial.optionEquivLeft ℚ (Fin T.card) P
      have hQ_ne : Q ≠ 0 := fun h => hP_ne ((MvPolynomial.optionEquivLeft ℚ _).injective (by rw [map_zero]; exact h))
      let evF : MvPolynomial (Fin T.card) ℚ →+* F :=
        (MvPolynomial.aeval (fun i : Fin T.card => (⟨t i,
          IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F))).toRingHom
      have hevF_val : ∀ R : MvPolynomial (Fin T.card) ℚ, (evF R : L) = MvPolynomial.aeval t R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C a => simp [evF]
        | add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, map_add]
          change (evF p₁ : L) + (evF p₂ : L) = _
          rw [ih₁, ih₂]
        | mul_X p₁ j ih =>
          rw [map_mul, map_mul]
          change (evF p₁ : L) * (evF (MvPolynomial.X j) : L) = _
          rw [ih]; simp [evF]
      have hevF_inj : Function.Injective evF := by
        intro a b hab
        have := congrArg Subtype.val hab
        rw [hevF_val a, hevF_val b] at this
        exact (algebraicIndependent_iff_injective_aeval.mp ht_ind) this
      let QF : F[X] := Q.map evF
      have hQF_ne : QF ≠ 0 := fun h => hQ_ne (Polynomial.map_injective evF hevF_inj (by rw [Polynomial.map_zero]; exact h))
      have hQF_eval : Polynomial.aeval x QF = 0 := by
        have hcomp : ∀ R : MvPolynomial (Option (Fin T.card)) ℚ,
            Polynomial.aeval x ((MvPolynomial.optionEquivLeft ℚ (Fin T.card) R).map evF) =
            MvPolynomial.aeval (fun o : Option (Fin T.card) => (eOpt o : L)) R := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C a =>
            rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_C]
            change (evF (MvPolynomial.C a) : L) = _
            rw [hevF_val]; simp
          | add p₁ p₂ ih₁ ih₂ =>
            rw [map_add (MvPolynomial.optionEquivLeft ℚ (Fin T.card)), Polynomial.map_add,
                Polynomial.aeval_add, map_add, ih₁, ih₂]
          | mul_X p₁ o ih =>
            rw [map_mul (MvPolynomial.optionEquivLeft ℚ (Fin T.card)), Polynomial.map_mul,
                Polynomial.aeval_mul, map_mul, ih]
            congr 1
            cases o with
            | none =>
              rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.aeval_X, MvPolynomial.aeval_X]
              rfl
            | some i =>
              rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_X]
              change (evF (MvPolynomial.X i) : L) = t i
              rw [hevF_val]; simp
        rw [hcomp P, hP_eval]
      exact ⟨QF, hQF_ne, hQF_eval⟩
  haveI hFL_fin : FiniteDimensional F L := by
    let FK : IntermediateField F L := IntermediateField.adjoin F (S_L0 : Set L)
    haveI : FiniteDimensional F FK :=
      IntermediateField.finiteDimensional_adjoin (fun x hx => (hS_alg x hx).isIntegral)
    have hK_le : ∀ z : K, algebraMap K L z ∈ FK := by
      intro ⟨z, hz⟩
      let S_good : Set k := { y : k | ∃ hy : y ∈ K, algebraMap K L ⟨y, hy⟩ ∈ FK }
      let K' : IntermediateField ℚ k :=
        { carrier := S_good
          mul_mem' := by
            rintro a b ⟨ha, haF⟩ ⟨hb, hbF⟩
            exact ⟨K.mul_mem ha hb, by
              have : (⟨a * b, K.mul_mem ha hb⟩ : K) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
              rw [this, map_mul]; exact FK.mul_mem haF hbF⟩
          one_mem' := ⟨K.one_mem, by
            have : (⟨1, K.one_mem⟩ : K) = 1 := rfl
            rw [this, map_one]; exact FK.one_mem⟩
          add_mem' := by
            rintro a b ⟨ha, haF⟩ ⟨hb, hbF⟩
            exact ⟨K.add_mem ha hb, by
              have : (⟨a + b, K.add_mem ha hb⟩ : K) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
              rw [this, map_add]; exact FK.add_mem haF hbF⟩
          zero_mem' := ⟨K.zero_mem, by
            have : (⟨0, K.zero_mem⟩ : K) = 0 := rfl
            rw [this, map_zero]; exact FK.zero_mem⟩
          inv_mem' := by
            rintro a ⟨ha, haF⟩
            exact ⟨K.inv_mem ha, by
              have : (⟨a⁻¹, K.inv_mem ha⟩ : K) = ⟨a, ha⟩⁻¹ := rfl
              rw [this, map_inv₀]; exact FK.inv_mem haF⟩
          algebraMap_mem' := fun q => ⟨K.algebraMap_mem q, by
            have : (⟨algebraMap ℚ k q, K.algebraMap_mem q⟩ : K) = algebraMap ℚ K q := rfl
            rw [this, ← IsScalarTower.algebraMap_apply ℚ K L, IsScalarTower.algebraMap_apply ℚ F L]
            exact FK.algebraMap_mem (algebraMap ℚ F q)⟩ }
      have hle : K ≤ K' := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        show y ∈ S_good
        refine ⟨IntermediateField.subset_adjoin ℚ _ hy, IntermediateField.subset_adjoin F _ ?_⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
      obtain ⟨_, hmem⟩ := hle hz
      exact hmem
    let bKL := Module.finBasis K L
    have hFK_L : Module.Finite FK L := by
      rw [Module.finite_def, Submodule.fg_def]
      refine ⟨Set.range bKL, Set.finite_range bKL, ?_⟩
      rw [eq_top_iff]
      intro x _
      have hx_sum : x = ∑ i, bKL.repr x i • bKL i := (bKL.sum_repr x).symm
      rw [hx_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hc : algebraMap K L (bKL.repr x i) ∈ FK := hK_le (bKL.repr x i)
      have hsmul : bKL.repr x i • bKL i = (⟨algebraMap K L (bKL.repr x i), hc⟩ : FK) • bKL i := by
        rw [Algebra.smul_def]; rfl
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact Module.Finite.trans FK L
  haveI : Algebra.IsSeparable F L := inferInstance
  obtain ⟨θ, hθ_top⟩ := Field.exists_primitive_element F L
  have hθ_int : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hcast : ∀ {a b : ℕ} [Fact a.Prime] [Fact b.Prime], a = b →
      (∃ φ : L →+* ℚ_[a], ∀ z ∈ S_L, ‖φ z‖ ≤ 1) →
      (∃ φ : L →+* ℚ_[b], ∀ z ∈ S_L, ‖φ z‖ ≤ 1) := by
    rintro a b _ _ rfl h; exact h
  induction r with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun a => a.elim0, fun j => j.elim0⟩
  | succ r ih =>
    obtain ⟨p₀, hp₀, hmono₀, hφ₀⟩ := ih
    let B : ℕ := if h : r = 0 then 2 else p₀ ⟨r - 1, by omega⟩
    obtain ⟨q, hq, hq_gt, φq, hφq⟩ := cassels_embedding ht_ind θ hθ_int hθ_top S_L B
    let p : Fin (r + 1) → ℕ := Fin.snoc p₀ q
    have hp : ∀ j : Fin (r + 1), Fact (p j).Prime := fun j =>
      Fin.lastCases (by dsimp only [p]; rw [Fin.snoc_last]; exact hq)
        (fun i => by dsimp only [p]; rw [Fin.snoc_castSucc]; exact hp₀ i) j
    have hmono : StrictMono p := by
      intro a b hab
      refine Fin.lastCases (motive := fun a => a < b → p a < p b) ?_ (fun a' => ?_) a hab
      · intro h; exact absurd h (not_lt.mpr (Fin.le_last b))
      · refine Fin.lastCases (motive := fun b => a'.castSucc < b → p a'.castSucc < p b) ?_ (fun b' => ?_) b
        · intro _
          dsimp only [p]; rw [Fin.snoc_castSucc, Fin.snoc_last]
          have hr0 : r ≠ 0 := by omega
          have hB : B = p₀ ⟨r - 1, by omega⟩ := dif_neg hr0
          have hle : p₀ a' ≤ p₀ ⟨r - 1, by omega⟩ := hmono₀.monotone (by
            show (a' : ℕ) ≤ r - 1; omega)
          omega
        · intro h
          dsimp only [p]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hmono₀ (Fin.castSucc_lt_castSucc_iff.mp h)
    refine ⟨p, hp, hmono, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact hcast (by dsimp only [p]; rw [Fin.snoc_last]) ⟨φq, hφq⟩
    · exact hcast (by dsimp only [p]; rw [Fin.snoc_castSucc]) (hφ₀ i)

private def mkPadicInt {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, hx⟩

private lemma crt_padic_close {p pi u b : ℕ} [Fact p.Prime] [Fact pi.Prime]
    (hp_ne : pi ≠ p) (hmod : u ≡ pi * b [MOD p])
    {K : Type} [Field K] (φK : K →+* ℚ_[p]) :
    ∃ hle : ‖φK ((u : K) / (pi : K))‖ ≤ 1,
      ‖mkPadicInt (φK ((u : K) / (pi : K))) hle - (b : ℤ_[p])‖ < 1 := by
  have hp_ndvd : ¬ (p ∣ pi) := fun h =>
    hp_ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : pi.Prime)).mp h).symm
  have hden_norm_Z : ‖(pi : ℤ_[p])‖ = 1 := by
    have h1 : ¬ ‖((pi : ℤ) : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      exact fun h => hp_ndvd (Int.natCast_dvd_natCast.mp h)
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h1)
  have hden_norm_Q : ‖(pi : ℚ_[p])‖ = 1 := hden_norm_Z
  have hφK_a : φK ((u : K) / (pi : K)) = (u : ℚ_[p]) / (pi : ℚ_[p]) := by
    simp [map_div₀, map_natCast]
  have hle : ‖φK ((u : K) / (pi : K))‖ ≤ 1 := by
    rw [hφK_a, norm_div, hden_norm_Q, div_one]
    exact PadicInt.norm_le_one (u : ℤ_[p])
  refine ⟨hle, ?_⟩
  have hdvd_int : (p : ℤ) ∣ ((u : ℤ) - (pi : ℤ) * (b : ℤ)) := by
    have h := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod.symm)
    simpa [Nat.cast_mul] using h
  have hnum_lt : ‖(u : ℤ_[p]) - (pi : ℤ_[p]) * (b : ℤ_[p])‖ < 1 := by
    have hcast : (((u : ℤ) - (pi : ℤ) * (b : ℤ) : ℤ) : ℤ_[p]) =
        (u : ℤ_[p]) - (pi : ℤ_[p]) * (b : ℤ_[p]) := by push_cast; ring
    rw [← hcast]
    exact (PadicInt.norm_int_lt_one_iff_dvd ((u : ℤ) - (pi : ℤ) * (b : ℤ))).mpr hdvd_int
  have hmul_eq : (pi : ℤ_[p]) * (mkPadicInt (φK ((u : K) / (pi : K))) hle - (b : ℤ_[p])) =
      (u : ℤ_[p]) - (pi : ℤ_[p]) * (b : ℤ_[p]) := by
    apply PadicInt.ext
    have hp0 : (pi : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : pi.Prime).ne_zero
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_natCast]
    change (pi : ℚ_[p]) * (φK ((u : K) / (pi : K)) - (b : ℚ_[p])) = (u : ℚ_[p]) - (pi : ℚ_[p]) * (b : ℚ_[p])
    rw [hφK_a]
    field_simp
  have hnm := congrArg norm hmul_eq
  rw [norm_mul, hden_norm_Z, one_mul] at hnm
  rwa [hnm]

private lemma crt_padic_self_norm {p u : ℕ} [Fact p.Prime] (hmod : u ≡ 1 [MOD p])
    {K : Type} [Field K] (φK : K →+* ℚ_[p]) :
    ‖φK ((u : K) / (p : K))‖ = (p : ℝ) := by
  have hφK_a : φK ((u : K) / (p : K)) = (u : ℚ_[p]) / (p : ℚ_[p]) := by
    simp [map_div₀, map_natCast]
  rw [hφK_a, norm_div, padicNormE.norm_p]
  have hu_ndvd : ¬ (p ∣ u) := by
    intro hdvd
    have h1 : p ∣ 1 := Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hdvd)
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one h1) (by have := (Fact.out : p.Prime).two_le; omega)
  have hu_norm : ‖(u : ℚ_[p])‖ = 1 := by
    have h1 : ¬ ‖((u : ℤ) : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact fun h => hu_ndvd (Int.natCast_dvd_natCast.mp h)
    have h2 : ‖((u : ℤ) : ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h1)
    simpa [PadicInt.norm_def] using h2
  rw [hu_norm, div_inv_eq_mul, one_mul]

private lemma lift_nonvanishing_from_subfield {τ K k : Type} [Field K] [Field k] [Algebra K k]
    (fK : τ → K[X]) (f : τ → k[X])
    (hfK_map : ∀ i, (fK i).map (algebraMap K k) = f i)
    (aK : τ → K)
    (hmain_K : ∀ q : MvPolynomial τ K, q ≠ 0 →
      ∃ m : ℕ, MvPolynomial.aeval (fun i => (fK i).eval^[m] (aK i)) q ≠ 0)
    (p : MvPolynomial τ k) (hp : p ≠ 0) :
    ∃ m : ℕ, MvPolynomial.aeval (fun i => (f i).eval^[m] (algebraMap K k (aK i))) p ≠ 0 := by
  classical
  let B := Basis.ofVectorSpace K k
  have hex_d : ∃ d : τ →₀ ℕ, p.coeff d ≠ 0 :=
    Classical.by_contradiction fun h =>
      hp (MvPolynomial.ext p 0 fun d => by rw [MvPolynomial.coeff_zero]; exact Classical.not_not.mp fun hne => h ⟨d, hne⟩)
  obtain ⟨d, hd⟩ := hex_d
  have hex_b : ∃ b, B.repr (p.coeff d) b ≠ 0 :=
    Classical.by_contradiction fun h =>
      hd (B.repr.injective (by
        rw [map_zero]
        ext b
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        exact Classical.not_not.mp fun hne => h ⟨b, hne⟩))
  obtain ⟨b, hb⟩ := hex_b
  let ℓ : k →ₗ[K] K := (Finsupp.lapply b).comp B.repr.toLinearMap
  let q : MvPolynomial τ K := ∑ e ∈ p.support, MvPolynomial.monomial e (ℓ (p.coeff e))
  have hq_ne : q ≠ 0 := by
    intro h0
    have hd_supp : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd
    have hc := congrArg (MvPolynomial.coeff d) h0
    rw [MvPolynomial.coeff_zero] at hc
    dsimp only [q] at hc
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem d hd_supp] at hc
    · simp only [MvPolynomial.coeff_monomial, if_pos rfl] at hc
      exact hb hc
    · intro e _ hed; simp [MvPolynomial.coeff_monomial, hed]
  obtain ⟨m, hm⟩ := hmain_K q hq_ne
  refine ⟨m, ?_⟩
  intro hzero
  have hfx_eq : ∀ n i, (f i).eval^[n] (algebraMap K k (aK i)) = algebraMap K k ((fK i).eval^[n] (aK i)) := by
    intro n i
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ← hfK_map i]
      exact poly_eval_map_hom (algebraMap K k) (fK i) _
  have hℓ_eval : ℓ (MvPolynomial.aeval (fun i => (f i).eval^[m] (algebraMap K k (aK i))) p) =
      MvPolynomial.aeval (fun i => (fK i).eval^[m] (aK i)) q := by
    have hp_sum : p = ∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e) := MvPolynomial.as_sum p
    conv_lhs => rw [hp_sum]
    rw [map_sum, map_sum]
    dsimp only [q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [MvPolynomial.aeval_monomial, hfx_eq]
    have hprod : (∏ i ∈ e.support, (algebraMap K k ((fK i).eval^[m] (aK i))) ^ e i) =
        algebraMap K k (∏ i ∈ e.support, ((fK i).eval^[m] (aK i)) ^ e i) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => (map_pow (algebraMap K k) _ _).symm
    rw [Finsupp.prod, Finsupp.prod, hprod]
    set r : K := ∏ i ∈ e.support, ((fK i).eval^[m] (aK i)) ^ e i
    simp only [Algebra.id.map_eq_id, RingHom.id_apply]
    have hsmul : (p.coeff e) * algebraMap K k r = r • (p.coeff e) := by
      rw [Algebra.smul_def, mul_comm]
    rw [hsmul, ℓ.map_smul, smul_eq_mul, mul_comm]
  rw [hzero, map_zero] at hℓ_eval
  exact hm hℓ_eval.symm

private lemma padic_deriv_eval_le_one {p : ℕ} [Fact p.Prime] (g : ℚ_[p][X])
    (hg : ∀ n, ‖g.coeff n‖ ≤ 1) (z : ℤ_[p]) :
    ‖g.derivative.eval (z : ℚ_[p])‖ ≤ 1 := by
  have hder_c : ∀ n, ‖g.derivative.coeff n‖ ≤ 1 := fun n => by
    rw [Polynomial.coeff_derivative, norm_mul]
    have hnat : ‖((n + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one ((n + 1 : ℕ) : ℤ_[p])
    have hcast : ((n : ℚ_[p]) + 1) = ((n + 1 : ℕ) : ℚ_[p]) := by push_cast; rfl
    rw [hcast]
    exact mul_le_one₀ (hg (n + 1)) (norm_nonneg _) hnat
  rw [Polynomial.eval_eq_sum_range]
  have haux : ∀ s : Finset ℕ,
      (∀ n ∈ s, ‖g.derivative.coeff n * (z : ℚ_[p]) ^ n‖ ≤ 1) →
      ‖∑ n ∈ s, g.derivative.coeff n * (z : ℚ_[p]) ^ n‖ ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s' ha ih =>
      intro hs'
      rw [Finset.sum_insert ha]
      exact le_trans (padicNormE.nonarchimedean _ _)
        (max_le (hs' a (Finset.mem_insert_self a s')) (ih fun n hn => hs' n (Finset.mem_insert_of_mem hn)))
  refine haux _ fun n _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hder_c n) (by positivity) (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _))

end FateX97

/--
If $k$ is a field of characteristic zero, $n \in \mathbb{N}$, $n \ne 0$,
and $\phi \colon k[x_1, \dots, x_n] \to k[x_1, \dots, x_n]$ is given by $(x_1, \dots, x_n) \mapsto (f_1(x_1), \dots, f_n(x_n))$,
where $f_i(x_i) \in k[x_i]$ having degree at least two, then there is a point $a \in k^n$
such that for any non-zero polyminal $p \in k[x_1, \dots, x_n]$,
there exists $m \in \mathbb{N}$ such that $p(\phi^m(a)) \ne 0$. -/
theorem exists_point_not_in_zero_set {τ k : Type} [Finite τ] [Nonempty τ] [Field k] [CharZero k]
    {f : τ → k[X]} (hfd : ∀ i : τ, (f i).natDegree ≥ 2): ∃ a : τ → k,
    ∀ p : MvPolynomial τ k, p ≠ 0 →
    ∃ m : ℕ, (((MvPolynomial.aeval (fun i ↦ (f i).toMvPolynomial i)) ^ m) p).aeval a ≠ 0 := by
  classical
  haveI : Fintype τ := Fintype.ofFinite τ
  let S : Finset k :=
    Finset.univ.biUnion (fun i : τ => (f i).support.image (f i).coeff) ∪
    Finset.univ.image (fun i : τ => (f i).leadingCoeff⁻¹)
  let K : IntermediateField ℚ k := IntermediateField.adjoin ℚ (S : Set k)
  have hf_mem : ∀ i n, (f i).coeff n ∈ K := fun i n => by
    by_cases hn : n ∈ (f i).support
    · exact IntermediateField.subset_adjoin ℚ (S : Set k)
        (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hn⟩)))
    · rw [Polynomial.not_mem_support_iff.mp hn]; exact K.zero_mem
  let fK : τ → K[X] := fun i =>
    ∑ n ∈ (f i).support, Polynomial.monomial n ⟨(f i).coeff n, hf_mem i n⟩
  have hfK_map : ∀ i, (fK i).map (algebraMap K k) = f i := by
    intro i; ext n
    rw [Polynomial.coeff_map]; dsimp only [fK]; rw [Polynomial.finset_sum_coeff]
    by_cases hn : n ∈ (f i).support
    · rw [Finset.sum_eq_single_of_mem n hn]
      · simp
      · intro m _ hmn; rw [Polynomial.coeff_monomial, if_neg hmn]
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.not_mem_support_iff.mp hn]
      · intro m hm; rw [Polynomial.coeff_monomial, if_neg (fun h : m = n => hn (h ▸ hm))]
  have hfK_deg : ∀ i, 2 ≤ (fK i).natDegree := fun i => by
    have h1 : ((fK i).map (algebraMap K k)).natDegree = (fK i).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap K k).injective _
    rw [hfK_map i] at h1; rw [← h1]; exact hfd i
  obtain ⟨L, _, _, _, β, hβ⟩ := FateX97.exists_splitting_fixed_points fK hfK_deg
  letI : Algebra ℚ L := RingHom.toAlgebra ((algebraMap K L).comp (algebraMap ℚ K))
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let S_L0 : Finset L := S.attach.image (fun x => algebraMap K L ⟨x.1, IntermediateField.subset_adjoin ℚ _ x.2⟩)
  let S_L : Finset L :=
    S_L0 ∪ Finset.univ.image β ∪ Finset.univ.image (fun i => (Polynomial.aeval (β i) (fK i).derivative)⁻¹)
  obtain ⟨pFin, hpFin, hpMono, hφFin⟩ :=
    FateX97.exists_cassels_primes_for_fg S S_L (Fintype.card τ)
  let eτ : Fin (Fintype.card τ) ≃ τ := (Fintype.equivFin τ).symm
  let pOf : τ → ℕ := fun j => pFin (eτ.symm j)
  haveI hpOf : ∀ j : τ, Fact (pOf j).Prime := fun j => hpFin (eτ.symm j)
  have hpOf_inj : Function.Injective pOf := hpMono.injective.comp eτ.symm.injective
  let φOf : ∀ j : τ, L →+* ℚ_[pOf j] := fun j => (hφFin (eτ.symm j)).choose
  have hφOf_le : ∀ j : τ, ∀ z ∈ S_L, ‖φOf j z‖ ≤ 1 := fun j => (hφFin (eτ.symm j)).choose_spec
  let βInt : ∀ (j i : τ), ℤ_[pOf j] := fun j i =>
    ⟨φOf j (β i), hφOf_le j (β i) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩
  let bOf : τ → τ → ℕ := fun i j => (βInt j i).appr 1
  have hcop_p : (Finset.univ : Finset τ).toSet.Pairwise (Function.onFun Nat.Coprime pOf) := by
    intro j₁ _ j₂ _ hne
    exact (Nat.coprime_primes (hpOf j₁).out (hpOf j₂).out).mpr (fun heq => hne (hpOf_inj heq))
  let crtTarget : τ → τ → ℕ := fun i j => if j = i then 1 else pOf i * bOf i j
  let uOf : τ → ℕ := fun i =>
    (Nat.chineseRemainderOfFinset (crtTarget i) pOf Finset.univ
      (fun j _ => (hpOf j).out.ne_zero) hcop_p).val
  have huOf_mod : ∀ i j : τ, uOf i ≡ crtTarget i j [MOD pOf j] := fun i j =>
    (Nat.chineseRemainderOfFinset (crtTarget i) pOf Finset.univ
      (fun j _ => (hpOf j).out.ne_zero) hcop_p).property j (Finset.mem_univ j)
  let aK : τ → K := fun i => (uOf i : K) / (pOf i : K)
  let a : τ → k := fun i => (aK i : k)
  refine ⟨a, ?_⟩
  have hmain_K : ∀ q : MvPolynomial τ K, q ≠ 0 →
      ∃ m : ℕ, MvPolynomial.aeval (fun i => (fK i).eval^[m] (aK i)) q ≠ 0 := by
    by_contra hnot
    have hex_q : ∃ q : MvPolynomial τ K, q ≠ 0 ∧
        ∀ m : ℕ, MvPolynomial.aeval (fun i => (fK i).eval^[m] (aK i)) q = 0 := by
      push_neg at hnot; exact hnot
    have hex_n : ∃ n : ℕ, ∃ q : MvPolynomial τ K, q ≠ 0 ∧ q.vars.card = n ∧
        ∀ m : ℕ, MvPolynomial.aeval (fun i => (fK i).eval^[m] (aK i)) q = 0 := by
      rcases hex_q with ⟨q, hq_ne, hq_van⟩
      exact ⟨q.vars.card, q, hq_ne, rfl, hq_van⟩
    obtain ⟨q, hq_ne, hq_card, hq_van⟩ := Nat.find_spec hex_n
    by_cases hvars : q.vars = ∅
    · have hq_const : q = MvPolynomial.C (MvPolynomial.coeff 0 q) := by
        apply MvPolynomial.ext; intro d
        by_cases hd : d = 0
        · subst hd; simp
        · have hns : d ∉ q.support := by
            intro hmem
            have hex_i : ∃ i, d i ≠ 0 := by
              by_contra hall; push_neg at hall; exact hd (Finsupp.ext hall)
            obtain ⟨i, hi⟩ := hex_i
            have hi_var : i ∈ q.vars := (MvPolynomial.mem_vars i).mpr ⟨d, hmem, Finsupp.mem_support_iff.mpr hi⟩
            rw [hvars] at hi_var; exact Finset.not_mem_empty i hi_var
          rw [MvPolynomial.not_mem_support_iff.mp hns, MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
      have hc0 : MvPolynomial.coeff 0 q ≠ 0 := fun h0 => hq_ne (by rw [hq_const, h0, map_zero])
      have h0 := hq_van 0
      rw [hq_const, MvPolynomial.aeval_C] at h0
      exact hc0 (by simpa using h0)
    · obtain ⟨j, hj_var⟩ := Finset.nonempty_iff_ne_empty.mpr hvars
      let p := pOf j
      haveI : Fact p.Prime := hpOf j
      let φK : K →+* ℚ_[p] := (φOf j).comp (algebraMap K L)
      have hfQp_coeff : ∀ i n, ‖((fK i).map φK).coeff n‖ ≤ 1 := fun i n => by
        rw [Polynomial.coeff_map]
        by_cases hn : n ∈ (f i).support
        · have hmem : (fK i).coeff n = ⟨(f i).coeff n, hf_mem i n⟩ := by
            dsimp only [fK]
            rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single_of_mem n hn]
            · simp
            · intro m _ hmn; rw [Polynomial.coeff_monomial, if_neg hmn]
          rw [hmem]
          refine hφOf_le j _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          refine Finset.mem_image.mpr ⟨⟨(f i).coeff n, ?_⟩, Finset.mem_attach _ _, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hn⟩)
        · have h0 : (fK i).coeff n = 0 := by
            dsimp only [fK]
            rw [Polynomial.finset_sum_coeff, Finset.sum_eq_zero]
            intro m hm; rw [Polynomial.coeff_monomial, if_neg (fun h : m = n => hn (h ▸ hm))]
          rw [h0, map_zero, norm_zero]; exact zero_le_one
      have hfQp_lc : ∀ i, ‖((fK i).map φK).leadingCoeff‖ = 1 := fun i => by
        have hdeg_eq : ((fK i).map φK).natDegree = (fK i).natDegree :=
          Polynomial.natDegree_map_eq_of_injective φK.injective _
        have hlc_eq : ((fK i).map φK).leadingCoeff = φK (fK i).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hdeg_eq, Polynomial.coeff_map]; rfl
        rw [hlc_eq]
        have hle1 : ‖φK (fK i).leadingCoeff‖ ≤ 1 := by rw [← hlc_eq]; exact hfQp_coeff i _
        have hinv_le1 : ‖φK ((fK i).leadingCoeff⁻¹)‖ ≤ 1 := by
          have hlc_val : ((fK i).leadingCoeff : k) = (f i).leadingCoeff := by
            have hdegK : (f i).natDegree = (fK i).natDegree := by
              rw [← hfK_map i, Polynomial.natDegree_map_eq_of_injective (algebraMap K k).injective]
            rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdegK, ← hfK_map i, Polynomial.coeff_map]
            rfl
          have hinv_eq : ((fK i).leadingCoeff⁻¹ : K) =
              ⟨(f i).leadingCoeff⁻¹, IntermediateField.subset_adjoin ℚ _
                (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩ := by
            apply Subtype.ext
            show (((fK i).leadingCoeff⁻¹ : K) : k) = (f i).leadingCoeff⁻¹
            rw [IntermediateField.coe_inv, hlc_val]
          rw [hinv_eq]
          refine hφOf_le j _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          refine Finset.mem_image.mpr ⟨⟨(f i).leadingCoeff⁻¹,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
            Finset.mem_attach _ _, rfl⟩
        have hlc_ne : (fK i).leadingCoeff ≠ 0 := by
          intro h0; have := hfK_deg i; rw [Polynomial.leadingCoeff_eq_zero.mp h0, Polynomial.natDegree_zero] at this; omega
        have hmul1 : ‖φK (fK i).leadingCoeff‖ * ‖φK ((fK i).leadingCoeff⁻¹)‖ = 1 := by
          rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hlc_ne, map_one, norm_one]
        nlinarith [norm_nonneg (φK (fK i).leadingCoeff), norm_nonneg (φK ((fK i).leadingCoeff⁻¹))]
      have ha_j_norm : ‖φK (aK j)‖ = (p : ℝ) := by
        have hmod := huOf_mod j j
        simp only [crtTarget, if_pos rfl, p] at hmod
        exact FateX97.crt_padic_self_norm hmod φK
      have ha_crt : ∀ i : { i : τ // i ≠ j },
          ∃ hle : ‖φK (aK i.1)‖ ≤ 1, ‖FateX97.mkPadicInt (φK (aK i.1)) hle - (bOf i.1 j : ℤ_[p])‖ < 1 := fun i => by
        have hmod := huOf_mod i.1 j
        simp only [crtTarget, if_neg (Ne.symm i.2), p] at hmod
        have hp_ne : pOf i.1 ≠ p := fun h => i.2 (hpOf_inj h)
        exact FateX97.crt_padic_close hp_ne hmod φK
      let aZp : { i : τ // i ≠ j } → ℤ_[p] := fun i => FateX97.mkPadicInt (φK (aK i.1)) (ha_crt i).choose
      have ha_close : ∀ i : { i : τ // i ≠ j }, ‖aZp i - βInt j i.1‖ < 1 := fun i => by
        have h1 : ‖βInt j i.1 - (bOf i.1 j : ℤ_[p])‖ < 1 := by
          have hspec := PadicInt.appr_spec 1 (βInt j i.1)
          rw [pow_one, Ideal.mem_span_singleton] at hspec
          rcases hspec with ⟨z, hz⟩
          change ‖βInt j i.1 - ((βInt j i.1).appr 1 : ℤ_[p])‖ < 1
          rw [hz, norm_mul, PadicInt.norm_p]
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hpOf j).out.pos
          have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (hpOf j).out.one_lt)
          exact lt_of_le_of_lt (mul_le_of_le_one_right (inv_nonneg.mpr hp_pos.le) (PadicInt.norm_le_one z)) hp1
        have h2 : ‖aZp i - (bOf i.1 j : ℤ_[p])‖ < 1 := (ha_crt i).choose_spec
        have : aZp i - βInt j i.1 = (aZp i - (bOf i.1 j : ℤ_[p])) + (-(βInt j i.1 - (bOf i.1 j : ℤ_[p]))) := by ring
        rw [this]
        exact PadicInt.norm_lt_one_add h2 (by rwa [norm_neg])
      have hβ_fix_Qp : ∀ i : { i : τ // i ≠ j }, ((fK i.1).map φK).eval (βInt j i.1 : ℚ_[p]) = (βInt j i.1 : ℚ_[p]) := fun i => by
        change ((fK i.1).map φK).eval (φOf j (β i.1)) = φOf j (β i.1)
        have h1 := congrArg (φOf j) (hβ i.1).1
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
        simpa [φK, Polynomial.eval₂_eq_eval_map] using h1
      have hβ_der_Qp : ∀ i : { i : τ // i ≠ j }, ‖(((fK i.1).map φK).derivative).eval (βInt j i.1 : ℚ_[p])‖ = 1 := fun i => by
        have hval : (((fK i.1).map φK).derivative).eval (βInt j i.1 : ℚ_[p]) =
            φOf j (Polynomial.aeval (β i.1) (fK i.1).derivative) := by
          have : ((fK i.1).map φK).derivative = (fK i.1).derivative.map φK := Polynomial.derivative_map _ _
          rw [this, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_eq_eval_map]
        rw [hval]
        have hle1 : ‖φOf j (Polynomial.aeval (β i.1) (fK i.1).derivative)‖ ≤ 1 := by
          rw [← hval]
          exact FateX97.padic_deriv_eval_le_one ((fK i.1).map φK) (hfQp_coeff i.1) (βInt j i.1)
        have hinv_le1 : ‖φOf j ((Polynomial.aeval (β i.1) (fK i.1).derivative)⁻¹)‖ ≤ 1 :=
          hφOf_le j _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.1)))
        have hmul1 : ‖φOf j (Polynomial.aeval (β i.1) (fK i.1).derivative)‖ *
            ‖φOf j ((Polynomial.aeval (β i.1) (fK i.1).derivative)⁻¹)‖ = 1 := by
          rw [← norm_mul, ← map_mul, mul_inv_cancel₀ (hβ i.1).2, map_one, norm_one]
        nlinarith [norm_nonneg (φOf j (Polynomial.aeval (β i.1) (fK i.1).derivative)),
                   norm_nonneg (φOf j ((Polynomial.aeval (β i.1) (fK i.1).derivative)⁻¹))]
      obtain ⟨qD, hqD_ne, hqD_sub, hqD_van⟩ :=
        FateX97.padic_elim_var fK hfK_deg aK j p φK hfQp_coeff hfQp_lc ha_j_norm
          aZp (fun i => βInt j i.1) (fun _ => rfl) ha_close hβ_fix_Qp hβ_der_Qp q hq_ne hj_var hq_van
      have hcard_lt : qD.vars.card < q.vars.card :=
        lt_of_le_of_lt (Finset.card_le_card hqD_sub) (Finset.card_erase_lt_of_mem hj_var)
      have hge := Nat.find_min' hex_n ⟨qD, hqD_ne, rfl, hqD_van⟩
      omega
  intro p hp
  obtain ⟨m, hm⟩ := FateX97.lift_nonvanishing_from_subfield fK f hfK_map aK hmain_K p hp
  refine ⟨m, ?_⟩
  rw [FateX97.aeval_iter_eq]
  exact hm
