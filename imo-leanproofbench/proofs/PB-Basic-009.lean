import Mathlib

-- Let $a_1,a_2,...,a_{18}$ be 18 real numbers, not necessarily distinct, with average $m$. Let $A$ denote the number of triples $1 \le i < j < k \le 18$ for which $a_i + a_j + a_k \ge 3m$. What is the minimum possible value of $A$?
-- Answer: $136$

-- Let $a_1,a_2,...,a_{18}$ be 18 real numbers, not necessarily distinct
-- the indexing doesn't matter, so we use Lean's default indexing from zero
variable (a : Fin 18 → ℝ)

-- $m$ is the average of $a$
noncomputable
def m : ℝ := (∑ i : Fin 18, a i) / 18

-- Let $A$ denote the number of triples $1 \le i < j < k \le 18$ for which $a_i + a_j + a_k \ge 3m$.
noncomputable
def A : ℕ :=
    { (i, j, k) : Fin 18 × Fin 18 × Fin 18 |
    i < j ∧ j < k ∧ a i + a j + a k ≥ 3 * (m a) }.ncard

private def blockEquiv : Fin 6 × Fin 3 ≃ Fin 18 where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)
  left_inv p := by
    rcases p with ⟨r, s⟩
    apply Prod.ext
    · ext; dsimp; omega
    · ext; dsimp; omega
  right_inv i := by
    ext
    simp
    omega

private def swapBlock (r : Fin 6) : Equiv.Perm (Fin 18) :=
  blockEquiv.symm.trans (((Equiv.swap (0 : Fin 6) r).prodCongr (Equiv.refl (Fin 3))).trans blockEquiv)

private lemma exists_perm_triple (x y z : Fin 18) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ τ : Equiv.Perm (Fin 18), τ 0 = x ∧ τ 1 = y ∧ τ 2 = z := by
  let τ₁ : Equiv.Perm (Fin 18) := Equiv.swap 0 x
  have h10 : τ₁ 0 = x := Equiv.swap_apply_left 0 x
  let y' : Fin 18 := τ₁.symm y
  have hy'0 : y' ≠ 0 := by
    intro h
    apply hxy
    have := congrArg τ₁ h
    simpa [y', h10] using this.symm
  let τ₂ : Equiv.Perm (Fin 18) := Equiv.swap 1 y'
  let τ₁₂ : Equiv.Perm (Fin 18) := τ₁ * τ₂
  have h12_0 : τ₁₂ 0 = x := by
    change τ₁ (τ₂ 0) = x
    have : τ₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hy'0.symm
    rw [this, h10]
  have h12_1 : τ₁₂ 1 = y := by
    change τ₁ (τ₂ 1) = y
    have : τ₂ 1 = y' := Equiv.swap_apply_left 1 y'
    rw [this]
    simp [y']
  let z' : Fin 18 := τ₁₂.symm z
  have hz'0 : z' ≠ 0 := by
    intro h
    apply hxz
    have := congrArg τ₁₂ h
    simpa [z', h12_0] using this.symm
  have hz'1 : z' ≠ 1 := by
    intro h
    apply hyz
    have := congrArg τ₁₂ h
    simpa [z', h12_1] using this.symm
  let τ₃ : Equiv.Perm (Fin 18) := Equiv.swap 2 z'
  refine ⟨τ₁₂ * τ₃, ?_, ?_, ?_⟩
  · change τ₁₂ (τ₃ 0) = x
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hz'0.symm, h12_0]
  · change τ₁₂ (τ₃ 1) = y
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hz'1.symm, h12_1]
  · change τ₁₂ (τ₃ 2) = z
    rw [Equiv.swap_apply_left 2 z']
    simp [z']

private def T_dist : Finset (Fin 18 × Fin 18 × Fin 18) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private lemma card_T_dist : T_dist.card = 4896 := by
  rw [T_dist, Finset.card_filter, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin 18,
      (∑ p : Fin 18 × Fin 18, if i ≠ p.1 ∧ i ≠ p.2 ∧ p.1 ≠ p.2 then 1 else 0) = 17 * 16 := by
    intro i
    rw [Fintype.sum_prod_type]
    have h2 : ∀ j : Fin 18,
        (∑ k : Fin 18, if i ≠ j ∧ i ≠ k ∧ j ≠ k then 1 else 0) = if i ≠ j then 16 else 0 := by
      intro j
      by_cases hij : i = j
      · simp [hij]
      · simp only [ne_eq, hij, not_false_eq_true, true_and, ↓reduceIte]
        rw [← Finset.card_filter]
        have hset : (Finset.univ.filter fun k : Fin 18 => ¬ i = k ∧ ¬ j = k) =
            (Finset.univ.erase i).erase j := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
          tauto
        rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp_rw [h2]
    rw [← Finset.sum_filter]
    have hset : (Finset.univ.filter fun j : Fin 18 => i ≠ j) = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [hset, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    simp
  simp_rw [h1]
  simp

private def get3 (t : Fin 18 × Fin 18 × Fin 18) : Fin 3 → Fin 18
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2

private def act3 (π : Equiv.Perm (Fin 3)) (t : Fin 18 × Fin 18 × Fin 18) :
    Fin 18 × Fin 18 × Fin 18 :=
  (get3 t (π 0), get3 t (π 1), get3 t (π 2))

private lemma get3_strictMono {t : Fin 18 × Fin 18 × Fin 18} (h1 : t.1 < t.2.1) (h2 : t.2.1 < t.2.2) :
    StrictMono (get3 t) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [get3]
  exact lt_trans h1 h2

private lemma card_good_dist_eq_six_mul (x : Fin 18 → ℝ) :
    (T_dist.filter fun t => x t.1 + x t.2.1 + x t.2.2 ≥ 3 * m x).card = 6 * A x := by
  classical
  let G_ord : Finset (Fin 18 × Fin 18 × Fin 18) :=
    Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ x t.1 + x t.2.1 + x t.2.2 ≥ 3 * m x
  let G_dist : Finset (Fin 18 × Fin 18 × Fin 18) :=
    T_dist.filter fun t => x t.1 + x t.2.1 + x t.2.2 ≥ 3 * m x
  have hA : A x = G_ord.card := by
    rw [A, ← Set.ncard_coe_finset G_ord]
    congr 1
    ext ⟨i, j, k⟩
    simp [G_ord]
  rw [hA]
  let Φ : Equiv.Perm (Fin 3) × (Fin 18 × Fin 18 × Fin 18) → Fin 18 × Fin 18 × Fin 18 :=
    fun p => act3 p.1 p.2
  let P3 : Finset (Equiv.Perm (Fin 3) × (Fin 18 × Fin 18 × Fin 18)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) ×ˢ G_ord
  have s12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have s02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hImg : G_dist = P3.image Φ := by
    ext ⟨u, v, w⟩
    simp only [G_dist, T_dist, P3, G_ord, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_product, Φ]
    constructor
    · rintro ⟨⟨huv, huw, hvw⟩, hsum⟩
      rcases lt_or_gt_of_ne huv with h1 | h1 <;>
      rcases lt_or_gt_of_ne huw with h2 | h2 <;>
      rcases lt_or_gt_of_ne hvw with h3 | h3
      · refine ⟨(1, (u, v, w)), ⟨h1, h3, hsum⟩, by simp [act3, get3]⟩
      · refine ⟨(Equiv.swap 1 2, (u, w, v)), ⟨h2, h3, by linarith⟩, by simp [act3, get3, s12_0]⟩
      · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
      · refine ⟨(Equiv.swap 0 1 * Equiv.swap 1 2, (w, u, v)), ⟨h2, h1, by linarith⟩, by
          simp [act3, get3, s12_0, s01_2]⟩
      · refine ⟨(Equiv.swap 0 1, (v, u, w)), ⟨h1, h2, by linarith⟩, by simp [act3, get3, s01_2]⟩
      · exact absurd (lt_trans h2 h3) (not_lt_of_gt h1)
      · refine ⟨(Equiv.swap 1 2 * Equiv.swap 0 1, (v, w, u)), ⟨h3, h2, by linarith⟩, by
          simp [act3, get3, s12_0, s01_2]⟩
      · refine ⟨(Equiv.swap 0 2, (w, v, u)), ⟨h3, h1, by linarith⟩, by simp [act3, get3, s02_1]⟩
    · rintro ⟨⟨π, t⟩, ⟨ht1, ht2, htsum⟩, heq⟩
      have hsm : StrictMono (get3 t) := get3_strictMono ht1 ht2
      have hinj : Function.Injective (fun s : Fin 3 => get3 t (π s)) :=
        hsm.injective.comp π.injective
      rcases Prod.mk.inj heq with ⟨hu, hvw'⟩
      rcases Prod.mk.inj hvw' with ⟨hv, hw⟩
      subst hu; subst hv; subst hw
      refine ⟨⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩, ?_⟩
      have hsum_eq : x (get3 t (π 0)) + x (get3 t (π 1)) + x (get3 t (π 2)) =
          x t.1 + x t.2.1 + x t.2.2 := by
        calc x (get3 t (π 0)) + x (get3 t (π 1)) + x (get3 t (π 2))
            = ∑ s : Fin 3, x (get3 t (π s)) := by rw [Fin.sum_univ_three]
          _ = ∑ s : Fin 3, x (get3 t s) := Fintype.sum_equiv π _ _ (fun _ => rfl)
          _ = x t.1 + x t.2.1 + x t.2.2 := by rw [Fin.sum_univ_three]; rfl
      linarith
  have hInj : Set.InjOn Φ (P3 : Set _) := by
    rintro ⟨π₁, t₁⟩ h1 ⟨π₂, t₂⟩ h2 heq
    simp only [P3, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, G_ord,
      Finset.mem_filter] at h1 h2
    have hsm₁ : StrictMono (get3 t₁) := get3_strictMono h1.1 h1.2.1
    have hsm₂ : StrictMono (get3 t₂) := get3_strictMono h2.1 h2.2.1
    have hpt : ∀ s : Fin 3, get3 t₁ (π₁ s) = get3 t₂ (π₂ s) := by
      rcases Prod.mk.inj heq with ⟨e0, e12⟩
      rcases Prod.mk.inj e12 with ⟨e1, e2⟩
      intro s; fin_cases s <;> assumption
    let τ : Equiv.Perm (Fin 3) := π₂.symm.trans π₁
    have hcomp : ∀ s : Fin 3, get3 t₁ (τ s) = get3 t₂ s := by
      intro s
      simpa [τ] using hpt (π₂.symm s)
    have hτ_mono : StrictMono τ := by
      intro i j hij
      apply hsm₁.lt_iff_lt.mp
      rw [hcomp i, hcomp j]
      exact hsm₂ hij
    have h01 : (τ 0).val < (τ 1).val := hτ_mono (by decide : (0 : Fin 3) < 1)
    have h12 : (τ 1).val < (τ 2).val := hτ_mono (by decide : (1 : Fin 3) < 2)
    have hτ0 : τ 0 = 0 := Fin.ext (by omega)
    have hτ1 : τ 1 = 1 := Fin.ext (by omega)
    have hτ2 : τ 2 = 2 := Fin.ext (by omega)
    have hτ_id : ∀ s : Fin 3, τ s = s := by
      intro s
      fin_cases s
      · exact hτ0
      · exact hτ1
      · exact hτ2
    have hπ : π₁ = π₂ := by
      apply Equiv.ext
      intro s
      have := hτ_id (π₂ s)
      simpa [τ] using this
    have ht : t₁ = t₂ := by
      have e0 := hcomp 0; rw [hτ_id 0] at e0
      have e1 := hcomp 1; rw [hτ_id 1] at e1
      have e2 := hcomp 2; rw [hτ_id 2] at e2
      exact Prod.ext e0 (Prod.ext e1 e2)
    exact Prod.ext hπ ht
  change G_dist.card = 6 * G_ord.card
  rw [hImg, Finset.card_image_of_injOn hInj]
  simp only [P3, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

private lemma lower_bound_A (x : Fin 18 → ℝ) : 136 ≤ A x := by
  classical
  let proj : Equiv.Perm (Fin 18) → Fin 18 × Fin 18 × Fin 18 := fun σ => (σ 0, σ 1, σ 2)
  let fiber : Fin 18 × Fin 18 × Fin 18 → Finset (Equiv.Perm (Fin 18)) :=
    fun t => Finset.univ.filter fun σ => proj σ = t
  set C := (fiber (0, 1, 2)).card
  have hC_pos : 0 < C := by
    apply Finset.card_pos.mpr
    refine ⟨1, ?_⟩
    simp [fiber, proj]
  have hfiber_eq : ∀ t ∈ T_dist, (fiber t).card = C := by
    rintro ⟨u, v, w⟩ ht
    simp only [T_dist, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨τ, h0, h1, h2⟩ := exists_perm_triple u v w ht.1 ht.2.1 ht.2.2
    have hbij : fiber (u, v, w) = (fiber (0, 1, 2)).image (fun σ => τ * σ) := by
      ext σ
      simp only [fiber, proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hv, hw⟩
        refine ⟨τ⁻¹ * σ, ⟨?_, ?_, ?_⟩, mul_inv_cancel_left τ σ⟩
        · change τ.symm (σ 0) = 0; rw [hu, ← h0]; exact τ.symm_apply_apply 0
        · change τ.symm (σ 1) = 1; rw [hv, ← h1]; exact τ.symm_apply_apply 1
        · change τ.symm (σ 2) = 2; rw [hw, ← h2]; exact τ.symm_apply_apply 2
      · rintro ⟨σ', ⟨hσ0, hσ1, hσ2⟩, rfl⟩
        exact ⟨by change τ (σ' 0) = u; rw [hσ0, h0],
               by change τ (σ' 1) = v; rw [hσ1, h1],
               by change τ (σ' 2) = w; rw [hσ2, h2]⟩
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective τ)]
  have htotal : (Finset.univ : Finset (Equiv.Perm (Fin 18))).card = T_dist.card * C := by
    have hmaps : Set.MapsTo proj (Finset.univ : Finset (Equiv.Perm (Fin 18))) T_dist := by
      intro σ _
      simp only [Finset.mem_coe, T_dist, proj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hsum : ∑ t ∈ T_dist, (Finset.univ.filter fun σ => proj σ = t).card = ∑ _t ∈ T_dist, C :=
      Finset.sum_congr rfl fun t ht => hfiber_eq t ht
    rw [hsum, Finset.sum_const, smul_eq_mul]
  let GoodPerm : Fin 6 → Finset (Equiv.Perm (Fin 18)) := fun r =>
    Finset.univ.filter fun σ =>
      x (σ (blockEquiv (r, 0))) + x (σ (blockEquiv (r, 1))) + x (σ (blockEquiv (r, 2))) ≥ 3 * m x
  let G_dist : Finset (Fin 18 × Fin 18 × Fin 18) :=
    T_dist.filter fun t => x t.1 + x t.2.1 + x t.2.2 ≥ 3 * m x
  have hGood0 : (GoodPerm 0).card = G_dist.card * C := by
    have hmaps : Set.MapsTo proj (GoodPerm 0) G_dist := by
      intro σ hσ
      simp only [Finset.mem_coe, GoodPerm, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp only [Finset.mem_coe, G_dist, T_dist, proj, Finset.mem_filter, Finset.mem_univ, true_and]
      have b0 : blockEquiv (0, 0) = 0 := rfl
      have b1 : blockEquiv (0, 1) = 1 := rfl
      have b2 : blockEquiv (0, 2) = 2 := rfl
      rw [b0, b1, b2] at hσ
      exact ⟨⟨σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide)⟩, hσ⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hsum : ∑ t ∈ G_dist, ((GoodPerm 0).filter fun σ => proj σ = t).card = ∑ _t ∈ G_dist, C := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht_dist : t ∈ T_dist := (Finset.mem_filter.mp ht).1
      have ht_good : x t.1 + x t.2.1 + x t.2.2 ≥ 3 * m x := (Finset.mem_filter.mp ht).2
      have hfilt : (GoodPerm 0).filter (fun σ => proj σ = t) = fiber t := by
        ext σ
        simp only [GoodPerm, fiber, proj, Finset.mem_filter, Finset.mem_univ, true_and]
        have b0 : blockEquiv (0, 0) = 0 := rfl
        have b1 : blockEquiv (0, 1) = 1 := rfl
        have b2 : blockEquiv (0, 2) = 2 := rfl
        rw [b0, b1, b2]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          rcases Prod.mk.inj h with ⟨h0, h12⟩
          rcases Prod.mk.inj h12 with ⟨h1, h2⟩
          rw [h0, h1, h2]
          exact ht_good
      rw [hfilt]
      exact hfiber_eq t ht_dist
    rw [hsum, Finset.sum_const, smul_eq_mul]
  have hGood_eq : ∀ r : Fin 6, (GoodPerm r).card = (GoodPerm 0).card := by
    intro r
    have hbij : GoodPerm r = (GoodPerm 0).image (fun σ => σ * swapBlock r) := by
      ext σ
      simp only [GoodPerm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hσ
        refine ⟨σ * (swapBlock r)⁻¹, ?_, by simp⟩
        change x (σ ((swapBlock r).symm (blockEquiv (0, 0)))) +
          x (σ ((swapBlock r).symm (blockEquiv (0, 1)))) +
          x (σ ((swapBlock r).symm (blockEquiv (0, 2)))) ≥ 3 * m x
        have hs : ∀ s : Fin 3, (swapBlock r).symm (blockEquiv (0, s)) = blockEquiv (r, s) := by
          intro s
          simp [swapBlock]
        rw [hs 0, hs 1, hs 2]
        exact hσ
      · rintro ⟨σ', hσ', rfl⟩
        change x (σ' (swapBlock r (blockEquiv (r, 0)))) +
          x (σ' (swapBlock r (blockEquiv (r, 1)))) +
          x (σ' (swapBlock r (blockEquiv (r, 2)))) ≥ 3 * m x
        have hs : ∀ s : Fin 3, swapBlock r (blockEquiv (r, s)) = blockEquiv (0, s) := by
          intro s
          simp [swapBlock]
        rw [hs 0, hs 1, hs 2]
        exact hσ'
    rw [hbij, Finset.card_image_of_injective _ (mul_left_injective (swapBlock r))]
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin 18))) ⊆
      Finset.univ.biUnion GoodPerm := by
    intro σ _
    rw [Finset.mem_biUnion]
    by_contra hnone
    push_neg at hnone
    have hlt : ∀ r : Fin 6,
        x (σ (blockEquiv (r, 0))) + x (σ (blockEquiv (r, 1))) + x (σ (blockEquiv (r, 2))) < 3 * m x := by
      intro r
      have hr := hnone r (Finset.mem_univ r)
      simp only [GoodPerm, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
      exact hr
    have hsum_lt : (∑ r : Fin 6, (x (σ (blockEquiv (r, 0))) + x (σ (blockEquiv (r, 1))) +
        x (σ (blockEquiv (r, 2))))) < ∑ _r : Fin 6, (3 * m x) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro r _
      exact hlt r
    have hsum_eq : (∑ r : Fin 6, (x (σ (blockEquiv (r, 0))) + x (σ (blockEquiv (r, 1))) +
        x (σ (blockEquiv (r, 2))))) = ∑ i : Fin 18, x i := by
      calc ∑ r : Fin 6, (x (σ (blockEquiv (r, 0))) + x (σ (blockEquiv (r, 1))) +
            x (σ (blockEquiv (r, 2))))
          = ∑ r : Fin 6, ∑ s : Fin 3, x (σ (blockEquiv (r, s))) := by
              congr 1; ext r; rw [Fin.sum_univ_three]
        _ = ∑ p : Fin 6 × Fin 3, x (σ (blockEquiv p)) :=
              (Fintype.sum_prod_type (fun p : Fin 6 × Fin 3 => x (σ (blockEquiv p)))).symm
        _ = ∑ i : Fin 18, x (σ i) := Fintype.sum_equiv blockEquiv _ _ (fun _ => rfl)
        _ = ∑ i : Fin 18, x i := Fintype.sum_equiv σ _ _ (fun _ => rfl)
    have hrhs : (∑ _r : Fin 6, (3 * m x)) = ∑ i : Fin 18, x i := by
      simp [m]
      ring
    linarith
  have hineq : (Finset.univ : Finset (Equiv.Perm (Fin 18))).card ≤ ∑ r : Fin 6, (GoodPerm r).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  rw [htotal, card_T_dist] at hineq
  have hrhs_card : ∑ r : Fin 6, (GoodPerm r).card = 6 * (G_dist.card * C) := by
    simp_rw [hGood_eq, hGood0]
    simp
  rw [hrhs_card, card_good_dist_eq_six_mul x] at hineq
  have h4896 : 4896 ≤ 36 * A x := by nlinarith
  omega

private lemma upper_bound_A : ∃ x : Fin 18 → ℝ, A x = 136 := by
  let last : Fin 18 := ⟨17, by omega⟩
  let x : Fin 18 → ℝ := fun i => if i = last then 17 else -1
  refine ⟨x, ?_⟩
  have hsum : ∑ i : Fin 18, x i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hlast : x last = 17 := by simp [x]
    have hrest : ∑ i ∈ Finset.univ.erase last, x i = -17 := by
      have hconst : ∀ i ∈ Finset.univ.erase last, x i = -1 := by
        intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        simp [x, hne]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    linarith
  have hm : m x = 0 := by
    simp [m, hsum]
  let S₀ : Finset (Fin 18 × Fin 18 × Fin 18) :=
    Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 = last
  have hset : { p : Fin 18 × Fin 18 × Fin 18 |
      p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ x p.1 + x p.2.1 + x p.2.2 ≥ 3 * m x } = (S₀ : Set _) := by
    ext ⟨i, j, k⟩
    simp only [Set.mem_setOf_eq, Finset.mem_coe, S₀, Finset.mem_filter, Finset.mem_univ, true_and, hm]
    constructor
    · rintro ⟨hij, hjk, hge⟩
      refine ⟨hij, hjk, ?_⟩
      by_contra hkl
      have h1 : i.val < j.val := hij
      have h2 : j.val < k.val := hjk
      have h3 : k.val < 18 := k.isLt
      have hlv : last.val = 17 := rfl
      have hil : i ≠ last := by intro h; rw [h, hlv] at h1; omega
      have hjl : j ≠ last := by intro h; rw [h, hlv] at h2; omega
      simp only [x, hil, hjl, hkl, ↓reduceIte] at hge
      linarith
    · rintro ⟨hij, hjk, rfl⟩
      refine ⟨hij, hjk, ?_⟩
      have hil : i ≠ last := ne_of_lt (lt_trans hij hjk)
      have hjl : j ≠ last := ne_of_lt hjk
      simp only [x, hil, hjl, ↓reduceIte]
      linarith
  rw [A, hset, Set.ncard_coe_finset]
  let P : Finset (Fin 17 × Fin 17) := Finset.univ.filter fun p => p.1 < p.2
  have hS0_eq : S₀ = P.image (fun p => (p.1.castSucc, p.2.castSucc, last)) := by
    ext ⟨i, j, k⟩
    simp only [S₀, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hjk, rfl⟩
      refine ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), ?_, ?_, ?_, rfl⟩
      · exact Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij)
      · ext; rfl
      · ext; rfl
    · rintro ⟨⟨p, q⟩, hpq, rfl, rfl, rfl⟩
      refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hpq, ?_, rfl⟩
      exact Fin.lt_def.mpr (by simp [last])
  rw [hS0_eq, Finset.card_image_of_injective]
  · let Q : Finset (Fin 17 × Fin 17) := Finset.univ.filter fun p => p.2 < p.1
    let D : Finset (Fin 17 × Fin 17) := Finset.univ.filter fun p => p.1 = p.2
    have hQ : Q.card = P.card := by
      have hQP : Q = P.image Prod.swap := by
        ext ⟨i, j⟩
        simp [Q, P]
      rw [hQP, Finset.card_image_of_injective _ Prod.swap_injective]
    have hD : D.card = 17 := by
      have hDimg : D = (Finset.univ : Finset (Fin 17)).image (fun i => (i, i)) := by
        ext ⟨i, j⟩
        simp [D, eq_comm]
      rw [hDimg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      simp
    have hunion : (Finset.univ : Finset (Fin 17 × Fin 17)) = P ∪ (Q ∪ D) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, P, Q, D, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hdQD : Disjoint Q D := Finset.disjoint_left.mpr fun p hq hd => by
      simp only [Q, D, Finset.mem_filter, Finset.mem_univ, true_and] at hq hd
      exact ne_of_lt hq hd.symm
    have hdP : Disjoint P (Q ∪ D) := Finset.disjoint_left.mpr fun p hp hqd => by
      simp only [P, Q, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hqd
      rcases hqd with hq | hd
      · exact lt_asymm hp hq
      · exact ne_of_lt hp hd
    have htot : (Finset.univ : Finset (Fin 17 × Fin 17)).card = P.card + Q.card + D.card := by
      rw [hunion, Finset.card_union_of_disjoint hdP, Finset.card_union_of_disjoint hdQD]
      omega
    have huniv_card : (Finset.univ : Finset (Fin 17 × Fin 17)).card = 289 := by
      simp
    omega
  · rintro ⟨p1, q1⟩ ⟨p2, q2⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.castSucc_injective 17 h.1) (Fin.castSucc_injective 17 h.2.1)

-- prove that the minimum is 136
theorem PBBasic009 : iInf A = 136 := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := upper_bound_A
    rw [← hx]
    exact ciInf_le (OrderBot.bddBelow _) x
  · exact le_ciInf lower_bound_A
