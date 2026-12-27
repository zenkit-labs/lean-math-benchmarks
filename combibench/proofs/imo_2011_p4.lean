import Mathlib

def weight_of_left_pan {n : ℕ} (σ : Equiv.Perm (Fin n)) (place_left : Fin n → Bool) (step : ℕ) : ℕ :=
  ∑ j with place_left j = true ∧ σ j ≤ step, 2 ^ j.1

def weight_of_right_pan {n : ℕ} (σ : Equiv.Perm (Fin n)) (place_left : Fin n → Bool) (step : ℕ) : ℕ :=
  ∑ j with place_left j = false ∧ σ j ≤ step, 2 ^ j.1

def is_valid_placement {n : ℕ} (σ : Equiv.Perm (Fin n)) (place_left : Fin n → Bool) : Prop :=
  ∀ step : Fin n, weight_of_right_pan σ place_left step ≤ weight_of_left_pan σ place_left step

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) (place_left : Fin n → Bool) :
  Decidable (is_valid_placement σ place_left) := by
  simp [is_valid_placement]; infer_instance

abbrev all_placements (n : ℕ) :=
  Finset.product (@Finset.univ (Equiv.Perm (Fin n)) _) (@Finset.univ (Fin n → Bool) _)

abbrev valid_placements (n : ℕ) :=
  all_placements n |>.filter (fun (σ, f) => is_valid_placement σ f)

abbrev imo_2011_p4_solution : ℕ → ℕ := fun n => Nat.doubleFactorial (2 * n - 1)

private lemma sum_pow_two_lt : ∀ (m : ℕ) (A : Finset ℕ),
    (∀ x ∈ A, x < m) → ∑ x ∈ A, 2 ^ x < 2 ^ m
  | 0, A, hA => by
    have hAe : A = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by have := hA x hx; omega)
    subst hAe; simp
  | m + 1, A, hA => by
    by_cases hm : m ∈ A
    · have h1 : ∑ x ∈ A, 2 ^ x = 2 ^ m + ∑ x ∈ A.erase m, 2 ^ x := by
        rw [← Finset.add_sum_erase A (fun x => 2 ^ x) hm]
      have h2 : ∑ x ∈ A.erase m, 2 ^ x < 2 ^ m :=
        sum_pow_two_lt m (A.erase m) (fun x hx => by
          have hx1 := Finset.mem_erase.mp hx
          have hx2 := hA x hx1.2
          omega)
      rw [h1, pow_succ']
      omega
    · have h2 : ∑ x ∈ A, 2 ^ x < 2 ^ m :=
        sum_pow_two_lt m A (fun x hx => by
          have hx2 := hA x hx
          have hxne : x ≠ m := fun h => hm (h ▸ hx)
          omega)
      rw [pow_succ']
      omega

private lemma pow_two_sum_inj : ∀ (m : ℕ) (A B : Finset ℕ),
    (∀ x ∈ A, x < m) → (∀ x ∈ B, x < m) →
    ∑ x ∈ A, 2 ^ x = ∑ x ∈ B, 2 ^ x → A = B
  | 0, A, B, hA, hB, _ => by
    have hAe : A = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by have := hA x hx; omega)
    have hBe : B = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by have := hB x hx; omega)
    rw [hAe, hBe]
  | m + 1, A, B, hA, hB, hsum => by
    have hm_iff : m ∈ A ↔ m ∈ B := by
      constructor
      · intro hmA
        by_contra hmB
        have hlt : ∑ x ∈ B, 2 ^ x < 2 ^ m :=
          sum_pow_two_lt m B (fun x hx => by
            have := hB x hx; have : x ≠ m := fun h => hmB (h ▸ hx); omega)
        have hge : 2 ^ m ≤ ∑ x ∈ A, 2 ^ x :=
          Finset.single_le_sum (f := fun x => 2 ^ x) (fun _ _ => Nat.zero_le _) hmA
        omega
      · intro hmB
        by_contra hmA
        have hlt : ∑ x ∈ A, 2 ^ x < 2 ^ m :=
          sum_pow_two_lt m A (fun x hx => by
            have := hA x hx; have : x ≠ m := fun h => hmA (h ▸ hx); omega)
        have hge : 2 ^ m ≤ ∑ x ∈ B, 2 ^ x :=
          Finset.single_le_sum (f := fun x => 2 ^ x) (fun _ _ => Nat.zero_le _) hmB
        omega
    have herase_sum : ∑ x ∈ A.erase m, 2 ^ x = ∑ x ∈ B.erase m, 2 ^ x := by
      by_cases hmA : m ∈ A
      · have hmB : m ∈ B := hm_iff.mp hmA
        have h1 := Finset.add_sum_erase A (fun x => 2 ^ x) hmA
        have h2 := Finset.add_sum_erase B (fun x => 2 ^ x) hmB
        dsimp only at h1 h2
        omega
      · have hmB : m ∉ B := fun h => hmA (hm_iff.mpr h)
        rw [Finset.erase_eq_of_notMem hmA, Finset.erase_eq_of_notMem hmB]
        exact hsum
    have herase : A.erase m = B.erase m :=
      pow_two_sum_inj m (A.erase m) (B.erase m)
        (fun x hx => by have := Finset.mem_erase.mp hx; have := hA x this.2; omega)
        (fun x hx => by have := Finset.mem_erase.mp hx; have := hB x this.2; omega)
        herase_sum
    ext x
    by_cases hxm : x = m
    · subst hxm; exact hm_iff
    · have := Finset.ext_iff.mp herase x
      simpa [Finset.mem_erase, hxm] using this

private lemma pow_two_sum_fin_inj {n : ℕ} (A B : Finset (Fin n))
    (h : ∑ j ∈ A, 2 ^ j.1 = ∑ j ∈ B, 2 ^ j.1) : A = B := by
  have himg : A.image Fin.val = B.image Fin.val := by
    apply pow_two_sum_inj n
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; exact j.2
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; exact j.2
    · rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h),
          Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
      exact h
  ext j
  have := Finset.ext_iff.mp himg j.1
  simp only [Finset.mem_image] at this
  constructor
  · intro hj
    obtain ⟨j', hj', heq⟩ := this.mp ⟨j, hj, rfl⟩
    have : j' = j := Fin.ext heq
    rwa [← this]
  · intro hj
    obtain ⟨j', hj', heq⟩ := this.mpr ⟨j, hj, rfl⟩
    have : j' = j := Fin.ext heq
    rwa [← this]

private lemma weight_pan_ne {n : ℕ} (τ : Equiv.Perm (Fin n)) (g : Fin n → Bool) (r : Fin n) :
    weight_of_right_pan τ g r ≠ weight_of_left_pan τ g r := by
  intro heq
  have hset := pow_two_sum_fin_inj _ _ heq
  let k : Fin n := τ.symm ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.2⟩
  have hk_le : (τ k).1 ≤ r.1 := by
    simp [k]
  cases hgk : g k
  · have hmem : k ∈ Finset.univ.filter (fun j : Fin n => g j = false ∧ (τ j).1 ≤ r.1) := by
      simp [hgk]; exact hk_le
    rw [hset] at hmem
    simp [hgk] at hmem
  · have hmem : k ∈ Finset.univ.filter (fun j : Fin n => g j = true ∧ (τ j).1 ≤ r.1) := by
      simp [hgk]; exact hk_le
    rw [← hset] at hmem
    simp [hgk] at hmem

private def mySuccAbove {n : ℕ} (s : Fin (n + 1)) (u : Fin n) : Fin (n + 1) :=
  if h : u.1 < s.1 then ⟨u.1, by omega⟩ else ⟨u.1 + 1, by omega⟩

private lemma mySuccAbove_ne {n : ℕ} (s : Fin (n + 1)) (u : Fin n) : mySuccAbove s u ≠ s := by
  unfold mySuccAbove
  split_ifs with h
  · intro heq; have := congrArg Fin.val heq; simp at this; omega
  · intro heq; have := congrArg Fin.val heq; simp at this; omega

private lemma mySuccAbove_inj {n : ℕ} (s : Fin (n + 1)) : Function.Injective (mySuccAbove s) := by
  intro u v huv
  unfold mySuccAbove at huv
  split_ifs at huv with hu hv hv
  · exact Fin.ext (by have := congrArg Fin.val huv; simpa using this)
  · have := congrArg Fin.val huv; simp at this; omega
  · have := congrArg Fin.val huv; simp at this; omega
  · exact Fin.ext (by have := congrArg Fin.val huv; simp at this; omega)

private def insPermFun {n : ℕ} (s : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases s (fun j => mySuccAbove s (τ j))

private lemma insPermFun_inj {n : ℕ} (s : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Function.Injective (insPermFun s τ) := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases (fun _ => rfl) (fun j' h => ?_) j
    simp [insPermFun] at h
    exact absurd h.symm (mySuccAbove_ne s (τ j'))
  · refine Fin.cases (fun h => ?_) (fun j' h => ?_) j
    · simp [insPermFun] at h
      exact absurd h (mySuccAbove_ne s (τ i'))
    · simp [insPermFun] at h
      have := τ.injective (mySuccAbove_inj s h)
      rw [this]

private noncomputable def insPerm {n : ℕ} (s : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (insPermFun s τ) (Finite.injective_iff_bijective.mp (insPermFun_inj s τ))

private lemma insPerm_zero {n : ℕ} (s : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insPerm s τ 0 = s := by
  simp [insPerm, insPermFun]

private lemma insPerm_succ {n : ℕ} (s : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    insPerm s τ j.succ = mySuccAbove s (τ j) := by
  simp [insPerm, insPermFun]

private noncomputable def insPair {n : ℕ} :
    (Fin (n + 1) × Bool) × (Equiv.Perm (Fin n) × (Fin n → Bool)) →
    Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool) :=
  fun ((s, b), (τ, g)) => (insPerm s τ, Fin.cases b g)

private lemma insPair_inj {n : ℕ} : Function.Injective (@insPair n) := by
  rintro ⟨⟨s₁, b₁⟩, ⟨τ₁, g₁⟩⟩ ⟨⟨s₂, b₂⟩, ⟨τ₂, g₂⟩⟩ h
  simp only [insPair, Prod.mk.injEq] at h
  rcases h with ⟨hperm, hfun⟩
  have hs : s₁ = s₂ := by
    have := Equiv.congr_fun hperm 0
    simpa [insPerm_zero] using this
  subst hs
  have hτ : τ₁ = τ₂ := by
    ext j
    have := Equiv.congr_fun hperm j.succ
    simp only [insPerm_succ] at this
    exact congrArg Fin.val (mySuccAbove_inj s₁ this)
  have hb : b₁ = b₂ := by
    have := congrFun hfun 0
    simpa using this
  have hg : g₁ = g₂ := by
    funext j
    have := congrFun hfun j.succ
    simpa using this
  simp [hτ, hb, hg]

private lemma insPair_bijective {n : ℕ} : Function.Bijective (@insPair n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨insPair_inj, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_perm,
    Fintype.card_fun, Nat.factorial_succ, pow_succ']
  ring

private lemma mySuccAbove_le_lt {n : ℕ} (s t : Fin (n + 1)) (u : Fin n) (ht : t.1 < s.1) :
    (mySuccAbove s u).1 ≤ t.1 ↔ u.1 ≤ t.1 := by
  unfold mySuccAbove
  split_ifs with h <;> simp <;> omega

private lemma mySuccAbove_le_zero {n : ℕ} (s : Fin (n + 1)) (u : Fin n) (hs : s.1 = 0) :
    ¬ ((mySuccAbove s u).1 ≤ 0) := by
  unfold mySuccAbove
  split_ifs with h <;> simp <;> omega

private lemma mySuccAbove_le_ge {n : ℕ} (s t : Fin (n + 1)) (u : Fin n)
    (hst : s.1 ≤ t.1) (ht1 : 1 ≤ t.1) :
    (mySuccAbove s u).1 ≤ t.1 ↔ u.1 ≤ t.1 - 1 := by
  unfold mySuccAbove
  split_ifs with h <;> simp <;> omega

private lemma weight_left_ins_lt {n : ℕ} (s t : Fin (n + 1)) (b : Bool)
    (τ : Equiv.Perm (Fin n)) (g : Fin n → Bool) (ht : t.1 < s.1) :
    weight_of_left_pan (insPerm s τ) (Fin.cases b g) t.1 =
      2 * weight_of_left_pan τ g t.1 := by
  unfold weight_of_left_pan
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, Finset.mul_sum]
  have h0 : ¬ (b = true ∧ (insPerm s τ 0).1 ≤ t.1) := by
    rw [insPerm_zero]; omega
  simp only [Fin.cases_zero, Fin.cases_succ, h0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [insPerm_succ, mySuccAbove_le_lt s t (τ k) ht]
  split_ifs
  · simp [pow_succ']
  · simp

private lemma weight_right_ins_lt {n : ℕ} (s t : Fin (n + 1)) (b : Bool)
    (τ : Equiv.Perm (Fin n)) (g : Fin n → Bool) (ht : t.1 < s.1) :
    weight_of_right_pan (insPerm s τ) (Fin.cases b g) t.1 =
      2 * weight_of_right_pan τ g t.1 := by
  unfold weight_of_right_pan
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, Finset.mul_sum]
  have h0 : ¬ (b = false ∧ (insPerm s τ 0).1 ≤ t.1) := by
    rw [insPerm_zero]; omega
  simp only [Fin.cases_zero, Fin.cases_succ, h0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [insPerm_succ, mySuccAbove_le_lt s t (τ k) ht]
  split_ifs
  · simp [pow_succ']
  · simp

private lemma weight_left_ins_zero {n : ℕ} (b : Bool) (τ : Equiv.Perm (Fin n)) (g : Fin n → Bool) :
    weight_of_left_pan (insPerm 0 τ) (Fin.cases b g) 0 = if b = true then 1 else 0 := by
  unfold weight_of_left_pan
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, insPerm_zero, Fin.val_zero, le_refl, and_true,
    pow_zero, insPerm_succ]
  have hrest : ∑ k : Fin n, (if g k = true ∧ (mySuccAbove 0 (τ k)).1 ≤ 0 then 2 ^ k.succ.1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hnot := mySuccAbove_le_zero (0 : Fin (n + 1)) (τ k) rfl
    simp [hnot]
  rw [hrest, add_zero]

private lemma weight_right_ins_zero {n : ℕ} (b : Bool) (τ : Equiv.Perm (Fin n)) (g : Fin n → Bool) :
    weight_of_right_pan (insPerm 0 τ) (Fin.cases b g) 0 = if b = false then 1 else 0 := by
  unfold weight_of_right_pan
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, insPerm_zero, Fin.val_zero, le_refl, and_true,
    pow_zero, insPerm_succ]
  have hrest : ∑ k : Fin n, (if g k = false ∧ (mySuccAbove 0 (τ k)).1 ≤ 0 then 2 ^ k.succ.1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hnot := mySuccAbove_le_zero (0 : Fin (n + 1)) (τ k) rfl
    simp [hnot]
  rw [hrest, add_zero]

private lemma weight_left_ins_ge {n : ℕ} (s t : Fin (n + 1)) (b : Bool)
    (τ : Equiv.Perm (Fin n)) (g : Fin n → Bool) (hst : s.1 ≤ t.1) (ht1 : 1 ≤ t.1) :
    weight_of_left_pan (insPerm s τ) (Fin.cases b g) t.1 =
      (if b = true then 1 else 0) + 2 * weight_of_left_pan τ g (t.1 - 1) := by
  unfold weight_of_left_pan
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cases_zero, Fin.cases_succ, insPerm_zero, hst, and_true, Fin.val_zero, pow_zero]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [insPerm_succ, mySuccAbove_le_ge s t (τ k) hst ht1]
  split_ifs
  · simp [pow_succ']
  · simp

private lemma weight_right_ins_ge {n : ℕ} (s t : Fin (n + 1)) (b : Bool)
    (τ : Equiv.Perm (Fin n)) (g : Fin n → Bool) (hst : s.1 ≤ t.1) (ht1 : 1 ≤ t.1) :
    weight_of_right_pan (insPerm s τ) (Fin.cases b g) t.1 =
      (if b = false then 1 else 0) + 2 * weight_of_right_pan τ g (t.1 - 1) := by
  unfold weight_of_right_pan
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cases_zero, Fin.cases_succ, insPerm_zero, hst, and_true, Fin.val_zero, pow_zero]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [insPerm_succ, mySuccAbove_le_ge s t (τ k) hst ht1]
  split_ifs
  · simp [pow_succ']
  · simp

private lemma is_valid_ins_iff {n : ℕ} (s : Fin (n + 1)) (b : Bool)
    (τ : Equiv.Perm (Fin n)) (g : Fin n → Bool) :
    is_valid_placement (insPerm s τ) (Fin.cases b g) ↔
      is_valid_placement τ g ∧ ¬ (s = 0 ∧ b = false) := by
  constructor
  · intro hvalid
    constructor
    · intro r
      by_cases hrs : r.1 < s.1
      · let t : Fin (n + 1) := ⟨r.1, by omega⟩
        have ht := hvalid t
        rw [weight_left_ins_lt s t b τ g hrs, weight_right_ins_lt s t b τ g hrs] at ht
        change 2 * weight_of_right_pan τ g r.1 ≤ 2 * weight_of_left_pan τ g r.1 at ht
        omega
      · let t : Fin (n + 1) := ⟨r.1 + 1, by omega⟩
        have ht := hvalid t
        have hst : s.1 ≤ t.1 := by simp [t]; omega
        have ht1 : 1 ≤ t.1 := by simp [t]
        rw [weight_left_ins_ge s t b τ g hst ht1, weight_right_ins_ge s t b τ g hst ht1] at ht
        have hsub : t.1 - 1 = r.1 := by simp [t]
        rw [hsub] at ht
        cases b <;> simp at ht <;> omega
    · rintro ⟨rfl, rfl⟩
      have h0 := hvalid 0
      simp only [Fin.val_zero] at h0
      rw [weight_left_ins_zero false τ g, weight_right_ins_zero false τ g] at h0
      simp at h0
  · rintro ⟨hvalid, hnot0⟩ t
    by_cases hts : t.1 < s.1
    · rw [weight_left_ins_lt s t b τ g hts, weight_right_ins_lt s t b τ g hts]
      let r : Fin n := ⟨t.1, by omega⟩
      have hr : weight_of_right_pan τ g t.1 ≤ weight_of_left_pan τ g t.1 := hvalid r
      omega
    · have hst : s.1 ≤ t.1 := by omega
      by_cases ht0 : t.1 = 0
      · have hs0 : s = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        have ht0' : t = 0 := Fin.ext ht0
        subst hs0; subst ht0'
        simp only [Fin.val_zero]
        rw [weight_left_ins_zero b τ g, weight_right_ins_zero b τ g]
        cases b
        · exact absurd ⟨rfl, rfl⟩ hnot0
        · simp
      · have ht1 : 1 ≤ t.1 := by omega
        rw [weight_left_ins_ge s t b τ g hst ht1, weight_right_ins_ge s t b τ g hst ht1]
        let r : Fin n := ⟨t.1 - 1, by omega⟩
        have hr : weight_of_right_pan τ g r ≤ weight_of_left_pan τ g r := hvalid r
        have hne : weight_of_right_pan τ g r ≠ weight_of_left_pan τ g r := weight_pan_ne τ g r
        change weight_of_right_pan τ g (t.1 - 1) ≤ weight_of_left_pan τ g (t.1 - 1) at hr
        change weight_of_right_pan τ g (t.1 - 1) ≠ weight_of_left_pan τ g (t.1 - 1) at hne
        cases b <;> simp <;> omega

private lemma valid_placements_succ (n : ℕ) :
    (valid_placements (n + 1)).card = (2 * n + 1) * (valid_placements n).card := by
  let S : Finset (Fin (n + 1) × Bool) := Finset.univ.erase ((0 : Fin (n + 1)), false)
  have hS_card : S.card = 2 * n + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hbij : (S ×ˢ valid_placements n).card = (valid_placements (n + 1)).card := by
    refine Finset.card_bij (fun x _ => insPair x) ?_ ?_ ?_
    · rintro ⟨⟨s, b⟩, ⟨τ, g⟩⟩ hx
      rw [Finset.mem_product] at hx
      rcases hx with ⟨hsb, hτg⟩
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Prod.mk.injEq] at hsb
      simp only [valid_placements, all_placements, Finset.mem_filter] at hτg ⊢
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      exact (is_valid_ins_iff s b τ g).mpr ⟨hτg.2, hsb⟩
    · intro x _ y _ hxy
      exact insPair_inj hxy
    · intro y hy
      obtain ⟨x, rfl⟩ := insPair_bijective.2 y
      rcases x with ⟨⟨s, b⟩, ⟨τ, g⟩⟩
      simp only [valid_placements, all_placements, Finset.mem_filter, insPair] at hy
      have hiff := (is_valid_ins_iff s b τ g).mp hy.2
      refine ⟨((s, b), (τ, g)), ?_, rfl⟩
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Prod.mk.injEq]
        exact hiff.2
      · simp only [valid_placements, all_placements, Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hiff.1⟩
  rw [← hbij, Finset.card_product, hS_card]

private lemma valid_placements_zero : (valid_placements 0).card = 1 := by
  decide

private lemma valid_placements_card (n : ℕ) :
    (valid_placements n).card = Nat.doubleFactorial (2 * n - 1) := by
  induction n with
  | zero => simp [valid_placements_zero]
  | succ m ih =>
    rw [valid_placements_succ m, ih]
    cases m with
    | zero => simp
    | succ k =>
      have h1 : 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 := by omega
      have h2 : 2 * (k + 1) + 1 = (2 * (k + 1) - 1) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two, h2]

/--
Let $n > 0$ be an integer. We are given a balance and $n$ weights of weight $2^0,2^1, \cdots ,2^{n-1}$. We are to place each of the $n$ weights on the balance, one after another, in such a way that the right pan is never heavier than the left pan. At each step we choose one of the weights that has not yet been placed on the balance, and place it on either the left pan or the right pan, until all of the weights have been placed. Determine the number of ways in which this can be done.
-/
theorem imo_2011_p4 (n : ℕ) (hn : n > 0) :
    (valid_placements n).card = imo_2011_p4_solution n := by
  exact valid_placements_card n
