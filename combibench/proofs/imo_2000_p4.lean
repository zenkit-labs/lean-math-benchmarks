import Mathlib

abbrev Cards := Finset.Icc 1 100

abbrev Boxes := Fin 3

-- The trick is that given the sum of any two cards, the magician can tell a box number
abbrev Trick := ℕ → Boxes

-- The trick works when:
def trick_works (f : Cards → Boxes) (t : Trick) : Prop :=
  ∀ c₁ c₂ : Cards,
  -- given the sum of two cards from box 0 and box 1 then the trick gives the result of box 2 **and**
  (f c₁ = 0 → f c₂ = 1 → t (c₁.1 + c₂.1) = 2) ∧
  -- given the sum of two cards from box 0 and box 2 then the trick gives the result of box 1 **and**
  (f c₁ = 0 → f c₂ = 2 → t (c₁.1 + c₂.1) = 1) ∧
  -- given the sum of two cards from box 1 and box 2 then the trick gives the result of box 0
  (f c₁ = 1 → f c₂ = 2 → t (c₁.1 + c₂.1) = 0)

abbrev imo_2000_p4_solution : ℕ := 12

private def mkCard (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 100) : Cards :=
  ⟨k, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩

private def mod3Color (p : Equiv.Perm (Fin 3)) (k : ℕ) : Boxes :=
  p ⟨k % 3, Nat.mod_lt _ (by decide)⟩

private def midColor (a b c : Boxes) (k : ℕ) : Boxes :=
  if k = 1 then a else if k = 100 then b else c

private def mod3Set : Finset (Cards → Boxes) :=
  Finset.univ.image (fun p : Equiv.Perm (Fin 3) => fun x : Cards => mod3Color p x.1)

private def midSet : Finset (Cards → Boxes) :=
  Finset.univ.image (fun p : Equiv.Perm (Fin 3) =>
    fun x : Cards => midColor (p 0) (p 1) (p 2) x.1)

private def targetAllocs : Finset (Cards → Boxes) :=
  mod3Set ∪ midSet

private lemma fin3_neg_add_eq : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → -(a + b) = c := by decide

private lemma fin3_neg_add_ne_left : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ a := by decide

private lemma fin3_neg_add_ne_right : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ b := by decide

private lemma fin3_shift_aux : ∀ a b c d : Fin 3,
    a ≠ b → c ≠ a → c ≠ b → -(b + c) = -(a + d) → d = a := by decide

private lemma fin3_trichotomy : ∀ a b c u : Fin 3,
    a ≠ b → c ≠ a → c ≠ b → u = a ∨ u = b ∨ u = c := by decide

private lemma fin3_add_one_ne : ∀ a : Fin 3, a ≠ a + 1 := by decide

private lemma fin3_perm_neg_add (p : Equiv.Perm (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    p (-(i + j)) = -(p i + p j) := by
  have h1 : p i ≠ p j := p.injective.ne hij
  have h2 : p i ≠ p (-(i + j)) := p.injective.ne (fin3_neg_add_ne_left i j hij).symm
  have h3 : p j ≠ p (-(i + j)) := p.injective.ne (fin3_neg_add_ne_right i j hij).symm
  exact (fin3_neg_add_eq (p i) (p j) (p (-(i + j))) h1 h2 h3).symm

private lemma trick_symm {f : Cards → Boxes} {t : Trick} (ht : trick_works f t)
    (c₁ c₂ : Cards) (hne : f c₁ ≠ f c₂) :
    t (c₁.1 + c₂.1) = -(f c₁ + f c₂) := by
  have h12 := ht c₁ c₂
  have h21 := ht c₂ c₁
  rw [add_comm c₂.1 c₁.1] at h21
  generalize ha : f c₁ = a at *
  generalize hb : f c₂ = b at *
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · exact h12.1 rfl rfl
  · exact h12.2.1 rfl rfl
  · exact h21.1 rfl rfl
  · exact absurd rfl hne
  · exact h12.2.2 rfl rfl
  · exact h21.2.1 rfl rfl
  · exact h21.2.2 rfl rfl
  · exact absurd rfl hne

private lemma trick_of_symm {f : Cards → Boxes} {t : Trick}
    (h : ∀ c₁ c₂ : Cards, f c₁ ≠ f c₂ → t (c₁.1 + c₂.1) = -(f c₁ + f c₂)) :
    trick_works f t := by
  intro c₁ c₂
  refine ⟨fun h0 h1 => ?_, fun h0 h2 => ?_, fun h1 h2 => ?_⟩
  · have := h c₁ c₂ (by rw [h0, h1]; decide)
    rw [h0, h1] at this; exact this
  · have := h c₁ c₂ (by rw [h0, h2]; decide)
    rw [h0, h2] at this; exact this
  · have := h c₁ c₂ (by rw [h1, h2]; decide)
    rw [h1, h2] at this; exact this

private lemma target_card : targetAllocs.card = 12 := by
  have hdisj : Disjoint mod3Set midSet := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rcases Finset.mem_image.mp hf1 with ⟨p, -, rfl⟩
    rcases Finset.mem_image.mp hf2 with ⟨q, -, hq⟩
    have h2 : mod3Color p 2 = midColor (q 0) (q 1) (q 2) 2 :=
      congrFun hq.symm (mkCard 2 (by omega) (by omega))
    have h3 : mod3Color p 3 = midColor (q 0) (q 1) (q 2) 3 :=
      congrFun hq.symm (mkCard 3 (by omega) (by omega))
    change p 2 = q 2 at h2
    change p 0 = q 2 at h3
    have : p 2 = p 0 := h2.trans h3.symm
    exact absurd (p.injective this) (by decide)
  have hmod3_card : mod3Set.card = 6 := by
    rw [mod3Set, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    · intro p q hpq
      refine Equiv.ext fun i => ?_
      fin_cases i
      · exact congrFun hpq (mkCard 3 (by omega) (by omega))
      · exact congrFun hpq (mkCard 1 (by omega) (by omega))
      · exact congrFun hpq (mkCard 2 (by omega) (by omega))
  have hmid_card : midSet.card = 6 := by
    rw [midSet, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    · intro p q hpq
      refine Equiv.ext fun i => ?_
      fin_cases i
      · exact congrFun hpq (mkCard 1 (by omega) (by omega))
      · exact congrFun hpq (mkCard 100 (by omega) (by omega))
      · exact congrFun hpq (mkCard 2 (by omega) (by omega))
  rw [targetAllocs, Finset.card_union_of_disjoint hdisj, hmod3_card, hmid_card]

private lemma mod3_good (p : Equiv.Perm (Fin 3)) :
    Function.Surjective (fun x : Cards => mod3Color p x.1) ∧
    ∃ t : Trick, trick_works (fun x : Cards => mod3Color p x.1) t := by
  constructor
  · intro b
    generalize h : p.symm b = i
    fin_cases i
    · refine ⟨mkCard 3 (by omega) (by omega), ?_⟩
      change p ⟨3 % 3, _⟩ = b
      have hi : (⟨3 % 3, Nat.mod_lt 3 (by decide)⟩ : Fin 3) = p.symm b := h.symm
      rw [hi]; exact p.apply_symm_apply b
    · refine ⟨mkCard 1 (by omega) (by omega), ?_⟩
      change p ⟨1 % 3, _⟩ = b
      have hi : (⟨1 % 3, Nat.mod_lt 1 (by decide)⟩ : Fin 3) = p.symm b := h.symm
      rw [hi]; exact p.apply_symm_apply b
    · refine ⟨mkCard 2 (by omega) (by omega), ?_⟩
      change p ⟨2 % 3, _⟩ = b
      have hi : (⟨2 % 3, Nat.mod_lt 2 (by decide)⟩ : Fin 3) = p.symm b := h.symm
      rw [hi]; exact p.apply_symm_apply b
  · refine ⟨fun s => p (-⟨s % 3, Nat.mod_lt s (by decide)⟩), trick_of_symm ?_⟩
    intro c₁ c₂ hne
    let i : Fin 3 := ⟨c₁.1 % 3, Nat.mod_lt _ (by decide)⟩
    let j : Fin 3 := ⟨c₂.1 % 3, Nat.mod_lt _ (by decide)⟩
    have hsum : (⟨(c₁.1 + c₂.1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i + j := by
      ext; simp only [i, j, Fin.val_add]; omega
    have hne' : i ≠ j := fun heq => hne (by simp only [mod3Color]; rw [show (⟨c₁.1 % 3, _⟩ : Fin 3) = i from rfl, show (⟨c₂.1 % 3, _⟩ : Fin 3) = j from rfl, heq])
    rw [hsum]
    exact fin3_perm_neg_add p hne'

private lemma mid_good (p : Equiv.Perm (Fin 3)) :
    Function.Surjective (fun x : Cards => midColor (p 0) (p 1) (p 2) x.1) ∧
    ∃ t : Trick, trick_works (fun x : Cards => midColor (p 0) (p 1) (p 2) x.1) t := by
  constructor
  · intro b
    generalize h : p.symm b = i
    fin_cases i
    · refine ⟨mkCard 1 (by omega) (by omega), ?_⟩
      have hi : (0 : Fin 3) = p.symm b := h.symm
      change p 0 = b; rw [hi]; exact p.apply_symm_apply b
    · refine ⟨mkCard 100 (by omega) (by omega), ?_⟩
      have hi : (1 : Fin 3) = p.symm b := h.symm
      change p 1 = b; rw [hi]; exact p.apply_symm_apply b
    · refine ⟨mkCard 2 (by omega) (by omega), ?_⟩
      have hi : (2 : Fin 3) = p.symm b := h.symm
      change p 2 = b; rw [hi]; exact p.apply_symm_apply b
  · refine ⟨fun s => if s = 101 then p 2 else if s ≤ 100 then p 1 else p 0, trick_of_symm ?_⟩
    intro c₁ c₂ hne
    have hc1 := Finset.mem_Icc.mp c₁.2
    have hc2 := Finset.mem_Icc.mp c₂.2
    have h01 : -(p 0 + p 1) = p 2 := (fin3_perm_neg_add p (by decide)).symm
    have h02 : -(p 0 + p 2) = p 1 := (fin3_perm_neg_add p (by decide)).symm
    have h12 : -(p 1 + p 2) = p 0 := (fin3_perm_neg_add p (by decide)).symm
    by_cases h1a : c₁.1 = 1
    · by_cases h2a : c₂.1 = 1
      · exfalso; apply hne; simp only [midColor, h1a, h2a]
      · by_cases h2b : c₂.1 = 100
        · rw [if_pos (by omega : c₁.1 + c₂.1 = 101)]
          simp only [midColor, h1a, h2a, ↓reduceIte]; simp only [h2b, ↓reduceIte]; exact h01.symm
        · rw [if_neg (by omega : c₁.1 + c₂.1 ≠ 101), if_pos (by omega : c₁.1 + c₂.1 ≤ 100)]
          simp only [midColor, h1a, h2a, h2b, ↓reduceIte]; exact h02.symm
    · by_cases h1b : c₁.1 = 100
      · by_cases h2a : c₂.1 = 1
        · rw [if_pos (by omega : c₁.1 + c₂.1 = 101)]
          simp only [midColor, h1a, h2a, ↓reduceIte]; simp only [h1b, ↓reduceIte]; rw [add_comm]; exact h01.symm
        · by_cases h2b : c₂.1 = 100
          · exfalso; apply hne; simp only [midColor, h1a, h2a, ↓reduceIte]; simp only [h1b, h2b, ↓reduceIte]
          · rw [if_neg (by omega : c₁.1 + c₂.1 ≠ 101), if_neg (by omega : ¬ (c₁.1 + c₂.1 ≤ 100))]
            simp only [midColor, h1a, h2a, h2b, ↓reduceIte]; simp only [h1b, ↓reduceIte]; exact h12.symm
      · by_cases h2a : c₂.1 = 1
        · rw [if_neg (by omega : c₁.1 + c₂.1 ≠ 101), if_pos (by omega : c₁.1 + c₂.1 ≤ 100)]
          simp only [midColor, h1a, h1b, h2a, ↓reduceIte]; rw [add_comm]; exact h02.symm
        · by_cases h2b : c₂.1 = 100
          · rw [if_neg (by omega : c₁.1 + c₂.1 ≠ 101), if_neg (by omega : ¬ (c₁.1 + c₂.1 ≤ 100))]
            simp only [midColor, h1a, h1b, h2a, ↓reduceIte]; simp only [h2b, ↓reduceIte]; rw [add_comm]; exact h12.symm
          · exfalso; apply hne; simp only [midColor, h1a, h1b, h2a, h2b, ↓reduceIte]

private lemma shift_right {f : Cards → Boxes} {t : Trick} (ht : trick_works f t)
    {x y : ℕ} (hx1 : 1 ≤ x) (hx2 : x + 1 ≤ 100) (hy1 : 1 ≤ y) (hy2 : y + 1 ≤ 100)
    (hxy : f (mkCard x hx1 (by omega)) ≠ f (mkCard (x + 1) (by omega) hx2))
    (hyx : f (mkCard y hy1 (by omega)) ≠ f (mkCard x hx1 (by omega)))
    (hyx1 : f (mkCard y hy1 (by omega)) ≠ f (mkCard (x + 1) (by omega) hx2)) :
    f (mkCard (y + 1) (by omega) hy2) = f (mkCard x hx1 (by omega)) := by
  by_contra hne
  have h1 := trick_symm ht (mkCard (x + 1) (by omega) hx2) (mkCard y hy1 (by omega)) hyx1.symm
  have h2 := trick_symm ht (mkCard x hx1 (by omega)) (mkCard (y + 1) (by omega) hy2) (Ne.symm hne)
  have hsum : (mkCard (x + 1) (by omega) hx2).1 + (mkCard y hy1 (by omega)).1 =
      (mkCard x hx1 (by omega)).1 + (mkCard (y + 1) (by omega) hy2).1 := by
    change (x + 1) + y = x + (y + 1); omega
  rw [hsum] at h1
  exact hne (fin3_shift_aux _ _ _ _ hxy hyx hyx1 (h1.symm.trans h2))

private lemma shift_left {f : Cards → Boxes} {t : Trick} (ht : trick_works f t)
    {x y : ℕ} (hx1 : 1 ≤ x) (hx2 : x + 1 ≤ 100) (hy1 : 2 ≤ y) (hy2 : y ≤ 100)
    (hxy : f (mkCard x hx1 (by omega)) ≠ f (mkCard (x + 1) (by omega) hx2))
    (hyx : f (mkCard y (by omega) hy2) ≠ f (mkCard x hx1 (by omega)))
    (hyx1 : f (mkCard y (by omega) hy2) ≠ f (mkCard (x + 1) (by omega) hx2)) :
    f (mkCard (y - 1) (by omega) (by omega)) = f (mkCard (x + 1) (by omega) hx2) := by
  by_contra hne
  have h1 := trick_symm ht (mkCard x hx1 (by omega)) (mkCard y (by omega) hy2) hyx.symm
  have h2 := trick_symm ht (mkCard (x + 1) (by omega) hx2) (mkCard (y - 1) (by omega) (by omega)) (Ne.symm hne)
  have hsum : (mkCard x hx1 (by omega)).1 + (mkCard y (by omega) hy2).1 =
      (mkCard (x + 1) (by omega) hx2).1 + (mkCard (y - 1) (by omega) (by omega)).1 := by
    change x + y = (x + 1) + (y - 1); omega
  rw [hsum] at h1
  exact hne (fin3_shift_aux _ _ _ _ hxy.symm hyx1 hyx (h1.symm.trans h2))

private lemma exists_perm_of_distinct {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : Equiv.Perm (Fin 3), p 0 = a ∧ p 1 = b ∧ p 2 = c := by
  let fn : Fin 3 → Fin 3 := fun i => match i with | 0 => a | 1 => b | 2 => c
  have hinj : Function.Injective fn := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij hab.symm
    · rfl
    · exact absurd hij hbc
    · exact absurd hij hac.symm
    · exact absurd hij hbc.symm
    · rfl
  exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl⟩

private lemma exists_adj_diff (g : ℕ → Boxes) {k₁ k₂ : ℕ}
    (hk1 : 2 ≤ k₁) (hk1' : k₁ ≤ 99) (hk2 : 2 ≤ k₂) (hk2' : k₂ ≤ 99) (hne : g k₁ ≠ g k₂) :
    ∃ x, 2 ≤ x ∧ x ≤ 98 ∧ g x ≠ g (x + 1) := by
  by_contra hall
  push_neg at hall
  have hconst : ∀ n, 2 ≤ n → n ≤ 99 → g n = g 2 := by
    intro n hn1 hn2
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 1
      · subst hm; rfl
      · have := hall m (by omega) (by omega)
        rw [← this, ih (by omega) (by omega)]
  exact hne ((hconst k₁ hk1 hk1').trans (hconst k₂ hk2 hk2').symm)

private lemma periodic_of_step {f : Cards → Boxes} {t : Trick} (ht : trick_works f t)
    {x y : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 99) (hy1 : 2 ≤ y) (hy2 : y ≤ 99)
    (hxy : f (mkCard x hx1 (by omega)) ≠ f (mkCard (x + 1) (by omega) (by omega)))
    (hyx : f (mkCard y (by omega) (by omega)) ≠ f (mkCard x hx1 (by omega)))
    (hyx1 : f (mkCard y (by omega) (by omega)) ≠ f (mkCard (x + 1) (by omega) (by omega))) :
    f ∈ mod3Set := by
  let g : ℕ → Boxes := fun k => if h : 1 ≤ k ∧ k ≤ 100 then f (mkCard k h.1 h.2) else 0
  have hg : ∀ k (h1 : 1 ≤ k) (h2 : k ≤ 100), g k = f (mkCard k h1 h2) := by
    intro k h1 h2; simp only [g, h1, h2, and_self, ↓reduceDIte]
  set a := g x with ha
  set b := g (x + 1) with hb
  set c := g y with hc
  have hab : a ≠ b := by rw [ha, hb, hg x hx1 (by omega), hg (x + 1) (by omega) (by omega)]; exact hxy
  have hca : c ≠ a := by rw [hc, ha, hg y (by omega) (by omega), hg x hx1 (by omega)]; exact hyx
  have hcb : c ≠ b := by rw [hc, hb, hg y (by omega) (by omega), hg (x + 1) (by omega) (by omega)]; exact hyx1
  have hy_next : g (y + 1) = a := by
    rw [hg (y + 1) (by omega) (by omega), ha, hg x hx1 (by omega)]
    exact shift_right ht hx1 (by omega) (by omega) (by omega) hxy hyx hyx1
  have hy_prev : g (y - 1) = b := by
    rw [hg (y - 1) (by omega) (by omega), hb, hg (x + 1) (by omega) (by omega)]
    exact shift_left ht hx1 (by omega) hy1 (by omega) hxy hyx hyx1
  let stepFn : Boxes → Boxes := fun u => if u = a then b else if u = b then c else a
  have hstepFn_a : stepFn a = b := by simp [stepFn]
  have hstepFn_b : stepFn b = c := by simp [stepFn, hab.symm]
  have hstepFn_c : stepFn c = a := by simp [stepFn, hca, hcb]
  have hstepFn_cube : ∀ u : Boxes, stepFn (stepFn (stepFn u)) = u := by
    intro u
    rcases fin3_trichotomy a b c u hab hca hcb with rfl | rfl | rfl
    · rw [hstepFn_a, hstepFn_b, hstepFn_c]
    · rw [hstepFn_b, hstepFn_c, hstepFn_a]
    · rw [hstepFn_c, hstepFn_a, hstepFn_b]
  have hstepFn_ne : ∀ u : Boxes, stepFn u ≠ u := by
    intro u
    rcases fin3_trichotomy a b c u hab hca hcb with rfl | rfl | rfl
    · rw [hstepFn_a]; exact hab.symm
    · rw [hstepFn_b]; exact hcb
    · rw [hstepFn_c]; exact hca.symm
  have hstep : ∀ z, 1 ≤ z → z ≤ 99 → g (z + 1) = stepFn (g z) := by
    intro z hz1 hz2
    rcases fin3_trichotomy a b c (g z) hab hca hcb with hza | hzb | hzc
    · rw [hza, hstepFn_a, hg (z + 1) (by omega) (by omega)]
      have hcard_eq : mkCard (y - 1 + 1) (by omega) (by omega) = mkCard y (by omega) (by omega) := by
        ext; change y - 1 + 1 = y; omega
      have h1 : f (mkCard (y - 1) (by omega) (by omega)) ≠ f (mkCard (y - 1 + 1) (by omega) (by omega)) := by
        rw [hcard_eq, ← hg (y - 1) (by omega) (by omega), ← hg y (by omega) (by omega), hy_prev]
        exact hcb.symm
      have h2 : f (mkCard z hz1 (by omega)) ≠ f (mkCard (y - 1) (by omega) (by omega)) := by
        rw [← hg z hz1 (by omega), ← hg (y - 1) (by omega) (by omega), hza, hy_prev]; exact hab
      have h3 : f (mkCard z hz1 (by omega)) ≠ f (mkCard (y - 1 + 1) (by omega) (by omega)) := by
        rw [hcard_eq, ← hg z hz1 (by omega), ← hg y (by omega) (by omega), hza]; exact hca.symm
      have hsr := shift_right ht (x := y - 1) (y := z) (by omega) (by omega) hz1 (by omega) h1 h2 h3
      rw [hsr, ← hg (y - 1) (by omega) (by omega)]; exact hy_prev
    · rw [hzb, hstepFn_b, hg (z + 1) (by omega) (by omega)]
      have h1 : f (mkCard y (by omega) (by omega)) ≠ f (mkCard (y + 1) (by omega) (by omega)) := by
        rw [← hg y (by omega) (by omega), ← hg (y + 1) (by omega) (by omega), hy_next]; exact hca
      have h2 : f (mkCard z hz1 (by omega)) ≠ f (mkCard y (by omega) (by omega)) := by
        rw [← hg z hz1 (by omega), ← hg y (by omega) (by omega), hzb]; exact hcb.symm
      have h3 : f (mkCard z hz1 (by omega)) ≠ f (mkCard (y + 1) (by omega) (by omega)) := by
        rw [← hg z hz1 (by omega), ← hg (y + 1) (by omega) (by omega), hzb, hy_next]; exact hab.symm
      have hsr := shift_right ht (x := y) (y := z) (by omega) (by omega) hz1 (by omega) h1 h2 h3
      rw [hsr, ← hg y (by omega) (by omega)]
    · rw [hzc, hstepFn_c, hg (z + 1) (by omega) (by omega)]
      have h2 : f (mkCard z hz1 (by omega)) ≠ f (mkCard x hx1 (by omega)) := by
        rw [← hg z hz1 (by omega), ← hg x hx1 (by omega), hzc]; exact hca
      have h3 : f (mkCard z hz1 (by omega)) ≠ f (mkCard (x + 1) (by omega) (by omega)) := by
        rw [← hg z hz1 (by omega), ← hg (x + 1) (by omega) (by omega), hzc]; exact hcb
      have hsr := shift_right ht hx1 (by omega) hz1 (by omega) hxy h2 h3
      rw [hsr, ← hg x hx1 (by omega)]
  have hg2 : g 2 = stepFn (g 1) := hstep 1 (by omega) (by omega)
  have hg3 : g 3 = stepFn (g 2) := hstep 2 (by omega) (by omega)
  have h12 : g 1 ≠ g 2 := by rw [hg2]; exact (hstepFn_ne (g 1)).symm
  have h23 : g 2 ≠ g 3 := by rw [hg3]; exact (hstepFn_ne (g 2)).symm
  have h31 : g 3 ≠ g 1 := by
    intro h31
    have hcube := hstepFn_cube (g 1)
    rw [← hg2, ← hg3, h31] at hcube
    exact hstepFn_ne (g 1) hcube
  obtain ⟨p, hp0, hp1, hp2⟩ := exists_perm_of_distinct h31 h23.symm h12
  have hp_step : ∀ i : Fin 3, stepFn (p i) = p (i + 1) := by
    intro i
    fin_cases i
    · change stepFn (p 0) = p 1
      rw [hp0, hp1, hg3, hg2, hstepFn_cube]
    · change stepFn (p 1) = p 2
      rw [hp1, hp2, hg2]
    · change stepFn (p 2) = p 0
      rw [hp2, hp0, hg3]
  have hmatch : ∀ k, 1 ≤ k → k ≤ 100 → g k = mod3Color p k := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; exact hp1.symm
      · rw [hstep m (by omega) (by omega), ih (by omega) (by omega)]
        unfold mod3Color
        rw [hp_step]
        congr 1
        ext
        simp only [Fin.val_add, Fin.val_one]
        omega
  rw [mod3Set, Finset.mem_image]
  refine ⟨p, Finset.mem_univ _, ?_⟩
  funext ⟨k, hk⟩
  have hk' := Finset.mem_Icc.mp hk
  have := hmatch k hk'.1 hk'.2
  rw [hg k hk'.1 hk'.2] at this
  exact this.symm

private lemma characterization (f : Cards → Boxes) :
    (Function.Surjective f ∧ ∃ t : Trick, trick_works f t) ↔ f ∈ targetAllocs := by
  constructor
  · rintro ⟨hsurj, t, ht⟩
    let g : ℕ → Boxes := fun k => if h : 1 ≤ k ∧ k ≤ 100 then f (mkCard k h.1 h.2) else 0
    have hg : ∀ k (h1 : 1 ≤ k) (h2 : k ≤ 100), g k = f (mkCard k h1 h2) := by
      intro k h1 h2; simp only [g, h1, h2, and_self, ↓reduceDIte]
    by_cases hall : ∀ c : Boxes, ∃ k, 2 ≤ k ∧ k ≤ 99 ∧ g k = c
    · obtain ⟨k₂, hk2a, hk2b, hgk2⟩ := hall (g 2 + 1)
      have hne2 : g 2 ≠ g k₂ := by rw [hgk2]; exact fin3_add_one_ne (g 2)
      obtain ⟨x, hx1, hx2, hgx⟩ := exists_adj_diff g (by omega) (by omega) hk2a hk2b hne2
      set c := -(g x + g (x + 1))
      obtain ⟨y, hy1, hy2, hgy⟩ := hall c
      have hcx : c ≠ g x := fin3_neg_add_ne_left (g x) (g (x + 1)) hgx
      have hcx1 : c ≠ g (x + 1) := fin3_neg_add_ne_right (g x) (g (x + 1)) hgx
      rw [targetAllocs, Finset.mem_union]
      left
      refine periodic_of_step ht (x := x) (y := y) (by omega) (by omega) hy1 hy2 ?_ ?_ ?_
      · rwa [← hg x (by omega) (by omega), ← hg (x + 1) (by omega) (by omega)]
      · rwa [← hg y (by omega) (by omega), ← hg x (by omega) (by omega), hgy]
      · rwa [← hg y (by omega) (by omega), ← hg (x + 1) (by omega) (by omega), hgy]
    · push_neg at hall
      obtain ⟨c₀, hc₀⟩ := hall
      by_cases hconst : ∀ k, 2 ≤ k → k ≤ 99 → g k = g 2
      · have hsurj_g : ∀ c : Boxes, c = g 1 ∨ c = g 100 ∨ c = g 2 := by
          intro c
          obtain ⟨⟨k, hk⟩, hfk⟩ := hsurj c
          have hk' := Finset.mem_Icc.mp hk
          have hgk : g k = c := by rw [hg k hk'.1 hk'.2]; exact hfk
          by_cases hk1 : k = 1
          · left; subst hk1; exact hgk.symm
          · by_cases hk100 : k = 100
            · right; left; subst hk100; exact hgk.symm
            · right; right; rw [← hgk]; exact hconst k (by omega) (by omega)
        have h12 : g 1 ≠ g 2 := by
          intro h12
          have hne_c0 : g 2 ≠ c₀ := hc₀ 2 (by omega) (by omega)
          have h100_c0 : g 100 = c₀ := by
            rcases hsurj_g c₀ with h | h | h
            · rw [h12] at h; exact absurd h.symm hne_c0
            · exact h.symm
            · exact absurd h.symm hne_c0
          set d := -(g 2 + c₀)
          have hd2 : d ≠ g 2 := fin3_neg_add_ne_left (g 2) c₀ hne_c0
          have hdc0 : d ≠ c₀ := fin3_neg_add_ne_right (g 2) c₀ hne_c0
          rcases hsurj_g d with h | h | h
          · rw [h12] at h; exact hd2 h
          · rw [h100_c0] at h; exact hdc0 h
          · exact hd2 h
        have h100_2 : g 100 ≠ g 2 := by
          intro h100_2
          have hne_c0 : g 2 ≠ c₀ := hc₀ 2 (by omega) (by omega)
          have h1_c0 : g 1 = c₀ := by
            rcases hsurj_g c₀ with h | h | h
            · exact h.symm
            · rw [h100_2] at h; exact absurd h.symm hne_c0
            · exact absurd h.symm hne_c0
          set d := -(g 2 + c₀)
          have hd2 : d ≠ g 2 := fin3_neg_add_ne_left (g 2) c₀ hne_c0
          have hdc0 : d ≠ c₀ := fin3_neg_add_ne_right (g 2) c₀ hne_c0
          rcases hsurj_g d with h | h | h
          · rw [h1_c0] at h; exact hdc0 h
          · rw [h100_2] at h; exact hd2 h
          · exact hd2 h
        have h1_100 : g 1 ≠ g 100 := by
          intro h1_100
          set d := -(g 1 + g 2)
          have hd1 : d ≠ g 1 := fin3_neg_add_ne_left (g 1) (g 2) h12
          have hd2 : d ≠ g 2 := fin3_neg_add_ne_right (g 1) (g 2) h12
          rcases hsurj_g d with h | h | h
          · exact hd1 h
          · rw [← h1_100] at h; exact hd1 h
          · exact hd2 h
        obtain ⟨p, hp0, hp1, hp2⟩ := exists_perm_of_distinct h1_100 h12 h100_2
        rw [targetAllocs, Finset.mem_union]
        right
        rw [midSet, Finset.mem_image]
        refine ⟨p, Finset.mem_univ _, ?_⟩
        funext ⟨k, hk⟩
        have hk' := Finset.mem_Icc.mp hk
        have hfk : f ⟨k, hk⟩ = g k := (hg k hk'.1 hk'.2).symm
        rw [hfk]
        simp only [midColor, hp0, hp1, hp2]
        by_cases hk1 : k = 1
        · subst hk1; rfl
        · by_cases hk100 : k = 100
          · subst hk100; simp [hk1]
          · simp only [hk1, hk100, ↓reduceIte]; exact (hconst k (by omega) (by omega)).symm
      · exfalso
        push_neg at hconst
        obtain ⟨k₀, hk0a, hk0b, hgk0⟩ := hconst
        obtain ⟨x, hx1, hx2, hgx⟩ := exists_adj_diff g (by omega) (by omega) hk0a hk0b hgk0.symm
        have hgx_ne : g x ≠ c₀ := hc₀ x hx1 (by omega)
        have hgx1_ne : g (x + 1) ≠ c₀ := hc₀ (x + 1) (by omega) (by omega)
        have h1_bad : g 1 = c₀ → False := by
          intro hg1
          have hg2 : g 2 = g x := by
            rw [hg 2 (by omega) (by omega), hg x (by omega) (by omega)]
            exact shift_right ht (x := x) (y := 1) (by omega) (by omega) (by omega) (by omega)
              (by rwa [← hg x (by omega) (by omega), ← hg (x + 1) (by omega) (by omega)])
              (by rw [← hg 1 (by omega) (by omega), ← hg x (by omega) (by omega), hg1]; exact hgx_ne.symm)
              (by rw [← hg 1 (by omega) (by omega), ← hg (x + 1) (by omega) (by omega), hg1]; exact hgx1_ne.symm)
          have hgx2 : g (x + 2) = c₀ := by
            rw [hg (x + 2) (by omega) (by omega), ← hg1, hg 1 (by omega) (by omega)]
            exact shift_right ht (x := 1) (y := x + 1) (by omega) (by omega) (by omega) (by omega)
              (by rw [← hg 1 (by omega) (by omega), ← hg 2 (by omega) (by omega), hg1, hg2]; exact hgx_ne.symm)
              (by rw [← hg (x + 1) (by omega) (by omega), ← hg 1 (by omega) (by omega), hg1]; exact hgx1_ne)
              (by rw [← hg (x + 1) (by omega) (by omega), ← hg 2 (by omega) (by omega), hg2]; exact hgx.symm)
          have hx98 : x = 98 := by
            by_contra hne98
            exact hc₀ (x + 2) (by omega) (by omega) hgx2
          subst hx98
          have hg3 : g 3 = g 99 := by
            rw [hg 3 (by omega) (by omega), hg 99 (by omega) (by omega)]
            exact shift_right ht (x := 99) (y := 2) (by omega) (by omega) (by omega) (by omega)
              (by rw [← hg 99 (by omega) (by omega), ← hg 100 (by omega) (by omega), hgx2]; exact hgx1_ne)
              (by rw [← hg 2 (by omega) (by omega), ← hg 99 (by omega) (by omega), hg2]; exact hgx)
              (by rw [← hg 2 (by omega) (by omega), ← hg 100 (by omega) (by omega), hg2, hgx2]; exact hgx_ne)
          have hg4 : g 4 = c₀ := by
            rw [hg 4 (by omega) (by omega), ← hg1, hg 1 (by omega) (by omega)]
            exact shift_right ht (x := 1) (y := 3) (by omega) (by omega) (by omega) (by omega)
              (by rw [← hg 1 (by omega) (by omega), ← hg 2 (by omega) (by omega), hg1, hg2]; exact hgx_ne.symm)
              (by rw [← hg 3 (by omega) (by omega), ← hg 1 (by omega) (by omega), hg3, hg1]; exact hgx1_ne)
              (by rw [← hg 3 (by omega) (by omega), ← hg 2 (by omega) (by omega), hg3, hg2]; exact hgx.symm)
          exact hc₀ 4 (by omega) (by omega) hg4
        obtain ⟨⟨k, hk⟩, hfk⟩ := hsurj c₀
        have hk' := Finset.mem_Icc.mp hk
        have hgk : g k = c₀ := by rw [hg k hk'.1 hk'.2]; exact hfk
        by_cases hk1 : k = 1
        · subst hk1; exact h1_bad hgk
        · have hk100 : k = 100 := by
            by_contra hne100
            exact hc₀ k (by omega) (by omega) hgk
          subst hk100
          have hg99 : g 99 = g (x + 1) := by
            rw [hg 99 (by omega) (by omega), hg (x + 1) (by omega) (by omega)]
            exact shift_left ht (x := x) (y := 100) (by omega) (by omega) (by omega) (by omega)
              (by rwa [← hg x (by omega) (by omega), ← hg (x + 1) (by omega) (by omega)])
              (by rw [← hg 100 (by omega) (by omega), ← hg x (by omega) (by omega), hgk]; exact hgx_ne.symm)
              (by rw [← hg 100 (by omega) (by omega), ← hg (x + 1) (by omega) (by omega), hgk]; exact hgx1_ne.symm)
          have hgx_prev : g (x - 1) = c₀ := by
            rw [hg (x - 1) (by omega) (by omega), ← hgk, hg 100 (by omega) (by omega)]
            exact shift_left ht (x := 99) (y := x) (by omega) (by omega) hx1 (by omega)
              (by rw [← hg 99 (by omega) (by omega), ← hg 100 (by omega) (by omega), hg99, hgk]; exact hgx1_ne)
              (by rw [← hg x (by omega) (by omega), ← hg 99 (by omega) (by omega), hg99]; exact hgx)
              (by rw [← hg x (by omega) (by omega), ← hg 100 (by omega) (by omega), hgk]; exact hgx_ne)
          have hx2' : x = 2 := by
            by_contra hne2
            exact hc₀ (x - 1) (by omega) (by omega) hgx_prev
          subst hx2'
          exact h1_bad hgx_prev
  · intro hf
    rw [targetAllocs, Finset.mem_union] at hf
    rcases hf with hf | hf
    · rcases Finset.mem_image.mp hf with ⟨p, -, rfl⟩
      exact mod3_good p
    · rcases Finset.mem_image.mp hf with ⟨p, -, rfl⟩
      exact mid_good p

/--
A magician has one hundred cards numbered $1$ to $100$. He puts them into three boxes, a red one, a white one and a blue one, so that each box contains at least one card. A member of the audience selects two of the three boxes, chooses one card from each and announces the sum of the numbers on the chosen cards. Given this sum, the magician identifies the box from which no card has been chosen. How many ways are there to put all the cards into the boxes so that this trick always works? (Two ways are considered different if at least one card is put into a different box.)
-/
theorem imo_2000_p4 (good_allocations : Finset (Cards → Boxes))
    (h : ∀ f, f ∈ good_allocations ↔ Function.Surjective f ∧ ∃ (t : Trick), trick_works f t) :
    good_allocations.card = imo_2000_p4_solution := by
  have heq : good_allocations = targetAllocs := by
    ext f
    rw [h, characterization]
  rw [heq]
  exact target_card
