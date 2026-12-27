import Mathlib

structure goodPairs (s : Fin 100 ↪ ℕ+) where
    (i j : Fin 100)
    (ratio : s i = 2 * s j ∨ s i = 3 * s j)
deriving Fintype

namespace Izho2014P3Aux

private def strip2 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 0 then strip2 (n / 2)
  else n
termination_by n

private def strip3 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 3 = 0 then strip3 (n / 3)
  else n
termination_by n

private lemma strip2_two_mul (n : ℕ) : strip2 (2 * n) = strip2 n := by
  by_cases hn : n = 0
  · subst hn; simp [strip2]
  · rw [strip2]
    have h1 : 2 * n ≠ 0 := by omega
    have h2 : (2 * n) % 2 = 0 := by omega
    have h3 : (2 * n) / 2 = n := by omega
    simp [h1, h2, h3]

private lemma strip2_odd {n : ℕ} (h : n % 2 = 1) : strip2 n = n := by
  rw [strip2]
  have h1 : n ≠ 0 := by omega
  have h2 : n % 2 ≠ 0 := by omega
  simp [h1, h2]

private lemma strip3_three_mul (n : ℕ) : strip3 (3 * n) = strip3 n := by
  by_cases hn : n = 0
  · subst hn; simp [strip3]
  · rw [strip3]
    have h1 : 3 * n ≠ 0 := by omega
    have h2 : (3 * n) % 3 = 0 := by omega
    have h3 : (3 * n) / 3 = n := by omega
    simp [h1, h2, h3]

private lemma strip3_two_mul : ∀ n : ℕ, strip3 (2 * n) = 2 * strip3 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [strip3]
    · by_cases h3 : n % 3 = 0
      · have h2n0 : 2 * n ≠ 0 := by omega
        have h2n3 : (2 * n) % 3 = 0 := by omega
        have hdiv : (2 * n) / 3 = 2 * (n / 3) := by omega
        have hlt : n / 3 < n := by omega
        conv_lhs => rw [strip3]
        conv_rhs => rw [strip3]
        simp only [h2n0, h2n3, hn, h3, ↓reduceIte, hdiv]
        exact ih (n / 3) hlt
      · have h2n0 : 2 * n ≠ 0 := by omega
        have h2n3 : (2 * n) % 3 ≠ 0 := by omega
        conv_lhs => rw [strip3]
        conv_rhs => rw [strip3]
        simp only [h2n0, h2n3, hn, h3, ↓reduceIte]

private lemma strip3_mod_two : ∀ n : ℕ, strip3 n % 2 = n % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [strip3]
    · by_cases h3 : n % 3 = 0
      · rw [strip3]
        simp only [hn, h3, ↓reduceIte]
        rw [ih (n / 3) (by omega)]
        omega
      · rw [strip3]
        simp only [hn, h3, ↓reduceIte]

private lemma strip2_strip3_inj :
    ∀ m n : ℕ, 0 < m → 0 < n → strip2 m = strip2 n → strip3 m = strip3 n → m = n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hm hn h2 h3
    by_cases hm2 : m % 2 = 0
    · have hn2 : n % 2 = 0 := by
        have := strip3_mod_two m
        have := strip3_mod_two n
        omega
      have hm' : m = 2 * (m / 2) := by omega
      have hn' : n = 2 * (n / 2) := by omega
      have h2' : strip2 (m / 2) = strip2 (n / 2) := by
        rw [← strip2_two_mul (m / 2), ← strip2_two_mul (n / 2), ← hm', ← hn']
        exact h2
      have h3' : strip3 (m / 2) = strip3 (n / 2) := by
        have : 2 * strip3 (m / 2) = 2 * strip3 (n / 2) := by
          rw [← strip3_two_mul (m / 2), ← strip3_two_mul (n / 2), ← hm', ← hn']
          exact h3
        omega
      have heq := ih (m / 2) (by omega) (n / 2) (by omega) (by omega) h2' h3'
      omega
    · have hm1 : m % 2 = 1 := by omega
      have hn1 : n % 2 = 1 := by
        have := strip3_mod_two m
        have := strip3_mod_two n
        omega
      rw [strip2_odd hm1, strip2_odd hn1] at h2
      exact h2

private lemma strip2_pow2_mul (a m : ℕ) : strip2 (2 ^ a * m) = strip2 m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc, strip2_two_mul, ih]

private lemma three_pow_mod_two (b : ℕ) : 3 ^ b % 2 = 1 := by
  induction b with
  | zero => decide
  | succ b ih => rw [pow_succ]; omega

private lemma upper_bound (s : Fin 100 ↪ ℕ+) : Fintype.card (goodPairs s) ≤ 180 := by
  classical
  let A : Finset (Fin 100) := Finset.univ.filter (fun i => ∃ j : Fin 100, s i = 2 * s j)
  let B : Finset (Fin 100) := Finset.univ.filter (fun i => ∃ j : Fin 100, s i = 3 * s j)
  let f : goodPairs s → A ⊕ B := fun p =>
    if h : s p.i = 2 * s p.j then
      Sum.inl ⟨p.i, by simp [A]; exact ⟨p.j, h⟩⟩
    else
      Sum.inr ⟨p.i, by simp [B]; exact ⟨p.j, p.ratio.resolve_left h⟩⟩
  have hf : Function.Injective f := by
    intro p q hpq
    dsimp only [f] at hpq
    by_cases h1 : s p.i = 2 * s p.j <;> by_cases h2 : s q.i = 2 * s q.j <;>
      simp only [h1, h2, ↓reduceDIte] at hpq
    · simp only [Sum.inl.injEq, Subtype.mk.injEq] at hpq
      have hj : p.j = q.j := by
        apply s.injective
        apply Subtype.ext
        have h1' : (s p.i : ℕ) = 2 * (s p.j : ℕ) := by simpa using congrArg Subtype.val h1
        have h2' : (s q.i : ℕ) = 2 * (s q.j : ℕ) := by simpa using congrArg Subtype.val h2
        rw [hpq] at h1'
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) (h1'.symm.trans h2')
      cases p; cases q; simp only [goodPairs.mk.injEq]; exact ⟨hpq, hj⟩
    · simp at hpq
    · simp at hpq
    · simp only [Sum.inr.injEq, Subtype.mk.injEq] at hpq
      have h1' : s p.i = 3 * s p.j := p.ratio.resolve_left h1
      have h2' : s q.i = 3 * s q.j := q.ratio.resolve_left h2
      have hj : p.j = q.j := by
        apply s.injective
        apply Subtype.ext
        have e1 : (s p.i : ℕ) = 3 * (s p.j : ℕ) := by simpa using congrArg Subtype.val h1'
        have e2 : (s q.i : ℕ) = 3 * (s q.j : ℕ) := by simpa using congrArg Subtype.val h2'
        rw [hpq] at e1
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) (e1.symm.trans e2)
      cases p; cases q; simp only [goodPairs.mk.injEq]; exact ⟨hpq, hj⟩
  have hcard_le : Fintype.card (goodPairs s) ≤ A.card + B.card := by
    have h1 := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_sum, Fintype.card_coe] using h1
  let R : Finset ℕ := Finset.univ.image (fun i : Fin 100 => strip2 (s i : ℕ))
  let C : Finset ℕ := Finset.univ.image (fun i : Fin 100 => strip3 (s i : ℕ))
  have hR_sub : R ⊆ (Finset.univ \ A).image (fun i => strip2 (s i : ℕ)) := by
    intro m hm
    rw [Finset.mem_image] at hm ⊢
    obtain ⟨i0, _, rfl⟩ := hm
    let T := Finset.univ.filter (fun i : Fin 100 => strip2 (s i : ℕ) = strip2 (s i0 : ℕ))
    have hTne : T.Nonempty := ⟨i0, by simp [T]⟩
    obtain ⟨imin, himinT, hmin⟩ := Finset.exists_min_image T (fun i => (s i : ℕ)) hTne
    have himin_eq : strip2 (s imin : ℕ) = strip2 (s i0 : ℕ) := (Finset.mem_filter.mp himinT).2
    refine ⟨imin, ?_, himin_eq⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro himinA
    rw [Finset.mem_filter] at himinA
    obtain ⟨_, j, hj⟩ := himinA
    have hjval : (s imin : ℕ) = 2 * (s j : ℕ) := congrArg Subtype.val hj
    have hjT : j ∈ T := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← himin_eq, hjval, strip2_two_mul]
    have hle := hmin j hjT
    have hpos : 0 < (s j : ℕ) := (s j).pos
    omega
  have hC_sub : C ⊆ (Finset.univ \ B).image (fun i => strip3 (s i : ℕ)) := by
    intro m hm
    rw [Finset.mem_image] at hm ⊢
    obtain ⟨i0, _, rfl⟩ := hm
    let T := Finset.univ.filter (fun i : Fin 100 => strip3 (s i : ℕ) = strip3 (s i0 : ℕ))
    have hTne : T.Nonempty := ⟨i0, by simp [T]⟩
    obtain ⟨imin, himinT, hmin⟩ := Finset.exists_min_image T (fun i => (s i : ℕ)) hTne
    have himin_eq : strip3 (s imin : ℕ) = strip3 (s i0 : ℕ) := (Finset.mem_filter.mp himinT).2
    refine ⟨imin, ?_, himin_eq⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro himinB
    rw [Finset.mem_filter] at himinB
    obtain ⟨_, j, hj⟩ := himinB
    have hjval : (s imin : ℕ) = 3 * (s j : ℕ) := congrArg Subtype.val hj
    have hjT : j ∈ T := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← himin_eq, hjval, strip3_three_mul]
    have hle := hmin j hjT
    have hpos : 0 < (s j : ℕ) := (s j).pos
    omega
  have hAR : A.card + R.card ≤ 100 := by
    have h1 : R.card ≤ (Finset.univ \ A).card :=
      (Finset.card_le_card hR_sub).trans Finset.card_image_le
    have h2 : A.card + (Finset.univ \ A).card = 100 := by
      rw [Finset.card_sdiff, Finset.inter_univ]
      have hle : A.card ≤ (Finset.univ : Finset (Fin 100)).card := Finset.card_le_univ A
      simp at hle ⊢
      omega
    omega
  have hBC : B.card + C.card ≤ 100 := by
    have h1 : C.card ≤ (Finset.univ \ B).card :=
      (Finset.card_le_card hC_sub).trans Finset.card_image_le
    have h2 : B.card + (Finset.univ \ B).card = 100 := by
      rw [Finset.card_sdiff, Finset.inter_univ]
      have hle : B.card ≤ (Finset.univ : Finset (Fin 100)).card := Finset.card_le_univ B
      simp at hle ⊢
      omega
    omega
  have hRC_prod : 100 ≤ R.card * C.card := by
    have hle : (Finset.univ : Finset (Fin 100)).card ≤ (R ×ˢ C).card := by
      apply Finset.card_le_card_of_injOn (fun i => (strip2 (s i : ℕ), strip3 (s i : ℕ)))
      · intro i _
        simp only [Finset.mem_coe, Finset.mem_product]
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
               Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      · intro i _ j _ hij
        simp only [Prod.mk.injEq] at hij
        apply s.injective
        apply Subtype.ext
        exact strip2_strip3_inj _ _ (s i).pos (s j).pos hij.1 hij.2
    simpa [Finset.card_product] using hle
  have hRC_sum : 20 ≤ R.card + C.card := by
    by_contra hlt
    push_neg at hlt
    have h1 : (R.card + C.card) ^ 2 ≥ 4 * (R.card * C.card) := by
      zify
      nlinarith [sq_nonneg ((R.card : ℤ) - (C.card : ℤ))]
    nlinarith
  omega

private def witnessEmb : Fin 100 ↪ ℕ+ :=
  ⟨fun k => ⟨2 ^ (k.val / 10) * 3 ^ (k.val % 10), by positivity⟩, by
    intro k1 k2 h
    have hval : 2 ^ (k1.val / 10) * 3 ^ (k1.val % 10) = 2 ^ (k2.val / 10) * 3 ^ (k2.val % 10) :=
      congrArg Subtype.val h
    have hb : 3 ^ (k1.val % 10) = 3 ^ (k2.val % 10) := by
      have hs := congrArg strip2 hval
      rw [strip2_pow2_mul, strip2_pow2_mul, strip2_odd (three_pow_mod_two _),
          strip2_odd (three_pow_mod_two _)] at hs
      exact hs
    have hmod : k1.val % 10 = k2.val % 10 := Nat.pow_right_injective (by norm_num) hb
    rw [hmod] at hval
    have ha : 2 ^ (k1.val / 10) = 2 ^ (k2.val / 10) :=
      Nat.eq_of_mul_eq_mul_right (by positivity) hval
    have hdiv : k1.val / 10 = k2.val / 10 := Nat.pow_right_injective (by norm_num) ha
    ext
    omega⟩

private lemma witness_card : Fintype.card (goodPairs witnessEmb) = 180 := by
  apply le_antisymm (upper_bound witnessEmb)
  let g : (Fin 9 × Fin 10) ⊕ (Fin 10 × Fin 9) → goodPairs witnessEmb := fun x =>
    match x with
    | Sum.inl (a, b) =>
      { i := ⟨(a.val + 1) * 10 + b.val, by omega⟩
        j := ⟨a.val * 10 + b.val, by omega⟩
        ratio := Or.inl (by
          apply Subtype.ext
          change 2 ^ (((a.val + 1) * 10 + b.val) / 10) * 3 ^ (((a.val + 1) * 10 + b.val) % 10) =
            2 * (2 ^ ((a.val * 10 + b.val) / 10) * 3 ^ ((a.val * 10 + b.val) % 10))
          have h1 : ((a.val + 1) * 10 + b.val) / 10 = a.val + 1 := by omega
          have h2 : ((a.val + 1) * 10 + b.val) % 10 = b.val := by omega
          have h3 : (a.val * 10 + b.val) / 10 = a.val := by omega
          have h4 : (a.val * 10 + b.val) % 10 = b.val := by omega
          rw [h1, h2, h3, h4, pow_succ]
          ring) }
    | Sum.inr (a, b) =>
      { i := ⟨a.val * 10 + (b.val + 1), by omega⟩
        j := ⟨a.val * 10 + b.val, by omega⟩
        ratio := Or.inr (by
          apply Subtype.ext
          change 2 ^ ((a.val * 10 + (b.val + 1)) / 10) * 3 ^ ((a.val * 10 + (b.val + 1)) % 10) =
            3 * (2 ^ ((a.val * 10 + b.val) / 10) * 3 ^ ((a.val * 10 + b.val) % 10))
          have h1 : (a.val * 10 + (b.val + 1)) / 10 = a.val := by omega
          have h2 : (a.val * 10 + (b.val + 1)) % 10 = b.val + 1 := by omega
          have h3 : (a.val * 10 + b.val) / 10 = a.val := by omega
          have h4 : (a.val * 10 + b.val) % 10 = b.val := by omega
          rw [h1, h2, h3, h4, pow_succ]
          ring) }
  have hg : Function.Injective g := by
    intro x y hxy
    cases x with
    | inl ab1 =>
      rcases ab1 with ⟨a1, b1⟩
      cases y with
      | inl ab2 =>
        rcases ab2 with ⟨a2, b2⟩
        have hi : (a1.val + 1) * 10 + b1.val = (a2.val + 1) * 10 + b2.val :=
          congrArg (fun p : goodPairs witnessEmb => p.i.val) hxy
        have ha : a1 = a2 := Fin.ext (by omega)
        have hb : b1 = b2 := Fin.ext (by omega)
        rw [ha, hb]
      | inr ab2 =>
        rcases ab2 with ⟨a2, b2⟩
        have hi : (a1.val + 1) * 10 + b1.val = a2.val * 10 + (b2.val + 1) :=
          congrArg (fun p : goodPairs witnessEmb => p.i.val) hxy
        have hj : a1.val * 10 + b1.val = a2.val * 10 + b2.val :=
          congrArg (fun p : goodPairs witnessEmb => p.j.val) hxy
        omega
    | inr ab1 =>
      rcases ab1 with ⟨a1, b1⟩
      cases y with
      | inl ab2 =>
        rcases ab2 with ⟨a2, b2⟩
        have hi : a1.val * 10 + (b1.val + 1) = (a2.val + 1) * 10 + b2.val :=
          congrArg (fun p : goodPairs witnessEmb => p.i.val) hxy
        have hj : a1.val * 10 + b1.val = a2.val * 10 + b2.val :=
          congrArg (fun p : goodPairs witnessEmb => p.j.val) hxy
        omega
      | inr ab2 =>
        rcases ab2 with ⟨a2, b2⟩
        have hi : a1.val * 10 + (b1.val + 1) = a2.val * 10 + (b2.val + 1) :=
          congrArg (fun p : goodPairs witnessEmb => p.i.val) hxy
        have ha : a1 = a2 := Fin.ext (by omega)
        have hb : b1 = b2 := Fin.ext (by omega)
        rw [ha, hb]
  have hle := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_sum, Fintype.card_prod] using hle

end Izho2014P3Aux

abbrev izho_2014_p3_solution : ℕ := 180

/--
There are given 100 distinct positive integers. We call a pair of integers among them good if the ratio of its elements is either 2 or 3. What is the maximum number $g$ of good pairs that these 100 numbers can form? (A same number can be used in several pairs.)
-/
theorem izho_2014_p3 :
    IsGreatest (Set.range fun x => Fintype.card (goodPairs x)) izho_2014_p3_solution := by
  refine ⟨⟨Izho2014P3Aux.witnessEmb, Izho2014P3Aux.witness_card⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact Izho2014P3Aux.upper_bound s
