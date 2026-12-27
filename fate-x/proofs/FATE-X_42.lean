import Mathlib

section FATE_X_42_Helpers

noncomputable section

variable {k : Type} [Field k]

private lemma single_one_ne_zero (i : Fin 2) : (Finsupp.single i 1 : Fin 2 →₀ ℕ) ≠ 0 := by
  intro h
  have := DFunLike.congr_fun h i
  simp at this

private lemma single_zero_ne_single_one :
    (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
  intro h
  have := DFunLike.congr_fun h 0
  simp at this

private abbrev PS (k : Type) [Field k] := MvPowerSeries (Fin 2) k

/-- Construct an exponent `Fin 2 →₀ ℕ` from a pair `(a, b)`. -/
private def mkExp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
private lemma mkExp_apply_zero (a b : ℕ) : mkExp a b 0 = a := by
  simp [mkExp]

@[simp]
private lemma mkExp_apply_one (a b : ℕ) : mkExp a b 1 = b := by
  simp [mkExp]

private lemma mkExp_eta (d : Fin 2 →₀ ℕ) : mkExp (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp [mkExp]

private lemma mkExp_add (a₁ b₁ a₂ b₂ : ℕ) :
    mkExp a₁ b₁ + mkExp a₂ b₂ = mkExp (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i <;> simp [mkExp]

private lemma mkExp_zero : mkExp 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [mkExp]

private lemma mkExp_inj {a₁ b₁ a₂ b₂ : ℕ} (h : mkExp a₁ b₁ = mkExp a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1

/-- Total degree of an exponent in `Fin 2 →₀ ℕ`. -/
private def expDeg (d : Fin 2 →₀ ℕ) : ℕ := d 0 + d 1

@[simp]
private lemma expDeg_mkExp (a b : ℕ) : expDeg (mkExp a b) = a + b := by
  simp [expDeg]

@[simp]
private lemma expDeg_add (d₁ d₂ : Fin 2 →₀ ℕ) : expDeg (d₁ + d₂) = expDeg d₁ + expDeg d₂ := by
  simp only [expDeg, Finsupp.add_apply]; omega

@[simp]
private lemma expDeg_zero : expDeg 0 = 0 := by
  simp [expDeg]

private lemma expDeg_eq_zero_iff (d : Fin 2 →₀ ℕ) : expDeg d = 0 ↔ d = 0 := by
  constructor
  · intro h
    ext i
    fin_cases i <;> simp only [expDeg] at h <;> simp <;> omega
  · rintro rfl; simp

/-- Every element in `(X 0, X 1)^n` has zero coefficients in total degree `< n`. -/
private lemma coeff_eq_zero_of_mem_maxIdeal_pow {n : ℕ} {f : PS k}
    (hf : f ∈ (Ideal.span {(MvPowerSeries.X 0 : PS k), MvPowerSeries.X 1}) ^ n)
    {d : Fin 2 →₀ ℕ} (hd : expDeg d < n) :
    MvPowerSeries.coeff k d f = 0 := by
  induction n generalizing f d with
  | zero => omega
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro f₁ hf₁ f₂ hf₂
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp2 : p.2 = 0
      · rw [hp2]
        have hconst : MvPowerSeries.coeff k 0 f₂ = 0 := by
          have hle : Ideal.span {(MvPowerSeries.X 0 : PS k), MvPowerSeries.X 1} ≤
              RingHom.ker (MvPowerSeries.constantCoeff (Fin 2) k) := by
            rw [Ideal.span_le]
            intro x hx
            rcases hx with rfl | rfl <;> simp [RingHom.mem_ker]
          exact hle hf₂
        simp [hconst]
      · have hpos : 0 < expDeg p.2 := by
          by_contra h0
          exact hp2 ((expDeg_eq_zero_iff p.2).mp (by omega))
        have hlt : expDeg p.1 < n := by
          have hsum : expDeg p.1 + expDeg p.2 = expDeg d := by rw [← expDeg_add, hp]
          omega
        simp [ih hf₁ hlt]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]

/-- If `f` has zero coefficients of total degree `< n` and `g` has zero coefficients of
total degree `< m`, then `f * g` has zero coefficients of total degree `< n + m`. -/
private lemma coeff_mul_eq_zero_of_lt {n m : ℕ} {f g : PS k}
    (hf : ∀ d, expDeg d < n → MvPowerSeries.coeff k d f = 0)
    (hg : ∀ d, expDeg d < m → MvPowerSeries.coeff k d g = 0)
    {d : Fin 2 →₀ ℕ} (hd : expDeg d < n + m) :
    MvPowerSeries.coeff k d (f * g) = 0 := by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hsum : expDeg p.1 + expDeg p.2 = expDeg d := by rw [← expDeg_add, hp]
  by_cases h1 : expDeg p.1 < n
  · simp [hf p.1 h1]
  · simp [hg p.2 (by omega)]

/-- If `f` has zero constant term, `f ^ n` has zero coefficients of total degree `< n`. -/
private lemma coeff_pow_eq_zero_of_lt {n : ℕ} {f : PS k}
    (hf : MvPowerSeries.coeff k 0 f = 0) {d : Fin 2 →₀ ℕ} (hd : expDeg d < n) :
    MvPowerSeries.coeff k d (f ^ n) = 0 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    refine coeff_mul_eq_zero_of_lt (fun d' hd' => ih hd') (fun d' hd' => ?_) hd
    have : d' = 0 := (expDeg_eq_zero_iff d').mp (by omega)
    subst this
    exact hf

/-- If `A` and `B` have zero constant term, `A ^ i * B ^ j` has zero coefficients of degree `< i + j`. -/
private lemma coeff_pow_mul_pow_eq_zero_of_lt {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0)
    {i j : ℕ} {d : Fin 2 →₀ ℕ} (hd : expDeg d < i + j) :
    MvPowerSeries.coeff k d (A ^ i * B ^ j) = 0 :=
  coeff_mul_eq_zero_of_lt (fun _ h => coeff_pow_eq_zero_of_lt hA0 h)
    (fun _ h => coeff_pow_eq_zero_of_lt hB0 h) hd

/-- Recursive construction of coefficients `(u a b, v a b)` so `A * B = g`. -/
private def factorCoeffs (g : PS k) (a b : ℕ) : k × k :=
  if h0 : a + b = 0 then (0, 0)
  else if h1 : a + b = 1 then
    if a = 1 then (1, 0) else (0, 1)
  else
    let uval : k :=
      if ha : a = 0 then
        MvPowerSeries.coeff k (mkExp 0 (b + 1)) g -
          ∑ j ∈ (Finset.Ico 2 b).attach,
            (factorCoeffs g 0 j.1).1 * (factorCoeffs g 0 (b + 1 - j.1)).2
      else 0
    let vval : k :=
      MvPowerSeries.coeff k (mkExp (a + 1) b) g -
        ∑ j ∈ (Finset.Ico 2 (min (b + 1) (a + b))).attach,
          (factorCoeffs g 0 j.1).1 * (factorCoeffs g (a + 1) (b - j.1)).2
    (uval, vval)
termination_by a + b
decreasing_by
  · have hj := Finset.mem_Ico.mp j.2; omega
  · have hj := Finset.mem_Ico.mp j.2; omega
  · have hj := Finset.mem_Ico.mp j.2; omega
  · have hj := Finset.mem_Ico.mp j.2; omega

private lemma factorCoeffs_zero (g : PS k) : factorCoeffs g 0 0 = (0, 0) := by
  unfold factorCoeffs; simp

private lemma factorCoeffs_one_zero (g : PS k) : factorCoeffs g 1 0 = (1, 0) := by
  unfold factorCoeffs; simp

private lemma factorCoeffs_zero_one (g : PS k) : factorCoeffs g 0 1 = (0, 1) := by
  unfold factorCoeffs; simp

private lemma factorCoeffs_fst_eq_zero (g : PS k) {a b : ℕ} (ha : a ≠ 0) (hab : 2 ≤ a + b) :
    (factorCoeffs g a b).1 = 0 := by
  unfold factorCoeffs
  have h0 : a + b ≠ 0 := by omega
  have h1 : a + b ≠ 1 := by omega
  simp [h0, h1, ha]

private lemma factorCoeffs_fst_zero (g : PS k) {b : ℕ} (hb : 2 ≤ b) :
    (factorCoeffs g 0 b).1 =
      MvPowerSeries.coeff k (mkExp 0 (b + 1)) g -
        ∑ j ∈ Finset.Ico 2 b, (factorCoeffs g 0 j).1 * (factorCoeffs g 0 (b + 1 - j)).2 := by
  conv_lhs => unfold factorCoeffs
  have h0 : 0 + b ≠ 0 := by omega
  have h1 : 0 + b ≠ 1 := by omega
  simp only [h0, ↓reduceDIte, h1]
  rw [Finset.sum_attach (Finset.Ico 2 b) (fun j => (factorCoeffs g 0 j).1 * (factorCoeffs g 0 (b + 1 - j)).2)]

private lemma factorCoeffs_snd (g : PS k) {a b : ℕ} (hab : 2 ≤ a + b) :
    (factorCoeffs g a b).2 =
      MvPowerSeries.coeff k (mkExp (a + 1) b) g -
        ∑ j ∈ Finset.Ico 2 (min (b + 1) (a + b)),
          (factorCoeffs g 0 j).1 * (factorCoeffs g (a + 1) (b - j)).2 := by
  conv_lhs => unfold factorCoeffs
  have h0 : a + b ≠ 0 := by omega
  have h1 : a + b ≠ 1 := by omega
  simp only [h0, ↓reduceDIte, h1]
  rw [Finset.sum_attach (Finset.Ico 2 (min (b + 1) (a + b)))
    (fun j => (factorCoeffs g 0 j).1 * (factorCoeffs g (a + 1) (b - j)).2)]

/-- Helper for expanding `MvPowerSeries.coeff k (mkExp a b) (A * B)` as a double sum over `ℕ`. -/
private lemma coeff_mul_mkExp (A B : PS k) (a b : ℕ) :
    MvPowerSeries.coeff k (mkExp a b) (A * B) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        MvPowerSeries.coeff k (mkExp i j) A * MvPowerSeries.coeff k (mkExp (a - i) (b - j)) B := by
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => (p.1 0, p.1 1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = a := by simpa using DFunLike.congr_fun hp 0
    have h1 : p.1 1 + p.2 1 = b := by simpa using DFunLike.congr_fun hp 1
    dsimp only
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_antidiagonal] at hp₁ hp₂
    have h10 : p₁.1 0 = p₂.1 0 := congrArg Prod.fst heq
    have h11 : p₁.1 1 = p₂.1 1 := congrArg Prod.snd heq
    have hf1 : p₁.1 = p₂.1 := by ext i; fin_cases i <;> assumption
    have hf2 : p₁.2 = p₂.2 := by
      ext i
      have e1 := DFunLike.congr_fun hp₁ i
      have e2 := DFunLike.congr_fun hp₂ i
      simp only [Finsupp.add_apply] at e1 e2
      have hfi := DFunLike.congr_fun hf1 i
      omega
    exact Prod.ext hf1 hf2
  · intro q hq
    rcases Finset.mem_product.mp hq with ⟨hq0, hq1⟩
    rw [Finset.mem_range] at hq0 hq1
    refine ⟨(mkExp q.1 q.2, mkExp (a - q.1) (b - q.2)), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal, mkExp_add]
      congr 1 <;> omega
    · simp
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = a := by simpa using DFunLike.congr_fun hp 0
    have h1 : p.1 1 + p.2 1 = b := by simpa using DFunLike.congr_fun hp 1
    have hp1 : mkExp (p.1 0) (p.1 1) = p.1 := mkExp_eta p.1
    have hp2 : mkExp (a - p.1 0) (b - p.1 1) = p.2 := by
      rw [show a - p.1 0 = p.2 0 by omega, show b - p.1 1 = p.2 1 by omega]
      exact mkExp_eta p.2
    rw [hp1, hp2]

/-- Factor `g = A * B` with `A = X 0 + O(2)` and `B = X 1 + O(2)`. -/
private lemma exists_factor_xy (g : PS k)
    (hg : g - .X 0 * .X 1 ∈ (Ideal.span {(MvPowerSeries.X 0 : PS k), MvPowerSeries.X 1}) ^ 3) :
    ∃ A B : PS k, A * B = g ∧
      (∀ d, expDeg d < 2 → MvPowerSeries.coeff k d (A - .X 0) = 0) ∧
      (∀ d, expDeg d < 2 → MvPowerSeries.coeff k d (B - .X 1) = 0) := by
  let A : PS k := fun d => (factorCoeffs g (d 0) (d 1)).1
  let B : PS k := fun d => (factorCoeffs g (d 0) (d 1)).2
  have hA : ∀ a b, MvPowerSeries.coeff k (mkExp a b) A = (factorCoeffs g a b).1 := fun a b => by
    change (factorCoeffs g (mkExp a b 0) (mkExp a b 1)).1 = _
    simp
  have hB : ∀ a b, MvPowerSeries.coeff k (mkExp a b) B = (factorCoeffs g a b).2 := fun a b => by
    change (factorCoeffs g (mkExp a b 0) (mkExp a b 1)).2 = _
    simp
  have hg_low : ∀ a b, a + b < 3 →
      MvPowerSeries.coeff k (mkExp a b) g =
        MvPowerSeries.coeff k (mkExp a b) ((MvPowerSeries.X 0 : PS k) * MvPowerSeries.X 1) := by
    intro a b hab
    have h := coeff_eq_zero_of_mem_maxIdeal_pow hg (d := mkExp a b) (by simpa using hab)
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hX01 : ∀ a b,
      MvPowerSeries.coeff k (mkExp a b) ((MvPowerSeries.X 0 : PS k) * MvPowerSeries.X 1) =
        if a = 1 ∧ b = 1 then 1 else 0 := by
    intro a b
    rw [show (MvPowerSeries.X 0 : PS k) * MvPowerSeries.X 1 =
      MvPowerSeries.monomial k (mkExp 1 1) 1 by
        simp only [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one, mkExp]]
    rw [MvPowerSeries.coeff_monomial]
    by_cases h : a = 1 ∧ b = 1
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : mkExp a b ≠ mkExp 1 1 := fun heq => h (mkExp_inj heq)
      simp [h, hne]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · ext d
    rw [← mkExp_eta d]
    generalize d 0 = a', d 1 = b'
    rw [coeff_mul_mkExp]
    simp_rw [hA, hB]
    by_cases hdeg : a' + b' < 3
    · rw [hg_low a' b' hdeg, hX01 a' b']
      have ha_lt : a' < 3 := by omega
      have hb_lt : b' < 3 := by omega
      interval_cases a' <;> interval_cases b' <;>
        (try omega) <;>
        simp [Finset.sum_range_succ, factorCoeffs_zero, factorCoeffs_one_zero,
          factorCoeffs_zero_one]
    · by_cases ha' : a' = 0
      · subst ha'
        obtain ⟨b, rfl⟩ : ∃ b, b' = b + 1 := ⟨b' - 1, by omega⟩
        have hb2 : 2 ≤ b := by omega
        simp only [zero_add, Finset.sum_range_one, Nat.zero_sub]
        have hsplit : ∑ j ∈ Finset.range (b + 2),
            (factorCoeffs g 0 j).1 * (factorCoeffs g 0 (b + 1 - j)).2 =
            (factorCoeffs g 0 b).1 * (factorCoeffs g 0 1).2 +
            ∑ j ∈ Finset.Ico 2 b,
              (factorCoeffs g 0 j).1 * (factorCoeffs g 0 (b + 1 - j)).2 := by
          have hsub : Finset.Ico 2 b ⊆ Finset.range (b + 2) := fun j hj =>
            Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj).2; omega)
          have hb_mem : b ∈ Finset.range (b + 2) \ Finset.Ico 2 b := by
            simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
          rw [← Finset.sum_sdiff hsub]
          congr 1
          rw [← Finset.add_sum_erase _ _ hb_mem]
          have hrest : ∑ j ∈ (Finset.range (b + 2) \ Finset.Ico 2 b).erase b,
              (factorCoeffs g 0 j).1 * (factorCoeffs g 0 (b + 1 - j)).2 = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hj
            have hcases : j = 0 ∨ j = 1 ∨ j = b + 1 := by omega
            rcases hcases with rfl | rfl | rfl
            · simp [factorCoeffs_zero]
            · simp [factorCoeffs_zero_one]
            · simp [factorCoeffs_zero]
          rw [hrest, add_zero, show b + 1 - b = 1 by omega]
        rw [hsplit, factorCoeffs_zero_one, mul_one, factorCoeffs_fst_zero g hb2]
        ring
      · obtain ⟨a, rfl⟩ : ∃ a, a' = a + 1 := ⟨a' - 1, by omega⟩
        have hab2 : 2 ≤ a + b' := by omega
        have houter : ∑ i ∈ Finset.range (a + 2), ∑ j ∈ Finset.range (b' + 1),
            (factorCoeffs g i j).1 * (factorCoeffs g (a + 1 - i) (b' - j)).2 =
            (∑ j ∈ Finset.range (b' + 1),
              (factorCoeffs g 0 j).1 * (factorCoeffs g (a + 1) (b' - j)).2) +
            (∑ j ∈ Finset.range (b' + 1),
              (factorCoeffs g 1 j).1 * (factorCoeffs g a (b' - j)).2) := by
          have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (a + 2) := by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_sdiff h01]
          have hzero : ∑ i ∈ Finset.range (a + 2) \ {0, 1}, ∑ j ∈ Finset.range (b' + 1),
              (factorCoeffs g i j).1 * (factorCoeffs g (a + 1 - i) (b' - j)).2 = 0 := by
            refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
            simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton] at hi
            rw [factorCoeffs_fst_eq_zero g (by omega) (by omega), zero_mul]
          rw [hzero, zero_add, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
          simp
        rw [houter]
        have hsum1 : ∑ j ∈ Finset.range (b' + 1),
            (factorCoeffs g 1 j).1 * (factorCoeffs g a (b' - j)).2 =
            (factorCoeffs g a b').2 := by
          rw [Finset.sum_eq_single 0]
          · simp [factorCoeffs_one_zero]
          · intro j _ hj0
            rw [factorCoeffs_fst_eq_zero g (by omega) (by omega), zero_mul]
          · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
        have hsum0 : ∑ j ∈ Finset.range (b' + 1),
            (factorCoeffs g 0 j).1 * (factorCoeffs g (a + 1) (b' - j)).2 =
            ∑ j ∈ Finset.Ico 2 (min (b' + 1) (a + b')),
              (factorCoeffs g 0 j).1 * (factorCoeffs g (a + 1) (b' - j)).2 := by
          have hsub : Finset.Ico 2 (min (b' + 1) (a + b')) ⊆ Finset.range (b' + 1) := by
            intro j hj
            have := (Finset.mem_Ico.mp hj).2
            exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_sdiff hsub]
          have hrest : ∑ j ∈ Finset.range (b' + 1) \ Finset.Ico 2 (min (b' + 1) (a + b')),
              (factorCoeffs g 0 j).1 * (factorCoeffs g (a + 1) (b' - j)).2 = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hj
            by_cases hj0 : j = 0
            · subst hj0; simp [factorCoeffs_zero]
            · by_cases hj1 : j = 1
              · subst hj1; simp [factorCoeffs_zero_one]
              · have ha0 : a = 0 ∧ j = b' := by omega
                rcases ha0 with ⟨rfl, rfl⟩
                simp [factorCoeffs_one_zero]
          rw [hrest, zero_add]
        rw [hsum1, hsum0, factorCoeffs_snd g hab2]
        ring
  · intro d hd
    rw [← mkExp_eta d, map_sub, hA]
    have hd' : d 0 + d 1 < 2 := hd
    have : d 0 = 0 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 0 ∨ d 0 = 0 ∧ d 1 = 1 := by omega
    rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1] <;>
      simp [factorCoeffs_zero, factorCoeffs_one_zero, factorCoeffs_zero_one,
        MvPowerSeries.coeff_X, mkExp, (single_one_ne_zero 0).symm, single_zero_ne_single_one.symm]
  · intro d hd
    rw [← mkExp_eta d, map_sub, hB]
    have hd' : d 0 + d 1 < 2 := hd
    have : d 0 = 0 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 0 ∨ d 0 = 0 ∧ d 1 = 1 := by omega
    rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1] <;>
      simp [factorCoeffs_zero, factorCoeffs_one_zero, factorCoeffs_zero_one,
        MvPowerSeries.coeff_X, mkExp, (single_one_ne_zero 1).symm, single_zero_ne_single_one]

/-- Substitution of two power series `A, B` (with zero constant term) into a power series `f`. -/
private def substFun (A B : PS k) (f : PS k) : PS k :=
  fun d =>
    ∑ i ∈ Finset.range (expDeg d + 1), ∑ j ∈ Finset.range (expDeg d + 1),
      MvPowerSeries.coeff k (mkExp i j) f * MvPowerSeries.coeff k d (A ^ i * B ^ j)

private lemma coeff_substFun (A B f : PS k) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff k d (substFun A B f) =
      ∑ i ∈ Finset.range (expDeg d + 1), ∑ j ∈ Finset.range (expDeg d + 1),
        MvPowerSeries.coeff k (mkExp i j) f * MvPowerSeries.coeff k d (A ^ i * B ^ j) := rfl

/-- Increasing the summation bound in `substFun` does not change the value when `A, B` have
zero constant term. -/
private lemma coeff_substFun_eq_sum_ge {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0)
    (f : PS k) (d : Fin 2 →₀ ℕ) {N : ℕ} (hN : expDeg d ≤ N) :
    MvPowerSeries.coeff k d (substFun A B f) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        MvPowerSeries.coeff k (mkExp i j) f * MvPowerSeries.coeff k d (A ^ i * B ^ j) := by
  rw [coeff_substFun]
  have hsub : Finset.range (expDeg d + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (by omega)
  symm
  rw [← Finset.sum_sdiff hsub]
  have houter : ∑ i ∈ Finset.range (N + 1) \ Finset.range (expDeg d + 1),
      ∑ j ∈ Finset.range (N + 1),
        MvPowerSeries.coeff k (mkExp i j) f * MvPowerSeries.coeff k d (A ^ i * B ^ j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    simp only [Finset.mem_sdiff, Finset.mem_range] at hi
    rw [coeff_pow_mul_pow_eq_zero_of_lt hA0 hB0 (by omega), mul_zero]
  rw [houter, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sdiff hsub]
  have hinner : ∑ j ∈ Finset.range (N + 1) \ Finset.range (expDeg d + 1),
      MvPowerSeries.coeff k (mkExp i j) f * MvPowerSeries.coeff k d (A ^ i * B ^ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_sdiff, Finset.mem_range] at hj
    rw [coeff_pow_mul_pow_eq_zero_of_lt hA0 hB0 (by omega), mul_zero]
  rw [hinner, zero_add]

/-- 1D triangle reindexing when `F a b = 0` for `a + b > N`. -/
private lemma sum_range_triangle {α : Type*} [AddCommMonoid α] (N : ℕ) (F : ℕ → ℕ → α)
    (hF : ∀ a b, N < a + b → F a b = 0) :
    ∑ s ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (s + 1), F a (s - a) =
    ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), F a b := by
  have hL : ∑ s ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (s + 1), F a (s - a) =
      ∑ x ∈ (Finset.range (N + 1)).sigma (fun s => Finset.range (s + 1)), F x.2 (x.1 - x.2) :=
    (Finset.sum_sigma (Finset.range (N + 1)) (fun s => Finset.range (s + 1))
      (fun (x : Σ _ : ℕ, ℕ) => F x.2 (x.1 - x.2))).symm
  rw [hL, ← Finset.sum_product']
  have hfilter : ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 ≤ N),
      F p.1 p.2 = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), F p.1 p.2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp_mem hp => ?_
    simp only [Finset.mem_filter, hp_mem, true_and] at hp
    have hgt : N < p.1 + p.2 := by omega
    exact hF p.1 p.2 hgt
  rw [← hfilter]
  refine Finset.sum_nbij' (fun x => (x.2, x.1 - x.2)) (fun p => ⟨p.1 + p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
    rw [Finset.mem_range] at hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_sigma]
    dsimp only
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · intro x hx
    rcases x with ⟨s, a⟩
    rcases Finset.mem_sigma.mp hx with ⟨_, hx2⟩
    rw [Finset.mem_range] at hx2
    dsimp only at hx2
    exact Sigma.ext (by change a + (s - a) = s; omega) (heq_of_eq rfl)
  · intro p _
    ext <;> dsimp <;> omega
  · intro _ _; rfl

/-- Substitution as a ring homomorphism `k[[X₀, X₁]] →+* k[[X₀, X₁]]`. -/
private def substHom {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0) :
    PS k →+* PS k where
  toFun := substFun A B
  map_one' := by
    ext d
    rw [coeff_substFun]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [mkExp_zero]
      · intro j _ hj0
        have hne : mkExp 0 j ≠ 0 := fun h => hj0 (mkExp_inj (h.trans mkExp_zero.symm)).2
        simp [MvPowerSeries.coeff_one, hne]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · intro i _ hi0
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : mkExp i j ≠ 0 := fun h => hi0 (mkExp_inj (h.trans mkExp_zero.symm)).1
      simp [MvPowerSeries.coeff_one, hne]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  map_zero' := by
    ext d
    simp [coeff_substFun]
  map_add' f g := by
    ext d
    simp only [map_add, coeff_substFun, add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    ext d
    set N := expDeg d
    rw [coeff_substFun, MvPowerSeries.coeff_mul]
    have hRHS : ∑ p ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff k p.1 (substFun A B f) * MvPowerSeries.coeff k p.2 (substFun A B g) =
        ∑ p ∈ Finset.antidiagonal d,
          ∑ i₁ ∈ Finset.range (N + 1), ∑ i₂ ∈ Finset.range (N + 1),
          ∑ j₁ ∈ Finset.range (N + 1), ∑ j₂ ∈ Finset.range (N + 1),
            (MvPowerSeries.coeff k (mkExp i₁ j₁) f * MvPowerSeries.coeff k (mkExp i₂ j₂) g) *
            (MvPowerSeries.coeff k p.1 (A ^ i₁ * B ^ j₁) *
              MvPowerSeries.coeff k p.2 (A ^ i₂ * B ^ j₂)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      have hsum : expDeg p.1 + expDeg p.2 = N := by rw [← expDeg_add, hp]
      rw [coeff_substFun_eq_sum_ge hA0 hB0 f p.1 (N := N) (by omega),
          coeff_substFun_eq_sum_ge hA0 hB0 g p.2 (N := N) (by omega)]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    rw [hRHS]
    simp_rw [Finset.sum_comm (s := Finset.antidiagonal d)]
    have hcombine : ∀ i₁ i₂ j₁ j₂,
        ∑ p ∈ Finset.antidiagonal d,
          (MvPowerSeries.coeff k (mkExp i₁ j₁) f * MvPowerSeries.coeff k (mkExp i₂ j₂) g) *
          (MvPowerSeries.coeff k p.1 (A ^ i₁ * B ^ j₁) *
            MvPowerSeries.coeff k p.2 (A ^ i₂ * B ^ j₂)) =
        (MvPowerSeries.coeff k (mkExp i₁ j₁) f * MvPowerSeries.coeff k (mkExp i₂ j₂) g) *
          MvPowerSeries.coeff k d (A ^ (i₁ + i₂) * B ^ (j₁ + j₂)) := by
      intro i₁ i₂ j₁ j₂
      rw [← Finset.mul_sum, ← MvPowerSeries.coeff_mul]
      congr 2; ring
    simp_rw [hcombine]
    -- Reindex LHS using `sum_range_triangle` twice
    have h2 : ∀ i₁ i₂,
        ∑ j ∈ Finset.range (N + 1), ∑ j₁ ∈ Finset.range (j + 1),
          (MvPowerSeries.coeff k (mkExp i₁ j₁) f * MvPowerSeries.coeff k (mkExp i₂ (j - j₁)) g) *
            MvPowerSeries.coeff k d (A ^ (i₁ + i₂) * B ^ j) =
        ∑ j₁ ∈ Finset.range (N + 1), ∑ j₂ ∈ Finset.range (N + 1),
          (MvPowerSeries.coeff k (mkExp i₁ j₁) f * MvPowerSeries.coeff k (mkExp i₂ j₂) g) *
            MvPowerSeries.coeff k d (A ^ (i₁ + i₂) * B ^ (j₁ + j₂)) := by
      intro i₁ i₂
      have htri := sum_range_triangle N
        (fun j₁ j₂ =>
          (MvPowerSeries.coeff k (mkExp i₁ j₁) f * MvPowerSeries.coeff k (mkExp i₂ j₂) g) *
            MvPowerSeries.coeff k d (A ^ (i₁ + i₂) * B ^ (j₁ + j₂)))
        (fun j₁ j₂ hj => by
          dsimp only
          rw [coeff_pow_mul_pow_eq_zero_of_lt hA0 hB0 (i := i₁ + i₂) (j := j₁ + j₂) (by omega),
            mul_zero])
      rw [← htri]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j₁ hj₁ => ?_
      rw [Finset.mem_range] at hj₁
      dsimp only
      rw [show j₁ + (j - j₁) = j by omega]
    simp_rw [← h2]
    have h1 := sum_range_triangle N
      (fun i₁ i₂ => ∑ j ∈ Finset.range (N + 1), ∑ j₁ ∈ Finset.range (j + 1),
        (MvPowerSeries.coeff k (mkExp i₁ j₁) f * MvPowerSeries.coeff k (mkExp i₂ (j - j₁)) g) *
          MvPowerSeries.coeff k d (A ^ (i₁ + i₂) * B ^ j))
      (fun i₁ i₂ hi => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j₁ _ => by
        rw [coeff_pow_mul_pow_eq_zero_of_lt hA0 hB0 (i := i₁ + i₂) (j := j) (by omega), mul_zero])
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [coeff_mul_mkExp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
    rw [Finset.mem_range] at hi₁
    dsimp only
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j₁ _ => ?_
    rw [show i₁ + (i - i₁) = i by omega]

private lemma substHom_X_zero {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0) :
    substHom hA0 hB0 (MvPowerSeries.X 0) = A := by
  ext d
  change MvPowerSeries.coeff k d (substFun A B (MvPowerSeries.X 0)) = _
  rw [coeff_substFun_eq_sum_ge hA0 hB0 _ d (N := max (expDeg d) 1) (le_max_left _ _)]
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single 0]
    · simp [MvPowerSeries.coeff_X, mkExp]
    · intro j _ hj0
      have hne : mkExp 1 j ≠ Finsupp.single 0 1 := fun h => by
        have := DFunLike.congr_fun h 1; simp [mkExp] at this; exact hj0 this
      simp [MvPowerSeries.coeff_X, hne]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  · intro i _ hi1
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : mkExp i j ≠ Finsupp.single 0 1 := fun h => by
      have := DFunLike.congr_fun h 0; simp [mkExp] at this; exact hi1 this
    simp [MvPowerSeries.coeff_X, hne]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma substHom_X_one {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0) :
    substHom hA0 hB0 (MvPowerSeries.X 1) = B := by
  ext d
  change MvPowerSeries.coeff k d (substFun A B (MvPowerSeries.X 1)) = _
  rw [coeff_substFun_eq_sum_ge hA0 hB0 _ d (N := max (expDeg d) 1) (le_max_left _ _)]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 1]
    · simp [MvPowerSeries.coeff_X, mkExp]
    · intro j _ hj1
      have hne : mkExp 0 j ≠ Finsupp.single 1 1 := fun h => by
        have := DFunLike.congr_fun h 1; simp [mkExp] at this; exact hj1 this
      simp [MvPowerSeries.coeff_X, hne]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  · intro i _ hi0
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : mkExp i j ≠ Finsupp.single 1 1 := fun h => by
      have := DFunLike.congr_fun h 0; simp [mkExp] at this; exact hi0 this
    simp [MvPowerSeries.coeff_X, hne]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

private lemma substHom_C {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0) (c : k) :
    substHom hA0 hB0 (MvPowerSeries.C (Fin 2) k c) = MvPowerSeries.C (Fin 2) k c := by
  ext d
  change MvPowerSeries.coeff k d (substFun A B (MvPowerSeries.C (Fin 2) k c)) = _
  rw [coeff_substFun]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [mkExp_zero, MvPowerSeries.coeff_C, MvPowerSeries.coeff_one]
    · intro j _ hj0
      have hne : mkExp 0 j ≠ 0 := fun h => hj0 (mkExp_inj (h.trans mkExp_zero.symm)).2
      simp [MvPowerSeries.coeff_C, hne]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  · intro i _ hi0
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : mkExp i j ≠ 0 := fun h => hi0 (mkExp_inj (h.trans mkExp_zero.symm)).1
    simp [MvPowerSeries.coeff_C, hne]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- If `A - X 0` has order `≥ 2`, then `A^n - (X 0)^n` has order `≥ n + 1`. -/
private lemma coeff_pow_sub_X_pow_eq_zero {idx : Fin 2} {A : PS k}
    (hA : ∀ d, expDeg d < 2 → MvPowerSeries.coeff k d (A - MvPowerSeries.X idx) = 0)
    (n : ℕ) {d : Fin 2 →₀ ℕ} (hd : expDeg d < n + 1) :
    MvPowerSeries.coeff k d (A ^ n - (MvPowerSeries.X idx) ^ n) = 0 := by
  have hA0 : MvPowerSeries.coeff k 0 A = 0 := by
    have := hA 0 (by simp)
    rw [map_sub, MvPowerSeries.coeff_X, if_neg (single_one_ne_zero idx).symm, sub_zero] at this
    exact this
  have hX0 : MvPowerSeries.coeff k 0 (MvPowerSeries.X idx : PS k) = 0 := by
    rw [MvPowerSeries.coeff_X, if_neg (single_one_ne_zero idx).symm]
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    have hdecomp : A ^ (n + 1) - (MvPowerSeries.X idx) ^ (n + 1) =
        (A ^ n - (MvPowerSeries.X idx) ^ n) * A +
          (MvPowerSeries.X idx) ^ n * (A - MvPowerSeries.X idx) := by ring
    rw [hdecomp, map_add]
    have h1 : MvPowerSeries.coeff k d ((A ^ n - (MvPowerSeries.X idx) ^ n) * A) = 0 :=
      coeff_mul_eq_zero_of_lt (n := n + 1) (m := 1) (fun d' hd' => ih hd')
        (fun d' hd' => by
          have : d' = 0 := (expDeg_eq_zero_iff d').mp (by omega)
          subst this; exact hA0) (by omega)
    have h2 : MvPowerSeries.coeff k d ((MvPowerSeries.X idx) ^ n * (A - MvPowerSeries.X idx)) = 0 :=
      coeff_mul_eq_zero_of_lt (n := n) (m := 2) (fun d' hd' => coeff_pow_eq_zero_of_lt hX0 hd')
        hA (by omega)
    rw [h1, h2, add_zero]

/-- Leading term of `A^i * B^j` when `A = X 0 + O(2)` and `B = X 1 + O(2)`. -/
private lemma coeff_pow_mul_pow_eq_ite {A B : PS k}
    (hA : ∀ d, expDeg d < 2 → MvPowerSeries.coeff k d (A - MvPowerSeries.X 0) = 0)
    (hB : ∀ d, expDeg d < 2 → MvPowerSeries.coeff k d (B - MvPowerSeries.X 1) = 0)
    (i j : ℕ) {d : Fin 2 →₀ ℕ} (hd : expDeg d ≤ i + j) :
    MvPowerSeries.coeff k d (A ^ i * B ^ j) = if mkExp i j = d then 1 else 0 := by
  have hB0 : MvPowerSeries.coeff k 0 B = 0 := by
    have := hB 0 (by simp)
    rw [map_sub, MvPowerSeries.coeff_X, if_neg (single_one_ne_zero 1).symm, sub_zero] at this
    exact this
  have hX0 : MvPowerSeries.coeff k 0 (MvPowerSeries.X 0 : PS k) = 0 := by
    rw [MvPowerSeries.coeff_X, if_neg (single_one_ne_zero 0).symm]
  have hdiff : MvPowerSeries.coeff k d (A ^ i * B ^ j - (MvPowerSeries.X 0) ^ i * (MvPowerSeries.X 1) ^ j) = 0 := by
    have hdec : A ^ i * B ^ j - (MvPowerSeries.X 0) ^ i * (MvPowerSeries.X 1) ^ j =
        (A ^ i - (MvPowerSeries.X 0) ^ i) * B ^ j +
          (MvPowerSeries.X 0) ^ i * (B ^ j - (MvPowerSeries.X 1) ^ j) := by ring
    rw [hdec, map_add]
    have h1 : MvPowerSeries.coeff k d ((A ^ i - (MvPowerSeries.X 0) ^ i) * B ^ j) = 0 :=
      coeff_mul_eq_zero_of_lt (n := i + 1) (m := j)
        (fun d' hd' => coeff_pow_sub_X_pow_eq_zero hA i hd')
        (fun d' hd' => coeff_pow_eq_zero_of_lt hB0 hd') (by omega)
    have h2 : MvPowerSeries.coeff k d ((MvPowerSeries.X 0) ^ i * (B ^ j - (MvPowerSeries.X 1) ^ j)) = 0 :=
      coeff_mul_eq_zero_of_lt (n := i) (m := j + 1)
        (fun d' hd' => coeff_pow_eq_zero_of_lt hX0 hd')
        (fun d' hd' => coeff_pow_sub_X_pow_eq_zero hB j hd') (by omega)
    rw [h1, h2, add_zero]
  rw [map_sub, sub_eq_zero] at hdiff
  rw [hdiff]
  have hmon : ((MvPowerSeries.X 0 : PS k) ^ i) * ((MvPowerSeries.X 1 : PS k) ^ j) =
      MvPowerSeries.monomial k (mkExp i j) 1 := by
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
    rfl
  rw [hmon, MvPowerSeries.coeff_monomial]
  by_cases heq : d = mkExp i j <;> simp [heq, eq_comm]

/-- Key leading-degree preservation: if `f` has zero coefficients of degree `< expDeg d`,
then `coeff d (substHom f) = coeff d f`. -/
private lemma coeff_substHom_of_order_ge {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0)
    (hA : ∀ d, expDeg d < 2 → MvPowerSeries.coeff k d (A - MvPowerSeries.X 0) = 0)
    (hB : ∀ d, expDeg d < 2 → MvPowerSeries.coeff k d (B - MvPowerSeries.X 1) = 0)
    {f : PS k} {d : Fin 2 →₀ ℕ}
    (hf : ∀ d', expDeg d' < expDeg d → MvPowerSeries.coeff k d' f = 0) :
    MvPowerSeries.coeff k d (substHom hA0 hB0 f) = MvPowerSeries.coeff k d f := by
  change MvPowerSeries.coeff k d (substFun A B f) = _
  rw [coeff_substFun]
  rw [Finset.sum_eq_single (d 0)]
  · rw [Finset.sum_eq_single (d 1)]
    · rw [mkExp_eta d, coeff_pow_mul_pow_eq_ite hA hB (d 0) (d 1) (by simp [expDeg]),
        if_pos (mkExp_eta d), mul_one]
    · intro j hj hjd1
      by_cases hlt : d 0 + j < expDeg d
      · rw [hf (mkExp (d 0) j) (by simpa using hlt), zero_mul]
      · by_cases hgt : expDeg d < d 0 + j
        · rw [coeff_pow_mul_pow_eq_zero_of_lt hA0 hB0 hgt, mul_zero]
        · exfalso; exact hjd1 (by simp only [expDeg] at hlt hgt; omega)
    · intro h1; exact absurd (Finset.mem_range.mpr (by simp [expDeg]; omega)) h1
  · intro i hi hid0
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases hlt : i + j < expDeg d
    · rw [hf (mkExp i j) (by simpa using hlt), zero_mul]
    · by_cases hgt : expDeg d < i + j
      · rw [coeff_pow_mul_pow_eq_zero_of_lt hA0 hB0 hgt, mul_zero]
      · rw [coeff_pow_mul_pow_eq_ite hA hB i j (by omega)]
        have hne : mkExp i j ≠ d := fun h => hid0 (by simpa using DFunLike.congr_fun h 0)
        rw [if_neg hne, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (by simp [expDeg]; omega)) h0

/-- If `f` has zero coefficients of degree `≤ expDeg d`, then `coeff d (substHom f) = 0`. -/
private lemma coeff_substHom_eq_zero_of_order_gt {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0)
    {f : PS k} {d : Fin 2 →₀ ℕ}
    (hf : ∀ d', expDeg d' ≤ expDeg d → MvPowerSeries.coeff k d' f = 0) :
    MvPowerSeries.coeff k d (substHom hA0 hB0 f) = 0 := by
  change MvPowerSeries.coeff k d (substFun A B f) = 0
  rw [coeff_substFun]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hle : i + j ≤ expDeg d
  · rw [hf (mkExp i j) (by simpa using hle), zero_mul]
  · rw [coeff_pow_mul_pow_eq_zero_of_lt hA0 hB0 (by omega), mul_zero]

/-- If `f` and `g` agree on all degrees `≤ expDeg d`, then `substHom f` and `substHom g` agree at `d`. -/
private lemma coeff_substHom_congr {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0)
    {f g : PS k} {d : Fin 2 →₀ ℕ}
    (hfg : ∀ d', expDeg d' ≤ expDeg d → MvPowerSeries.coeff k d' f = MvPowerSeries.coeff k d' g) :
    MvPowerSeries.coeff k d (substHom hA0 hB0 f) = MvPowerSeries.coeff k d (substHom hA0 hB0 g) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine coeff_substHom_eq_zero_of_order_gt hA0 hB0 fun d' hd' => ?_
  rw [map_sub, hfg d' hd', sub_self]

/-- Bijectivity of `substHom` when `A = X 0 + O(2)` and `B = X 1 + O(2)`. -/
private lemma substHom_bijective {A B : PS k}
    (hA0 : MvPowerSeries.coeff k 0 A = 0) (hB0 : MvPowerSeries.coeff k 0 B = 0)
    (hA : ∀ d, expDeg d < 2 → MvPowerSeries.coeff k d (A - MvPowerSeries.X 0) = 0)
    (hB : ∀ d, expDeg d < 2 → MvPowerSeries.coeff k d (B - MvPowerSeries.X 1) = 0) :
    Function.Bijective (substHom hA0 hB0) := by
  classical
  constructor
  · -- Injectivity
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hne
    have hex : ∃ n : ℕ, ∃ d : Fin 2 →₀ ℕ, expDeg d = n ∧ MvPowerSeries.coeff k d f ≠ 0 := by
      have : ∃ d, MvPowerSeries.coeff k d f ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hne (by ext d; exact hall d)
      rcases this with ⟨d, hd⟩
      exact ⟨expDeg d, d, rfl, hd⟩
    let n := Nat.find hex
    obtain ⟨d, hdn, hdf⟩ := Nat.find_spec hex
    have hlow : ∀ d', expDeg d' < expDeg d → MvPowerSeries.coeff k d' f = 0 := by
      intro d' hd'
      by_contra hc
      have hmin := Nat.find_min hex (m := expDeg d') (by omega)
      exact hmin ⟨d', rfl, hc⟩
    have hEq := coeff_substHom_of_order_ge hA0 hB0 hA hB hlow
    rw [hf, map_zero] at hEq
    exact hdf hEq.symm
  · -- Surjectivity
    intro h
    let homComp : ℕ → PS k → PS k := fun m p d =>
      if expDeg d = m then MvPowerSeries.coeff k d p else 0
    let fTrunc : ℕ → PS k := Nat.rec
      (MvPowerSeries.C (Fin 2) k (MvPowerSeries.coeff k 0 h))
      (fun n prev => prev + homComp (n + 1) (h - substHom hA0 hB0 prev))
    have hfTrunc_zero : fTrunc 0 = MvPowerSeries.C (Fin 2) k (MvPowerSeries.coeff k 0 h) := rfl
    have hfTrunc_succ : ∀ n,
        fTrunc (n + 1) = fTrunc n + homComp (n + 1) (h - substHom hA0 hB0 (fTrunc n)) :=
      fun _ => rfl
    have happrox : ∀ n d, expDeg d ≤ n →
        MvPowerSeries.coeff k d (substHom hA0 hB0 (fTrunc n)) = MvPowerSeries.coeff k d h := by
      intro n
      induction n with
      | zero =>
        intro d hd
        have hd0 : d = 0 := (expDeg_eq_zero_iff d).mp (by omega)
        subst hd0
        rw [hfTrunc_zero, substHom_C, MvPowerSeries.coeff_C, if_pos rfl]
      | succ n ih =>
        intro d hd
        rw [hfTrunc_succ, map_add, map_add]
        set H := homComp (n + 1) (h - substHom hA0 hB0 (fTrunc n))
        have hH_low : ∀ d', expDeg d' < n + 1 → MvPowerSeries.coeff k d' H = 0 := by
          intro d' hd'
          change (if expDeg d' = n + 1 then _ else 0) = 0
          rw [if_neg (by omega)]
        by_cases hle : expDeg d ≤ n
        · rw [coeff_substHom_eq_zero_of_order_gt hA0 hB0 (fun d' hd' => hH_low d' (by omega)),
            add_zero, ih d hle]
        · have heq : expDeg d = n + 1 := by omega
          rw [coeff_substHom_of_order_ge hA0 hB0 hA hB (fun d' hd' => hH_low d' (by omega))]
          have hHd : MvPowerSeries.coeff k d H =
              MvPowerSeries.coeff k d h - MvPowerSeries.coeff k d (substHom hA0 hB0 (fTrunc n)) := by
            change (if expDeg d = n + 1 then MvPowerSeries.coeff k d (h - substHom hA0 hB0 (fTrunc n)) else 0) = _
            rw [if_pos heq, map_sub]
          rw [hHd]
          ring
    have hstab : ∀ n m d, n ≤ m → expDeg d ≤ n →
        MvPowerSeries.coeff k d (fTrunc m) = MvPowerSeries.coeff k d (fTrunc n) := by
      intro n m d hnm hd
      induction m with
      | zero =>
        have : n = 0 := by omega
        subst this; rfl
      | succ m ih =>
        by_cases hnm' : n ≤ m
        · rw [hfTrunc_succ, map_add]
          have h0 : MvPowerSeries.coeff k d (homComp (m + 1) (h - substHom hA0 hB0 (fTrunc m))) = 0 := by
            change (if expDeg d = m + 1 then _ else 0) = 0
            rw [if_neg (by omega)]
          rw [h0, add_zero, ih hnm']
        · have : n = m + 1 := by omega
          subst this; rfl
    let f : PS k := fun d => MvPowerSeries.coeff k d (fTrunc (expDeg d))
    refine ⟨f, ?_⟩
    ext d
    have hcongr : ∀ d', expDeg d' ≤ expDeg d →
        MvPowerSeries.coeff k d' f = MvPowerSeries.coeff k d' (fTrunc (expDeg d)) := fun d' hd' =>
      (hstab (expDeg d') (expDeg d) d' hd' le_rfl).symm
    rw [coeff_substHom_congr hA0 hB0 hcongr, happrox (expDeg d) d le_rfl]

end

end FATE_X_42_Helpers

/--
Let \(k\) be any field. Suppose that \(A = k[[x,y]]/(f)\) and \(B = k[[u,v]]/(g)\),
where \(f = xy\) and \(g = uv + \delta\) with \(\delta \in (u,v)^{3}\). Show that \(A\) and \(B\) are isomorphic.
-/
theorem nonEmpty_ringEquiv_of_sub_in_cube (k : Type) [Field k]
    (g : MvPowerSeries (Fin 2) k) (hg : g - .X 0 * .X 1 ∈ (Ideal.span {MvPowerSeries.X 0, .X 1}) ^ 3) :
    Nonempty (((MvPowerSeries (Fin 2) k) ⧸ Ideal.span {(.X 0 * .X 1 : (MvPowerSeries (Fin 2) k))}) ≃+*
    ((MvPowerSeries (Fin 2) k) ⧸ Ideal.span {g})) := by
  obtain ⟨A, B, hAB, hA, hB⟩ := exists_factor_xy g hg
  have hA0 : MvPowerSeries.coeff k 0 A = 0 := by
    have := hA 0 (by simp)
    rw [map_sub, MvPowerSeries.coeff_X, if_neg (single_one_ne_zero 0).symm, sub_zero] at this
    exact this
  have hB0 : MvPowerSeries.coeff k 0 B = 0 := by
    have := hB 0 (by simp)
    rw [map_sub, MvPowerSeries.coeff_X, if_neg (single_one_ne_zero 1).symm, sub_zero] at this
    exact this
  let σ : MvPowerSeries (Fin 2) k ≃+* MvPowerSeries (Fin 2) k :=
    RingEquiv.ofBijective (substHom hA0 hB0) (substHom_bijective hA0 hB0 hA hB)
  have hσ_mul : σ ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1) = g := by
    rw [map_mul]
    change substHom hA0 hB0 (MvPowerSeries.X 0) * substHom hA0 hB0 (MvPowerSeries.X 1) = g
    rw [substHom_X_zero hA0 hB0, substHom_X_one hA0 hB0, hAB]
  have hmap : Ideal.map σ.toRingHom
      (Ideal.span {((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1)}) =
      Ideal.span {g} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x => Ideal.span {x}) hσ_mul
  exact ⟨Ideal.quotientEquiv _ _ σ hmap.symm⟩
