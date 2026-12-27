import Mathlib

/-
Let $P$ be a function from the set $\mathbb{Q}$ of rational numbers to itself, and suppose that $P$ satisfies
$$(P(b-P(a))+a-P(b))(P(a+P(b-P(a)))-b)=0$$
for all rational numbers $a, b$. Prove that the set $\{P(a)+P(-a):a\in\mathbb{Q}\}$ is a finite set, and find the maximum possible number of elements in this set.

-/

private lemma PB024_key {P : ℚ → ℚ}
    (hP : ∀ a b : ℚ, (P (b - P a) + a - P b) * (P (a + P (b - P a)) - b) = 0) :
    ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y := by
  intro x y
  have h : (P y + x - P (y + P x)) * (P (x + P y) - (y + P x)) = 0 := by
    simpa using hP x (y + P x)
  rcases mul_eq_zero.mp h with h1 | h2
  · left; linarith
  · right; linarith

private lemma PB024_diag {P : ℚ → ℚ}
    (hkey : ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y) (x : ℚ) :
    P (x + P x) = x + P x := by
  rcases hkey x x with h | h <;> linarith

private lemma PB024_P_zero {P : ℚ → ℚ}
    (hkey : ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y) :
    P 0 = 0 := by
  set c := P 0
  have hPc : P c = c := by
    simpa [c] using PB024_diag hkey 0
  rcases hkey c 0 with h1 | h2
  · rw [zero_add, hPc] at h1
    linarith
  · have hP2c : P (2 * c) = c := by
      have : c + c = 2 * c := by ring
      rw [← this]
      simpa [c, hPc] using h2
    have hP3c : P (3 * c) = 3 * c := by
      have h3 := PB024_diag hkey (2 * c)
      rw [hP2c] at h3
      have : 2 * c + c = 3 * c := by ring
      rwa [this] at h3
    rcases hkey (2 * c) c with h3 | h4
    · rw [hP2c, hPc] at h3
      have : c + c = 2 * c := by ring
      rw [this, hP2c] at h3
      linarith
    · rw [hPc, hP2c] at h4
      have : 2 * c + c = 3 * c := by ring
      rw [this, hP3c] at h4
      linarith

private lemma PB024_eq_zero_of_P_eq_zero {P : ℚ → ℚ}
    (hkey : ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y) {u : ℚ}
    (hu : P u = 0) : u = 0 := by
  have h := PB024_diag hkey u
  rw [hu, add_zero, hu] at h
  linarith

private lemma PB024_inj {P : ℚ → ℚ}
    (hkey : ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y) :
    Function.Injective P := by
  intro x y hxy
  rcases hkey x y with h1 | h2
  · rw [hxy, PB024_diag hkey y] at h1
    linarith
  · rw [← hxy, PB024_diag hkey x] at h2
    linarith

private lemma PB024_fix_add {P : ℚ → ℚ}
    (hkey : ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y)
    {z w : ℚ} (hz : P z = z) (hw : P w = w) : P (z + w) = z + w := by
  rcases hkey z w with h1 | h2
  · rw [hz, hw, add_comm] at h1; linarith
  · rw [hz, hw] at h2; linarith

private lemma PB024_P_add_fix {P : ℚ → ℚ}
    (hkey : ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y)
    {z : ℚ} (hz : P z = z) (y : ℚ) : P (y + z) = P y + z := by
  have hw : P (y + P y) = y + P y := PB024_diag hkey y
  have hwz : P (y + P y + z) = y + P y + z := PB024_fix_add hkey hw hz
  rcases hkey y (y + z) with h1 | h2
  · have harg : y + z + P y = y + P y + z := by ring
    rw [harg, hwz] at h1
    linarith
  · have hrhs : P y + (y + z) = y + P y + z := by ring
    rw [hrhs, ← hwz] at h2
    have hinj := PB024_inj hkey h2
    linarith

private lemma PB024_f_sub_or {P : ℚ → ℚ}
    (hkey : ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y) (x y : ℚ) :
    (y - x + P (y - x)) = (y + P y) - (x + P x) ∨
    (x - y + P (x - y)) = (x + P x) - (y + P y) := by
  have h1 : P (y + P x) = P (y - x) + (x + P x) := by
    have harg : y + P x = (y - x) + (x + P x) := by ring
    rw [harg]
    exact PB024_P_add_fix hkey (PB024_diag hkey x) (y - x)
  have h2 : P (x + P y) = P (x - y) + (y + P y) := by
    have harg : x + P y = (x - y) + (y + P y) := by ring
    rw [harg]
    exact PB024_P_add_fix hkey (PB024_diag hkey y) (x - y)
  rcases hkey x y with hl | hr
  · left; rw [h1] at hl; linarith
  · right; rw [h2] at hr; linarith

private lemma PB024_g_unique_nonzero {P : ℚ → ℚ}
    (hkey : ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y) :
    ∀ a b : ℚ, P a + P (-a) ≠ 0 → P b + P (-b) ≠ 0 → P a + P (-a) = P b + P (-b) := by
  let f : ℚ → ℚ := fun x => x + P x
  let g : ℚ → ℚ := fun x => P x + P (-x)
  have hg_eq : ∀ x, g x = f x + f (-x) := fun x => by dsimp [f, g]; ring
  have hg_neg : ∀ x, g (-x) = g x := fun x => by dsimp [g]; ring
  have hf_add_or : ∀ u v : ℚ, f (u + v) = f u + f v ∨ f (u + v) = f u + f v - g u := by
    intro u v
    rcases PB024_f_sub_or hkey v (u + v) with hl | hr
    · left
      have : u + v - v = u := by ring
      rw [this] at hl
      dsimp [f] at *
      linarith
    · right
      have : v - (u + v) = -u := by ring
      rw [this] at hr
      have hgu := hg_eq u
      dsimp [f] at *
      linarith
  have hf_add : ∀ u v : ℚ, g u ≠ g v → f (u + v) = f u + f v := by
    intro u v huv
    rcases hf_add_or u v with h1 | h1
    · exact h1
    · rcases hf_add_or v u with h2 | h2
      · rw [add_comm v u] at h2; linarith
      · rw [add_comm v u] at h2
        exfalso; apply huv; linarith
  have hg_add : ∀ u v : ℚ, g u ≠ g v → g (u + v) = g u + g v := by
    intro u v huv
    have h1 := hf_add u v huv
    have h2 := hf_add (-u) (-v) (by rw [hg_neg, hg_neg]; exact huv)
    have hneg : -(u + v) = -u + -v := by ring
    rw [hg_eq (u + v), hneg, h1, h2, hg_eq u, hg_eq v]
    ring
  intro a b ha hb
  by_contra hab
  have h1 : g (a + b) = g a + g b := hg_add a b hab
  have hne : g (a + b) ≠ g (-b) := by
    rw [h1, hg_neg]
    intro heq
    apply ha
    linarith
  have h2 := hg_add (a + b) (-b) hne
  have hsum : a + b + -b = a := by ring
  rw [hsum, h1, hg_neg] at h2
  apply hb
  linarith

private lemma PB024_finite_bound {P : ℚ → ℚ}
    (hP : ∀ a b : ℚ, (P (b - P a) + a - P b) * (P (a + P (b - P a)) - b) = 0) :
    {P a + P (- a) | (a : ℚ)}.encard ≤ 2 := by
  have hkey := PB024_key hP
  have huniq := PB024_g_unique_nonzero hkey
  by_cases h : ∃ a₀ : ℚ, P a₀ + P (-a₀) ≠ 0
  · rcases h with ⟨a₀, ha₀⟩
    have hsub : {P a + P (-a) | (a : ℚ)} ⊆ ({0, P a₀ + P (-a₀)} : Set ℚ) := by
      rintro y ⟨a, rfl⟩
      by_cases ha : P a + P (-a) = 0
      · left; exact ha
      · right; exact huniq a a₀ ha ha₀
    calc {P a + P (-a) | (a : ℚ)}.encard
        ≤ ({0, P a₀ + P (-a₀)} : Set ℚ).encard := Set.encard_le_encard hsub
      _ ≤ 2 := by
        calc ({0, P a₀ + P (-a₀)} : Set ℚ).encard
            ≤ ({0} : Set ℚ).encard + ({P a₀ + P (-a₀)} : Set ℚ).encard := by
              rw [← Set.union_singleton, Set.union_comm]
              exact Set.encard_union_le _ _
          _ = 1 + 1 := by simp
          _ = 2 := by norm_num
  · push_neg at h
    have hsub : {P a + P (-a) | (a : ℚ)} ⊆ ({0} : Set ℚ) := by
      rintro y ⟨a, rfl⟩
      exact h a
    calc {P a + P (-a) | (a : ℚ)}.encard
        ≤ ({0} : Set ℚ).encard := Set.encard_le_encard hsub
      _ = 1 := by simp
      _ ≤ 2 := by norm_num

private lemma PB024_attained :
    ∃ P : ℚ → ℚ, (∀ a b : ℚ,
      (P (b - P a) + a - P b) * (P (a + P (b - P a)) - b) = 0) ∧
      {P a + P (- a) | (a : ℚ)}.encard = 2 := by
  let P : ℚ → ℚ := fun x => 2 * (⌊x⌋ : ℚ) - x
  refine ⟨P, ?_, ?_⟩
  · have hkey : ∀ x y : ℚ, P (y + P x) = P y + x ∨ P (x + P y) = P x + y := by
      intro x y
      have hstep : ∀ u v : ℚ, Int.fract u ≤ Int.fract v → P (v + P u) = P v + u := by
        intro u v huv
        have hfl : ⌊v + P u⌋ = ⌊v⌋ + ⌊u⌋ := by
          rw [Int.floor_eq_iff]
          have hu0 := Int.fract_nonneg u
          have hu1 := Int.fract_lt_one u
          have hv0 := Int.fract_nonneg v
          have hv1 := Int.fract_lt_one v
          have hfu : Int.fract u = u - ⌊u⌋ := rfl
          have hfv : Int.fract v = v - ⌊v⌋ := rfl
          push_cast
          dsimp [P]
          constructor <;> linarith
        dsimp [P]
        rw [hfl]
        push_cast
        ring
      rcases le_total (Int.fract x) (Int.fract y) with h | h
      · left; exact hstep x y h
      · right; exact hstep y x h
    intro a b
    rcases hkey a (b - P a) with h1 | h2
    · have h1' : P b = P (b - P a) + a := by simpa using h1
      rw [mul_eq_zero]; left; linarith
    · have h2' : P (a + P (b - P a)) = b := by
        have : P a + (b - P a) = b := by ring
        rwa [this] at h2
      rw [mul_eq_zero]; right; linarith
  · have hset : {P a + P (-a) | (a : ℚ)} = ({0, -2} : Set ℚ) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩
        by_cases ha : a = (⌊a⌋ : ℚ)
        · left
          have hneg : ⌊-a⌋ = -⌊a⌋ := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          dsimp [P]
          rw [hneg]
          push_cast
          ring
        · right
          have hle := Int.floor_le a
          have hlt := Int.lt_floor_add_one a
          have hlt' : (⌊a⌋ : ℚ) < a := lt_of_le_of_ne hle (Ne.symm ha)
          have hneg : ⌊-a⌋ = -⌊a⌋ - 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          dsimp [P]
          rw [hneg]
          push_cast
          ring
      · rintro (rfl | rfl)
        · refine ⟨0, ?_⟩
          dsimp [P]; norm_num
        · refine ⟨(1 : ℚ) / 2, ?_⟩
          have h1 : ⌊(1 : ℚ) / 2⌋ = 0 := by
            rw [Int.floor_eq_iff]; norm_num
          have h2 : ⌊-((1 : ℚ) / 2)⌋ = -1 := by
            rw [Int.floor_eq_iff]; norm_num
          dsimp [P]
          rw [h1, h2]
          norm_num
    rw [hset]
    rw [Set.encard_pair (by norm_num : (0 : ℚ) ≠ -2)]

theorem PBAdvanced024
    (IsGood : (ℚ → ℚ) → Prop)
    (IsGood_def : ∀ P, IsGood P ↔ ∀ a b,
      (P (b - P a) + a - P b) * (P (a + P (b - P a)) - b) = 0) :
    (∀ P, IsGood P → {P a + P (- a) | (a : ℚ)}.encard < ⊤) ∧
      IsGreatest {{P a + P (-a) | (a : ℚ)}.encard | (P : ℚ → ℚ) (_ : IsGood P)} 2 := by
  constructor
  · intro P hP
    have hle := PB024_finite_bound ((IsGood_def P).mp hP)
    exact lt_of_le_of_lt hle (by decide)
  · constructor
    · rcases PB024_attained with ⟨P, hP, hcard⟩
      exact ⟨P, (IsGood_def P).mpr hP, hcard⟩
    · rintro c ⟨P, hP, rfl⟩
      exact PB024_finite_bound ((IsGood_def P).mp hP)
