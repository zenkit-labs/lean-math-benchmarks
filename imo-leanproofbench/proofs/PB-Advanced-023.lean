import Mathlib

/-
On a table of size $3002\times3001$, a stone is placed on the leftmost cell of the first row. James and Peter play a game on this table. Peter selects $3000$ cells, under the rule that he must choose one from each row except the first and last rows (i.e., the $1$st and $3002$th row), and there must be at most one selected cell in each column. James knows this rule too, but he doesn't know which cells Peter selected. The goal of James is to move the stone to the last row, avoiding the cells selected by Peter. The stone can only move to adjacent cells on the table. If the stone enters a cell selected by Peter, James receives a penalty of 1 point, and the stone returns to its initial position (i.e., the leftmost cell). Find the smallest positive integer $n$ such that there exists a method for James to achieve his goal before receiving a penalty of $n$ points.

Answer: 3
-/
open Classical

-- Game Constants
def R_rows : ℕ := 3002
def C_cols : ℕ := 3001
abbrev Cell : Type := ℕ × ℕ

-- Location definitions
/-- A cell is on the table if its indices are within [1, R_rows] x [1, C_cols]. -/
def IsOnTable (c : Cell) : Prop :=
  c.fst > 0 ∧ c.fst ≤ R_rows ∧ c.snd > 0 ∧ c.snd ≤ C_cols

def start_cell : Cell := (1, 1)
/-- The goal is to reach any cell in the last row. -/
def target_row : Set Cell := { (r, c) | r = R_rows ∧ IsOnTable (r, c) }

-- Adjacency: orthogonal movement within bounds
/-- A move from c₁ to c₂ is adjacent if they are orthogoanlly next to each other and c₂ is on the table. -/
def IsAdjacentMove (c₁ c₂ : Cell) : Prop :=
  IsOnTable c₂ ∧
  (abs ((c₁.fst : ℤ) - (c₂.fst : ℤ)) + abs ((c₁.snd : ℤ) - (c₂.snd : ℤ)) = 1)

-- Peter's Constraints
/-- The set of rows Peter must choose one blocking cell from: {2, 3, ..., R_rows - 1}. -/
def PeterRows : Set ℕ := {r : ℕ | 2 ≤ r ∧ r ≤ R_rows - 1}
/-- The set of valid columns. -/
def Columns : Set ℕ := {c : ℕ | 1 ≤ c ∧ c ≤ C_cols}

/-- A set of selected cells S that satisfies Peter's rules: one cell per row \{2, ..., R-1\}, at most one cell per column {1, ..., C}. -/
def IsPeterSelection (S : Set Cell) : Prop :=
  -- 1. Cells are valid and within Peter's designated rows/columns
  (∀ (r c : ℕ), (r, c) ∈ S → r ∈ PeterRows ∧ c ∈ Columns) ∧
  -- 2. Exactly one selected cell per Peter row
  (∀ r ∈ PeterRows, ∃! c : ℕ, (r, c) ∈ S) ∧
  -- 3. At most one selected cell per column (injectivity)
  (∀ (r₁ c₁ r₂ c₂ : ℕ), (r₁, c₁) ∈ S → (r₂, c₂) ∈ S → c₁ = c₂ → r₁ = r₂)

def PeterSelections : Set (Set Cell) := {S : Set Cell | IsPeterSelection S}

/--
A valid path is a list of cells that starts at the start cell,
finishes at the target row, and consists of adjacent, on-table moves. -/
def IsValidPath (P : List Cell) : Prop :=
  P.head? = some start_cell ∧
  (∃ c ∈ target_row, P.getLast? = some c) ∧
  (∀ c : Cell, c ∈ P → IsOnTable c) ∧
  P.Chain' IsAdjacentMove

/-- A path is winning against a selection S if it is valid, avoids S entirely, and ends on the target row. -/
noncomputable
def pathFirstHit (P : List Cell) (S : Set Cell) : Option (Fin P.length) :=
  P.findFinIdx? (fun c ↦ c ∈ S)

def PathIsWinning (P : List Cell) (S : Set Cell) : Prop :=
  IsValidPath P ∧
  (∀ c : Cell, c ∈ P → c ∉ S)

/--
James' strategy is a finite tree of choosing paths.
Every time James tries a path, this path either succeeds, or James gets an information about
at which step it failed. This equals to the maximum possible penalty a strategy can get.
-/
inductive JamesStrategy
| giveUp
| tryPath (P : List Cell) (hP : IsValidPath P)
  (next : (i : ℕ) → i < P.length → JamesStrategy)

/-- The maximal number of steps a strategy can take -/
noncomputable
def JamesStrategy.depth : JamesStrategy → ℕ
| giveUp => 0
| tryPath P _ next => sSup { (next i.val i.isLt).depth | (i : Fin P.length) } + 1

def JamesStrategy.winsOn (S : Set Cell) : JamesStrategy → Prop
| giveUp => False
| tryPath P _ next =>
  match pathFirstHit P S with
  | some i => (next i.val i.isLt).winsOn S
  | none => True

/-- A given strategy always wins regardless of Peter's selection of cells. -/
def JamesStrategy.wins (strategy : JamesStrategy) : Prop :=
  ∀ S ∈ PeterSelections, strategy.winsOn S

/-- The property that there exists a strategy of length n that guarantees a win before n penalties. -/
def HasWinningStrategyBeforeNPenalties (n : ℕ) : Prop :=
  n > 0 ∧
  ∃ strategy : JamesStrategy, strategy.wins ∧ strategy.depth ≤ n

/-- The smallest positive integer n such that there exists a method for James to achieve his goal before receiving a penalty of n points. -/
noncomputable
def SmallestWinningPenaltyBound : ℕ :=
  sInf {n : ℕ | HasWinningStrategyBeforeNPenalties n}

namespace PBAdvanced023Proof

-- Basic helpers on PeterSelections
private lemma peter_row_safe {S : Set Cell} (hS : S ∈ PeterSelections) {r c : ℕ}
    (hr : r = 1 ∨ r = R_rows) : (r, c) ∉ S := by
  intro hmem
  have h := hS.1 r c hmem
  rcases hr with rfl | rfl <;>
  · simp only [PeterRows, R_rows, Set.mem_setOf_eq] at h
    omega

private lemma peter_same_row_safe {S : Set Cell} (hS : S ∈ PeterSelections) {r c₁ c₂ : ℕ}
    (h1 : (r, c₁) ∈ S) (hne : c₂ ≠ c₁) : (r, c₂) ∉ S := by
  intro h2
  have hr : r ∈ PeterRows := (hS.1 r c₁ h1).1
  obtain ⟨c, _, hc_uniq⟩ := hS.2.1 r hr
  have e1 := hc_uniq c₁ h1
  have e2 := hc_uniq c₂ h2
  omega

private lemma peter_same_col_safe {S : Set Cell} (hS : S ∈ PeterSelections) {r₁ r₂ c : ℕ}
    (h1 : (r₁, c) ∈ S) (hne : r₂ ≠ r₁) : (r₂, c) ∉ S := by
  intro h2
  exact hne (hS.2.2 r₂ c r₁ c h2 h1 rfl)

private lemma exists_peter_with_two {c₁ c₂ : ℕ}
    (hc₁ : 1 ≤ c₁ ∧ c₁ ≤ C_cols) (hc₂ : 1 ≤ c₂ ∧ c₂ ≤ C_cols) (hne : c₁ ≠ c₂) :
    ∃ S ∈ PeterSelections, (2, c₁) ∈ S ∧ (3, c₂) ∈ S := by
  have hC : C_cols = 3001 := rfl
  let a₁ : Fin 3001 := ⟨c₁ - 1, by omega⟩
  let a₂ : Fin 3001 := ⟨c₂ - 1, by omega⟩
  have ha_ne : a₁ ≠ a₂ := by
    intro h
    have := congrArg Fin.val h
    dsimp [a₁, a₂] at this
    omega
  let σ₁ : Equiv.Perm (Fin 3001) := Equiv.swap (0 : Fin 3001) a₁
  let σ₂ : Equiv.Perm (Fin 3001) := Equiv.swap (σ₁ (1 : Fin 3001)) a₂
  let σ : Equiv.Perm (Fin 3001) := σ₁.trans σ₂
  have hσ0 : σ (0 : Fin 3001) = a₁ := by
    dsimp [σ, σ₁, σ₂]
    rw [Equiv.swap_apply_left]
    have h1 : a₁ ≠ σ₁ (1 : Fin 3001) := by
      intro h
      have h01 : (0 : Fin 3001) = (1 : Fin 3001) := by
        apply σ₁.injective
        rw [← h]
        exact Equiv.swap_apply_left _ _
      exact absurd h01 (by decide)
    exact Equiv.swap_apply_of_ne_of_ne h1 ha_ne
  have hσ1 : σ (1 : Fin 3001) = a₂ := by
    dsimp [σ, σ₂]
    exact Equiv.swap_apply_left _ _
  let S : Set Cell :=
    { p | ∃ (h : 2 ≤ p.1 ∧ p.1 ≤ 3001), p.2 = (σ ⟨p.1 - 2, by omega⟩).val + 1 }
  refine ⟨S, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro r c ⟨hr, hc⟩
      simp only [PeterRows, Columns, R_rows, C_cols, Set.mem_setOf_eq] at hr hc ⊢
      have hlt := (σ ⟨r - 2, by omega⟩).isLt
      omega
    · intro r hr
      simp only [PeterRows, R_rows, Set.mem_setOf_eq] at hr
      refine ⟨(σ ⟨r - 2, by omega⟩).val + 1, ⟨by omega, rfl⟩, ?_⟩
      rintro c ⟨_, hc⟩
      exact hc
    · rintro r₁ c₁' r₂ c₂' ⟨hr₁, hc₁'⟩ ⟨hr₂, hc₂'⟩ hceq
      dsimp only at hc₁' hc₂'
      have hval : (σ ⟨r₁ - 2, by omega⟩).val = (σ ⟨r₂ - 2, by omega⟩).val := by omega
      have hfin : (⟨r₁ - 2, by omega⟩ : Fin 3001) = ⟨r₂ - 2, by omega⟩ :=
        σ.injective (Fin.ext hval)
      have := congrArg Fin.val hfin
      dsimp at this
      omega
  · refine ⟨by omega, ?_⟩
    change c₁ = (σ (0 : Fin 3001)).val + 1
    rw [hσ0]
    dsimp [a₁]
    omega
  · refine ⟨by omega, ?_⟩
    change c₂ = (σ (1 : Fin 3001)).val + 1
    rw [hσ1]
    dsimp [a₂]
    omega

private lemma exists_peter_with_one {c₁ : ℕ} (hc₁ : 1 ≤ c₁ ∧ c₁ ≤ C_cols) :
    ∃ S ∈ PeterSelections, (2, c₁) ∈ S := by
  have hC : C_cols = 3001 := rfl
  let c₂ := if c₁ = 1 then 2 else 1
  have hc₂ : 1 ≤ c₂ ∧ c₂ ≤ C_cols := by dsimp [c₂]; split_ifs <;> omega
  have hne : c₁ ≠ c₂ := by dsimp [c₂]; split_ifs <;> omega
  obtain ⟨S, hS, h1, _⟩ := exists_peter_with_two hc₁ hc₂ hne
  exact ⟨S, hS, h1⟩

-- Helper lemmas on List.Chain' and pathFirstHit
private lemma chain'_getElem {α : Type} {R : α → α → Prop} {l : List α} (h : l.IsChain R)
    (i : ℕ) (hi : i + 1 < l.length) : R l[i] l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b u =>
      rw [List.isChain_cons_cons] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private lemma pathFirstHit_none_iff {P : List Cell} {S : Set Cell} :
    pathFirstHit P S = none ↔ ∀ c ∈ P, c ∉ S := by
  unfold pathFirstHit
  rw [List.findFinIdx?_eq_none_iff]
  simp

private lemma pathFirstHit_some_iff {P : List Cell} {S : Set Cell} {i : Fin P.length} :
    pathFirstHit P S = some i ↔
      P[i.val] ∈ S ∧ ∀ j : ℕ, (hj : j < i.val) → P[j]'(by omega) ∉ S := by
  unfold pathFirstHit
  rw [List.findFinIdx?_eq_some_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hlt⟩
    exact ⟨hi, fun j hj => hlt ⟨j, by omega⟩ hj⟩
  · rintro ⟨hi, hlt⟩
    exact ⟨hi, fun j hj => hlt j.val hj⟩

private lemma depth_le_succ_of_forall {P : List Cell} (hP : IsValidPath P)
    (next : (i : ℕ) → i < P.length → JamesStrategy) (k : ℕ)
    (h : ∀ i (hi : i < P.length), (next i hi).depth ≤ k) :
    (JamesStrategy.tryPath P hP next).depth ≤ k + 1 := by
  simp only [JamesStrategy.depth]
  have hne : P ≠ [] := by
    intro hemp
    have := hP.1
    simp [hemp] at this
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hle : sSup { (next i.val i.isLt).depth | (i : Fin P.length) } ≤ k := by
    apply csSup_le
    · exact ⟨(next 0 hpos).depth, ⟨⟨0, hpos⟩, rfl⟩⟩
    · rintro _ ⟨i, rfl⟩
      exact h i.val i.isLt
  omega

private lemma depth_next_lt {P : List Cell} {hP : IsValidPath P}
    {next : (i : ℕ) → i < P.length → JamesStrategy} {n : ℕ}
    (hd : (JamesStrategy.tryPath P hP next).depth ≤ n)
    (i : ℕ) (hi : i < P.length) :
    (next i hi).depth + 1 ≤ n := by
  simp only [JamesStrategy.depth] at hd
  have hbdd : BddAbove { (next j.val j.isLt).depth | (j : Fin P.length) } :=
    (Set.finite_range _).bddAbove
  have hle : (next i hi).depth ≤ sSup { (next j.val j.isLt).depth | (j : Fin P.length) } :=
    le_csSup hbdd ⟨⟨i, hi⟩, rfl⟩
  omega

private lemma nat_abs_add_eq_one {a b c d : ℕ}
    (h : abs ((a : ℤ) - (b : ℤ)) + abs ((c : ℤ) - (d : ℤ)) = 1) :
    ((a = b + 1 ∨ b = a + 1) ∧ c = d) ∨ (a = b ∧ (c = d + 1 ∨ d = c + 1)) := by
  rcases abs_cases ((a : ℤ) - (b : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases ((c : ℤ) - (d : ℤ)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

private lemma abs_sub_add_eq_one_horiz {r c₁ c₂ : ℕ} (h : c₂ = c₁ + 1 ∨ c₁ = c₂ + 1) :
    abs ((r : ℤ) - (r : ℤ)) + abs ((c₁ : ℤ) - (c₂ : ℤ)) = 1 := by
  rcases h with rfl | rfl <;> (push_cast; ring_nf; norm_num)

private lemma abs_sub_add_eq_one_vert {r₁ r₂ c : ℕ} (h : r₂ = r₁ + 1 ∨ r₁ = r₂ + 1) :
    abs ((r₁ : ℤ) - (r₂ : ℤ)) + abs ((c : ℤ) - (c : ℤ)) = 1 := by
  rcases h with rfl | rfl <;> (push_cast; ring_nf; norm_num)

private lemma exists_first_row_ge {P : List Cell} (hP : IsValidPath P) (r₀ : ℕ)
    (hr₀_gt : 1 < r₀) (hr₀_le : r₀ ≤ R_rows) :
    ∃ (i : ℕ) (hi : i < P.length),
      0 < i ∧ P[i].1 = r₀ ∧ P[i - 1]'(by omega) = (r₀ - 1, P[i].2) ∧
      ∀ j : ℕ, (hj : j < i) → (P[j]'(by omega)).1 < r₀ := by
  have hne : P ≠ [] := by
    intro hemp; have := hP.1; simp [hemp] at this
  have h0 : P[0]'(List.length_pos_iff.mpr hne) = (1, 1) := by
    have h := hP.1
    rw [List.head?_eq_some_iff] at h
    rcases h with ⟨t, rfl⟩
    rfl
  obtain ⟨c_end, hc_end_target, hc_end_last⟩ := hP.2.1
  have hex : ∃ i : ℕ, ∃ hi : i < P.length, r₀ ≤ P[i].1 := by
    have hpos : 0 < P.length := List.length_pos_iff.mpr hne
    refine ⟨P.length - 1, by omega, ?_⟩
    have hlast : P[P.length - 1]'(by omega) = c_end := by
      have := List.getLast?_eq_some_getLast hne
      rw [hc_end_last] at this
      have heq := Option.some.inj this
      rw [← List.getLast_eq_getElem hne, heq]
    rw [hlast]
    have hr : c_end.1 = R_rows := hc_end_target.1
    omega
  set i := Nat.find hex with hi_def
  obtain ⟨hi, hge⟩ := Nat.find_spec hex
  change i < P.length at hi
  change r₀ ≤ (P[i]'hi).1 at hge
  have hi_pos : 0 < i := by
    by_contra hiz
    have hi0 : i = 0 := by omega
    have hge0 : r₀ ≤ (P[0]'(by omega)).1 := by
      simpa [hi0] using hge
    rw [h0] at hge0
    dsimp at hge0
    omega
  have hlt : ∀ j : ℕ, (hj : j < i) → (P[j]'(by omega)).1 < r₀ := by
    intro j hj
    by_contra hnot
    exact Nat.find_min hex hj ⟨by omega, by omega⟩
  have hprev_lt : (P[i - 1]'(by omega)).1 < r₀ := hlt (i - 1) (by omega)
  have hadj : IsAdjacentMove (P[i - 1]'(by omega)) (P[i]'hi) := by
    have h := chain'_getElem hP.2.2.2 (i - 1) (by omega)
    have heq : i - 1 + 1 = i := by omega
    simpa [heq] using h
  have hdist := nat_abs_add_eq_one hadj.2
  have hrow : P[i].1 = r₀ := by rcases hdist with ⟨h1 | h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hprev_row : (P[i - 1]'(by omega)).1 = r₀ - 1 := by
    rcases hdist with ⟨h1 | h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hprev_col : (P[i - 1]'(by omega)).2 = P[i].2 := by
    rcases hdist with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  refine ⟨i, hi, hi_pos, hrow, ?_, hlt⟩
  ext <;> assumption

-- Lower bound: no winning strategy of depth ≤ 2
private lemma not_hasWinning_two : ¬ HasWinningStrategyBeforeNPenalties 2 := by
  rintro ⟨_, strat, hwins, hdepth⟩
  cases strat with
  | giveUp =>
    obtain ⟨S, hS, _⟩ := exists_peter_with_one (c₁ := 1) (by simp [C_cols])
    exact hwins S hS
  | tryPath P₁ hP₁ next₁ =>
    obtain ⟨i₁, hi₁, _, hr₁, _, hprev₁⟩ := exists_first_row_ge hP₁ 2 (by omega) (by simp [R_rows])
    let c₁ := (P₁[i₁]'hi₁).2
    have hc₁_on : IsOnTable (P₁[i₁]'hi₁) := hP₁.2.2.1 _ (List.getElem_mem hi₁)
    have hc₁_bounds : 1 ≤ c₁ ∧ c₁ ≤ C_cols := ⟨hc₁_on.2.2.1, hc₁_on.2.2.2⟩
    have hP₁_eq : P₁[i₁]'hi₁ = (2, c₁) := Prod.ext hr₁ rfl
    have hhit₁ : ∀ S ∈ PeterSelections, (2, c₁) ∈ S → pathFirstHit P₁ S = some ⟨i₁, hi₁⟩ := by
      intro S hS hmem
      rw [pathFirstHit_some_iff]
      refine ⟨by rwa [hP₁_eq], fun j hj => ?_⟩
      have hrow_lt := hprev₁ j hj
      have hon := hP₁.2.2.1 _ (List.getElem_mem (by omega : j < P₁.length))
      have hrow1 : (P₁[j]'(by omega)).1 = 1 := by
        have := hon.1; omega
      have hp : P₁[j]'(by omega) = (1, (P₁[j]'(by omega)).2) := Prod.ext hrow1 rfl
      rw [hp]
      exact peter_row_safe hS (Or.inl rfl)
    have hdepth₁ : (next₁ i₁ hi₁).depth ≤ 1 := by
      have := depth_next_lt hdepth i₁ hi₁
      omega
    have hwins₁ : ∀ S ∈ PeterSelections, (2, c₁) ∈ S → (next₁ i₁ hi₁).winsOn S := by
      intro S hS hmem
      have hw := hwins S hS
      simp only [JamesStrategy.winsOn, hhit₁ S hS hmem] at hw
      exact hw
    cases hnext : next₁ i₁ hi₁ with
    | giveUp =>
      obtain ⟨S, hS, hmem⟩ := exists_peter_with_one hc₁_bounds
      have hw := hwins₁ S hS hmem
      rw [hnext] at hw
      exact hw
    | tryPath P₂ hP₂ next₂ =>
      have hnext₂_giveUp : ∀ j (hj : j < P₂.length), next₂ j hj = .giveUp := by
        intro j hj
        rw [hnext] at hdepth₁
        have hd0 : (next₂ j hj).depth = 0 := by
          have := depth_next_lt hdepth₁ j hj
          omega
        cases h2 : next₂ j hj with
        | giveUp => rfl
        | tryPath _ _ _ =>
          rw [h2] at hd0
          simp [JamesStrategy.depth] at hd0
      have hP₂_avoids : ∀ S ∈ PeterSelections, (2, c₁) ∈ S → ∀ c ∈ P₂, c ∉ S := by
        intro S hS hmem
        have hw := hwins₁ S hS hmem
        rw [hnext] at hw
        simp only [JamesStrategy.winsOn] at hw
        cases hhit : pathFirstHit P₂ S with
        | none => exact pathFirstHit_none_iff.mp hhit
        | some j =>
          rw [hhit] at hw
          dsimp only at hw
          rw [hnext₂_giveUp j.val j.isLt] at hw
          exact False.elim hw
      by_cases hmem2 : (2, c₁) ∈ P₂
      · obtain ⟨S, hS, hmem⟩ := exists_peter_with_one hc₁_bounds
        exact hP₂_avoids S hS hmem (2, c₁) hmem2 hmem
      · obtain ⟨i₂, hi₂, _, hr₂, hprev_eq, _⟩ :=
          exists_first_row_ge hP₂ 3 (by omega) (by simp [R_rows])
        let c₂ := (P₂[i₂]'hi₂).2
        have hc₂_on : IsOnTable (P₂[i₂]'hi₂) := hP₂.2.2.1 _ (List.getElem_mem hi₂)
        have hc₂_bounds : 1 ≤ c₂ ∧ c₂ ≤ C_cols := ⟨hc₂_on.2.2.1, hc₂_on.2.2.2⟩
        have hc_ne : c₁ ≠ c₂ := by
          intro heq
          apply hmem2
          have hmem_prev : P₂[i₂ - 1]'(by omega) ∈ P₂ := List.getElem_mem (by omega)
          change c₁ = (P₂[i₂]'hi₂).2 at heq
          rw [hprev_eq, show 3 - 1 = 2 by rfl, ← heq] at hmem_prev
          exact hmem_prev
        obtain ⟨S, hS, h2c1, h3c2⟩ := exists_peter_with_two hc₁_bounds hc₂_bounds hc_ne
        have h3_in : (3, c₂) ∈ P₂ := by
          have := List.getElem_mem hi₂
          rwa [show P₂[i₂]'hi₂ = (3, c₂) from Prod.ext hr₂ rfl] at this
        exact hP₂_avoids S hS h2c1 (3, c₂) h3_in h3c2

private lemma not_hasWinning_one : ¬ HasWinningStrategyBeforeNPenalties 1 := by
  rintro ⟨_, strat, hwins, hdepth⟩
  exact not_hasWinning_two ⟨by omega, strat, hwins, by omega⟩

-- Path segment combinators for the upper bound
private def joinPaths (P Q : List Cell) : List Cell := P ++ Q.tail

private lemma joinPaths_head? {P Q : List Cell} (hP : P ≠ []) :
    (joinPaths P Q).head? = P.head? := by
  cases P with
  | nil => contradiction
  | cons a t => simp [joinPaths]

private lemma joinPaths_getLast? {P Q : List Cell} (hQ : Q ≠ [])
    (hmatch : P.getLast? = Q.head?) :
    (joinPaths P Q).getLast? = Q.getLast? := by
  cases Q with
  | nil => contradiction
  | cons b u =>
    cases u with
    | nil =>
      simp only [joinPaths, List.tail_cons, List.append_nil, List.getLast?_singleton]
      simpa using hmatch
    | cons c v =>
      simp only [joinPaths, List.tail_cons, List.getLast?_append, List.getLast?_cons_cons]
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil c v)]
      rfl

private lemma mem_joinPaths {P Q : List Cell} (hmatch : P.getLast? = Q.head?) {x : Cell} :
    x ∈ joinPaths P Q ↔ x ∈ P ∨ x ∈ Q := by
  cases Q with
  | nil =>
    simp [joinPaths]
  | cons b u =>
    simp only [joinPaths, List.tail_cons, List.mem_append, List.mem_cons]
    have hb : b ∈ P := List.mem_of_getLast? hmatch
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl hb
      · exact Or.inr h

private lemma chain'_joinPaths {R : Cell → Cell → Prop} {P Q : List Cell}
    (hP : P.IsChain R) (hQ : Q.IsChain R) (hmatch : P.getLast? = Q.head?) :
    (joinPaths P Q).IsChain R := by
  induction P with
  | nil =>
    cases Q with
    | nil => simp [joinPaths]
    | cons b u => simp at hmatch
  | cons a t ih =>
    cases t with
    | nil =>
      cases Q with
      | nil => simp at hmatch
      | cons b u =>
        simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hmatch
        subst hmatch
        simpa [joinPaths] using hQ
    | cons a' t' =>
      rw [List.isChain_cons_cons] at hP
      have hmatch' : (a' :: t').getLast? = Q.head? := by simpa using hmatch
      have hrec := ih hP.2 hmatch'
      change (a :: a' :: (t' ++ Q.tail)).IsChain R
      rw [List.isChain_cons_cons]
      exact ⟨hP.1, hrec⟩

-- Monotone-row valid segment indexed by start and end cells
private structure MSeg (s e : Cell) where
  cells : List Cell
  head_eq : cells.head? = some s
  last_eq : cells.getLast? = some e
  onTable : ∀ c ∈ cells, IsOnTable c
  chain : cells.IsChain IsAdjacentMove
  mono : cells.IsChain (fun a b => a.1 ≤ b.1)

private lemma MSeg.ne_nil {s e : Cell} (a : MSeg s e) : a.cells ≠ [] := by
  intro h; have := a.head_eq; simp [h] at this

private def MSeg.join {s m e : Cell} (a : MSeg s m) (b : MSeg m e) : MSeg s e where
  cells := joinPaths a.cells b.cells
  head_eq := by rw [joinPaths_head? a.ne_nil, a.head_eq]
  last_eq := by rw [joinPaths_getLast? b.ne_nil (a.last_eq.trans b.head_eq.symm), b.last_eq]
  onTable := by
    intro c hc
    rw [mem_joinPaths (a.last_eq.trans b.head_eq.symm)] at hc
    rcases hc with h1 | h2
    · exact a.onTable c h1
    · exact b.onTable c h2
  chain := chain'_joinPaths a.chain b.chain (a.last_eq.trans b.head_eq.symm)
  mono := chain'_joinPaths a.mono b.mono (a.last_eq.trans b.head_eq.symm)

private lemma MSeg.mem_join {s m e : Cell} (a : MSeg s m) (b : MSeg m e) {p : Cell} :
    p ∈ (a.join b).cells ↔ p ∈ a.cells ∨ p ∈ b.cells :=
  mem_joinPaths (a.last_eq.trans b.head_eq.symm)

private def MSeg.castEnd {s e₁ e₂ : Cell} (a : MSeg s e₁) (h : e₁ = e₂) : MSeg s e₂ :=
  h ▸ a

private lemma MSeg.castEnd_cells {s e₁ e₂ : Cell} (a : MSeg s e₁) (h : e₁ = e₂) :
    (a.castEnd h).cells = a.cells := by
  subst h; rfl

private lemma chain'_row_mono_le {l : List Cell} (h : l.IsChain (fun a b => a.1 ≤ b.1))
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    (l[i]'(by omega)).1 ≤ (l[j]'hj).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    have hstep := chain'_getElem h (i + d) (by omega)
    have hprev := ih (by omega) (by omega)
    exact le_trans hprev hstep

private lemma chain'_of_getElem {α : Type} {R : α → α → Prop} {l : List α}
    (h : ∀ i (hi : i + 1 < l.length), R l[i] l[i + 1]) : l.IsChain R := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b u =>
      rw [List.isChain_cons_cons]
      exact ⟨h 0 (by simp), ih fun i hi => h (i + 1) (by simpa using hi)⟩

-- Key consequence of row-monotonicity: if `p` is in `a.cells` with row `< a[i].1`,
-- and `i` is the first hit in `S`, then `p ∉ S`.
private lemma not_mem_of_row_lt_firstHit {s e : Cell} (a : MSeg s e) {S : Set Cell}
    {i : Fin a.cells.length} (hhit : pathFirstHit a.cells S = some i)
    {p : Cell} (hp : p ∈ a.cells) (hrow : p.1 < a.cells[i.val].1) : p ∉ S := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hjlt : j < i.val := by
    by_contra hge
    have hle := chain'_row_mono_le a.mono (by omega : i.val ≤ j) hj
    omega
  exact (pathFirstHit_some_iff.mp hhit).2 j hjlt

-- Elementary horizontal and vertical MSegs
private def horizCells (r c₁ c₂ : ℕ) : List Cell :=
  if c₁ ≤ c₂ then
    List.ofFn (fun i : Fin (c₂ - c₁ + 1) => (r, c₁ + i.val))
  else
    List.ofFn (fun i : Fin (c₁ - c₂ + 1) => (r, c₁ - i.val))

private lemma horizCells_ne_nil (r c₁ c₂ : ℕ) : horizCells r c₁ c₂ ≠ [] := by
  unfold horizCells
  split_ifs <;> intro h <;> have := congrArg List.length h <;> simp at this

private lemma horizCells_head? (r c₁ c₂ : ℕ) : (horizCells r c₁ c₂).head? = some (r, c₁) := by
  rw [List.head?_eq_some_head (horizCells_ne_nil r c₁ c₂)]
  congr 1
  rw [List.head_eq_getElem]
  unfold horizCells
  split_ifs <;> simp

private lemma horizCells_getLast? (r c₁ c₂ : ℕ) : (horizCells r c₁ c₂).getLast? = some (r, c₂) := by
  rw [List.getLast?_eq_some_getLast (horizCells_ne_nil r c₁ c₂)]
  congr 1
  rw [List.getLast_eq_getElem]
  unfold horizCells
  split_ifs with h <;> simp only [List.length_ofFn, add_tsub_cancel_right, List.getElem_ofFn]
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega

private lemma mem_horizCells (r c₁ c₂ : ℕ) (p : Cell) :
    p ∈ horizCells r c₁ c₂ ↔ p.1 = r ∧ min c₁ c₂ ≤ p.2 ∧ p.2 ≤ max c₁ c₂ := by
  unfold horizCells
  split_ifs with h
  · rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; dsimp; omega
    · rintro ⟨hr, hmin, hmax⟩; refine ⟨⟨p.2 - c₁, by omega⟩, ?_⟩; ext <;> dsimp <;> omega
  · rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; dsimp; omega
    · rintro ⟨hr, hmin, hmax⟩; refine ⟨⟨c₁ - p.2, by omega⟩, ?_⟩; ext <;> dsimp <;> omega

private def horizMSeg (r c₁ c₂ : ℕ) (hr : 1 ≤ r ∧ r ≤ R_rows)
    (hc₁ : 1 ≤ c₁ ∧ c₁ ≤ C_cols) (hc₂ : 1 ≤ c₂ ∧ c₂ ≤ C_cols) : MSeg (r, c₁) (r, c₂) where
  cells := horizCells r c₁ c₂
  head_eq := horizCells_head? r c₁ c₂
  last_eq := horizCells_getLast? r c₁ c₂
  onTable := by
    intro p hp; rw [mem_horizCells] at hp
    exact ⟨by omega, by omega, by omega, by omega⟩
  chain := by
    apply chain'_of_getElem
    intro i hi
    unfold horizCells at hi ⊢
    split_ifs at hi ⊢ with h
    · simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, IsAdjacentMove, IsOnTable]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      exact abs_sub_add_eq_one_horiz (Or.inl (by omega))
    · simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, IsAdjacentMove, IsOnTable]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      exact abs_sub_add_eq_one_horiz (Or.inr (by omega))
  mono := by
    apply chain'_of_getElem
    intro i hi
    unfold horizCells at hi ⊢
    split_ifs at hi ⊢ <;>
    · simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      exact le_refl _

private def vertCells (r₁ r₂ c : ℕ) : List Cell :=
  List.ofFn (fun i : Fin (r₂ - r₁ + 1) => (r₁ + i.val, c))

private lemma vertCells_ne_nil (r₁ r₂ c : ℕ) : vertCells r₁ r₂ c ≠ [] := by
  unfold vertCells
  intro h; have := congrArg List.length h; simp at this

private lemma vertCells_head? (r₁ r₂ c : ℕ) : (vertCells r₁ r₂ c).head? = some (r₁, c) := by
  rw [List.head?_eq_some_head (vertCells_ne_nil r₁ r₂ c), List.head_eq_getElem]
  simp [vertCells]

private lemma vertCells_getLast? (r₁ r₂ c : ℕ) (hle : r₁ ≤ r₂) :
    (vertCells r₁ r₂ c).getLast? = some (r₂, c) := by
  rw [List.getLast?_eq_some_getLast (vertCells_ne_nil r₁ r₂ c), List.getLast_eq_getElem]
  simp only [vertCells, List.length_ofFn, add_tsub_cancel_right, List.getElem_ofFn]
  congr 1; ext <;> dsimp <;> omega

private lemma mem_vertCells {r₁ r₂ c : ℕ} (hle : r₁ ≤ r₂) (p : Cell) :
    p ∈ vertCells r₁ r₂ c ↔ r₁ ≤ p.1 ∧ p.1 ≤ r₂ ∧ p.2 = c := by
  unfold vertCells
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; dsimp; omega
  · rintro ⟨h1, h2, hc⟩; refine ⟨⟨p.1 - r₁, by omega⟩, ?_⟩; ext <;> dsimp <;> omega

private def vertMSeg (r₁ r₂ c : ℕ) (hr : 1 ≤ r₁ ∧ r₁ ≤ r₂ ∧ r₂ ≤ R_rows)
    (hc : 1 ≤ c ∧ c ≤ C_cols) : MSeg (r₁, c) (r₂, c) where
  cells := vertCells r₁ r₂ c
  head_eq := vertCells_head? r₁ r₂ c
  last_eq := vertCells_getLast? r₁ r₂ c hr.2.1
  onTable := by
    intro p hp; rw [mem_vertCells hr.2.1] at hp
    exact ⟨by omega, by omega, by omega, by omega⟩
  chain := by
    apply chain'_of_getElem
    intro i hi
    simp only [vertCells, List.length_ofFn] at hi
    simp only [vertCells, List.getElem_ofFn, IsAdjacentMove, IsOnTable]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    exact abs_sub_add_eq_one_vert (Or.inl (by omega))
  mono := by
    apply chain'_of_getElem
    intro i hi
    simp only [vertCells, List.length_ofFn] at hi
    simp only [vertCells, List.getElem_ofFn]
    omega

private lemma MSeg.isValid {c : ℕ} (hc : 1 ≤ c ∧ c ≤ C_cols) (a : MSeg start_cell (R_rows, c)) :
    IsValidPath a.cells :=
  ⟨a.head_eq, ⟨(R_rows, c), ⟨rfl, ⟨by simp [R_rows], le_refl _, hc.1, hc.2⟩⟩, a.last_eq⟩,
    a.onTable, a.chain⟩

private def singlePathStrat (P : List Cell) (hP : IsValidPath P) : JamesStrategy :=
  .tryPath P hP (fun _ _ => .giveUp)

private lemma singlePathStrat_depth (P : List Cell) (hP : IsValidPath P) :
    (singlePathStrat P hP).depth ≤ 1 :=
  depth_le_succ_of_forall hP _ 0 (fun _ _ => le_refl 0)

private lemma singlePathStrat_winsOn {P : List Cell} {hP : IsValidPath P} {S : Set Cell}
    (hsafe : ∀ c ∈ P, c ∉ S) :
    (singlePathStrat P hP).winsOn S := by
  simp only [singlePathStrat, JamesStrategy.winsOn, pathFirstHit_none_iff.mpr hsafe]

-- === PATH 1: Upper-Triangle Sweep P1 ===
private def rowStep1 (r : ℕ) (hr : 2 ≤ r ∧ r ≤ 3000) : MSeg (r, r) (r + 1, r + 1) :=
  ((horizMSeg r r 3001 (by simp [R_rows]; omega) (by simp [C_cols]; omega) (by simp [C_cols])).join
    (horizMSeg r 3001 (r + 1) (by simp [R_rows]; omega) (by simp [C_cols]) (by simp [C_cols]; omega))).join
    (vertMSeg r (r + 1) (r + 1) (by simp [R_rows]; omega) (by simp [C_cols]; omega))

private lemma mem_rowStep1 {r : ℕ} (hr : 2 ≤ r ∧ r ≤ 3000) {p : Cell} :
    p ∈ (rowStep1 r hr).cells ↔ (p.1 = r ∧ r ≤ p.2 ∧ p.2 ≤ 3001) ∨ p = (r + 1, r + 1) := by
  simp only [rowStep1, MSeg.mem_join, horizMSeg, vertMSeg, mem_horizCells,
    mem_vertCells (by omega : r ≤ r + 1)]
  constructor
  · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
    · left; omega
    · left; omega
    · by_cases h : p.1 = r
      · left; omega
      · right; ext <;> omega
  · rintro (⟨h1, h2, h3⟩ | rfl)
    · left; left; omega
    · right; dsimp; omega

private lemma exists_upperSweep (m : ℕ) (hm : m ≤ 2999) :
    ∃ s : MSeg start_cell (m + 2, m + 2), ∀ p : Cell,
      p ∈ s.cells ↔
        (p.1 = 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2) ∨
        (2 ≤ p.1 ∧ p.1 ≤ m + 1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 3001) ∨
        p = (m + 2, m + 2) := by
  induction m with
  | zero =>
    refine ⟨(horizMSeg 1 1 2 (by simp [R_rows]) (by simp [C_cols]) (by simp [C_cols])).join
      (vertMSeg 1 2 2 (by simp [R_rows]) (by simp [C_cols])), fun p => ?_⟩
    simp only [MSeg.mem_join, horizMSeg, vertMSeg, mem_horizCells,
      mem_vertCells (by omega : 1 ≤ 2)]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left; omega
      · by_cases h : p.1 = 1
        · left; omega
        · right; right; ext <;> omega
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, _, _⟩ | rfl)
      · left; omega
      · omega
      · right; dsimp; omega
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih (by omega)
    refine ⟨s.join (rowStep1 (m + 2) (by omega)), fun p => ?_⟩
    simp only [MSeg.mem_join, hs, mem_rowStep1]
    constructor
    · rintro ((h | h | rfl) | (h | h))
      · left; exact h
      · right; left; omega
      · right; left; dsimp; omega
      · right; left; omega
      · right; right; exact h
    · rintro (h | ⟨h1, h2, h3, h4⟩ | h)
      · left; left; exact h
      · by_cases heq : p.1 = m + 2
        · right; left; omega
        · left; right; left; omega
      · right; right; exact h

private lemma exists_path1 :
    ∃ s1 : MSeg start_cell (R_rows, 3001), ∀ p : Cell,
      p ∈ s1.cells ↔
        (p.1 = 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2) ∨
        (2 ≤ p.1 ∧ p.1 ≤ 3001 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 3001) ∨
        p = (R_rows, 3001) := by
  obtain ⟨s, hs⟩ := exists_upperSweep 2999 (le_refl _)
  refine ⟨s.join (vertMSeg 3001 R_rows 3001 (by simp [R_rows]) (by simp [C_cols])), fun p => ?_⟩
  simp only [MSeg.mem_join, hs, vertMSeg,
    mem_vertCells (by simp [R_rows] : 3001 ≤ R_rows)]
  constructor
  · rintro ((h | h | rfl) | ⟨h1, h2, h3⟩)
    · left; exact h
    · right; left; omega
    · right; left; dsimp; omega
    · by_cases heq : p.1 = 3001
      · right; left; omega
      · right; right; simp [R_rows] at h2 ⊢; ext <;> omega
  · rintro (h | ⟨h1, h2, h3, h4⟩ | rfl)
    · left; left; exact h
    · by_cases heq : p.1 = 3001
      · left; right; right; ext <;> omega
      · left; right; left; omega
    · right; simp [R_rows]

-- === RESPONSE FOR P1 HIT AT (r, c) WITH r ≥ 3: Diagonal Staircase ===
private def diagStair : (m : ℕ) → m ≤ 2999 → MSeg start_cell (m + 1, m + 1)
  | 0, _ =>
    horizMSeg 1 1 1 (by simp [R_rows]) (by simp [C_cols]) (by simp [C_cols])
  | m + 1, hm =>
    ((diagStair m (by omega)).join
      (horizMSeg (m + 1) (m + 1) (m + 2) (by simp [R_rows]; omega)
        (by simp [C_cols]; omega) (by simp [C_cols]; omega))).join
      (vertMSeg (m + 1) (m + 2) (m + 2) (by simp [R_rows]; omega) (by simp [C_cols]; omega))

private lemma mem_diagStair_safe (m : ℕ) (hm : m ≤ 2999) (p : Cell)
    (hp : p ∈ (diagStair m hm).cells) :
    p.1 = 1 ∨ (2 ≤ p.1 ∧ p.1 ≤ m + 1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 3001) := by
  induction m with
  | zero =>
    simp only [diagStair, horizMSeg, mem_horizCells] at hp
    left; exact hp.1
  | succ m ih =>
    simp only [diagStair, MSeg.mem_join, horizMSeg, vertMSeg, mem_horizCells,
      mem_vertCells (by omega : m + 1 ≤ m + 2)] at hp
    rcases hp with (h1 | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
    · rcases ih (by omega) h1 with h | h
      · left; exact h
      · right; omega
    · by_cases hm0 : m = 0
      · left; omega
      · right; omega
    · by_cases hr1 : p.1 = 1
      · left; exact hr1
      · right; omega

private def diagEscapeSegRaw (r : ℕ) (hr : 3 ≤ r ∧ r ≤ 3001) : MSeg start_cell (R_rows, r - 2) :=
  ((((diagStair (r - 2) (by omega)).castEnd (by ext <;> dsimp <;> omega)).join
    (vertMSeg (r - 1) r (r - 1) (by simp [R_rows]; omega) (by simp [C_cols]; omega))).join
    (horizMSeg r (r - 1) (r - 2) (by simp [R_rows]; omega)
      (by simp [C_cols]; omega) (by simp [C_cols]; omega))).join
    (vertMSeg r R_rows (r - 2) (by simp [R_rows]; omega) (by simp [C_cols]; omega))

private lemma exists_diagEscapeSeg (r : ℕ) (hr : 3 ≤ r ∧ r ≤ 3001) :
    ∃ s : MSeg start_cell (R_rows, r - 2), s = diagEscapeSegRaw r hr :=
  ⟨diagEscapeSegRaw r hr, rfl⟩

private noncomputable def diagEscapeSeg (r : ℕ) (hr : 3 ≤ r ∧ r ≤ 3001) :
    MSeg start_cell (R_rows, r - 2) :=
  (exists_diagEscapeSeg r hr).choose

private lemma diagEscapeSeg_eq (r : ℕ) (hr : 3 ≤ r ∧ r ≤ 3001) :
    diagEscapeSeg r hr = diagEscapeSegRaw r hr :=
  (exists_diagEscapeSeg r hr).choose_spec

private lemma diagEscape_wins (s1 : MSeg start_cell (R_rows, 3001))
    (hmem1 : ∀ p : Cell, p ∈ s1.cells ↔
      (p.1 = 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2) ∨
      (2 ≤ p.1 ∧ p.1 ≤ 3001 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 3001) ∨
      p = (R_rows, 3001))
    {S : Set Cell} (hS : S ∈ PeterSelections)
    {i : Fin s1.cells.length} (hhit : pathFirstHit s1.cells S = some i)
    {r c : ℕ} (hrc : s1.cells[i.val] = (r, c)) (hr3 : 3 ≤ r) :
    ∀ p ∈ (diagEscapeSeg r (by
      have hmem := (pathFirstHit_some_iff.mp hhit).1
      rw [hrc] at hmem
      have hpr := (hS.1 r c hmem).1
      simp only [PeterRows, R_rows, Set.mem_setOf_eq] at hpr
      omega)).cells, p ∉ S := by
  have hmemS : (r, c) ∈ S := by
    have h := (pathFirstHit_some_iff.mp hhit).1
    rwa [hrc] at h
  have hpr := hS.1 r c hmemS
  simp only [PeterRows, Columns, R_rows, C_cols, Set.mem_setOf_eq] at hpr
  have hrc_in : (r, c) ∈ s1.cells := by
    rw [← hrc]; exact List.getElem_mem i.isLt
  have hrc_tri : r ≤ c ∧ c ≤ 3001 := by
    rw [hmem1] at hrc_in
    simp only [R_rows] at hrc_in
    rcases hrc_in with h | h | h
    · omega
    · omega
    · have := congrArg Prod.fst h; dsimp at this; omega
  have habove_safe : ∀ k c', 2 ≤ k → k < r → k ≤ c' → c' ≤ 3001 → (k, c') ∉ S := by
    intro k c' hk2 hkr hkc hc'
    have hmemP : (k, c') ∈ s1.cells := by
      rw [hmem1]; right; left; omega
    exact not_mem_of_row_lt_firstHit s1 hhit hmemP (by rw [hrc]; exact hkr)
  have hdiag_mines : ∀ k, 2 ≤ k → k < r → (k, k - 1) ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk2 hkr
      have hkPR : k ∈ PeterRows := by simp only [PeterRows, R_rows, Set.mem_setOf_eq]; omega
      obtain ⟨ck, hckS, _⟩ := hS.2.1 k hkPR
      have hckCol := (hS.1 k ck hckS).2
      simp only [Columns, C_cols, Set.mem_setOf_eq] at hckCol
      have hck_lt : ck < k := by
        by_contra hge
        exact habove_safe k ck hk2 hkr (by omega) hckCol.2 hckS
      have hck_ge : k - 1 ≤ ck := by
        by_contra hlt
        have hk'2 : 2 ≤ ck + 1 := by omega
        have hk'lt : ck + 1 < k := by omega
        have hmine := ih (ck + 1) hk'lt hk'2 (by omega)
        have heq_sub : ck + 1 - 1 = ck := by omega
        rw [heq_sub] at hmine
        have := hS.2.2 k ck (ck + 1) ck hckS hmine rfl
        omega
      have hck_eq : ck = k - 1 := by omega
      rwa [hck_eq] at hckS
  have hmine_rm1 : (r - 1, r - 2) ∈ S := by
    have := hdiag_mines (r - 1) (by omega) (by omega)
    have heq : r - 1 - 1 = r - 2 := by omega
    rwa [heq] at this
  intro p hp
  rw [diagEscapeSeg_eq] at hp
  simp only [diagEscapeSegRaw, MSeg.mem_join, MSeg.castEnd_cells, horizMSeg, vertMSeg, mem_horizCells,
    mem_vertCells (by omega : r - 1 ≤ r),
    mem_vertCells (by simp [R_rows]; omega : r ≤ R_rows)] at hp
  rcases hp with ((hd | hv1) | hh) | hv2
  · rcases mem_diagStair_safe (r - 2) (by omega) p hd with h1 | h2
    · rw [show p = (1, p.2) from Prod.ext h1 rfl]
      exact peter_row_safe hS (Or.inl rfl)
    · rw [show p = (p.1, p.2) from rfl]
      exact habove_safe p.1 p.2 h2.1 (by omega) h2.2.2.1 h2.2.2.2
  · rcases hv1 with ⟨h1, h2, h3⟩
    by_cases hpr1 : p.1 = r - 1
    · rw [show p = (r - 1, r - 1) from Prod.ext hpr1 h3]
      exact habove_safe (r - 1) (r - 1) (by omega) (by omega) (le_refl _) (by omega)
    · rw [show p = (r, r - 1) from Prod.ext (by omega) h3]
      exact peter_same_row_safe hS hmemS (by omega)
  · rcases hh with ⟨h1, h2, h3⟩
    by_cases hpc : p.2 = r - 1
    · rw [show p = (r, r - 1) from Prod.ext h1 hpc]
      exact peter_same_row_safe hS hmemS (by omega)
    · rw [show p = (r, r - 2) from Prod.ext h1 (by omega)]
      exact peter_same_col_safe hS hmine_rm1 (by omega)
  · rcases hv2 with ⟨h1, h2, h3⟩
    rw [show p = (p.1, r - 2) from Prod.ext rfl h3]
    exact peter_same_col_safe hS hmine_rm1 (by omega)

-- === RESPONSE FOR P1 HIT AT (2, c) WITH 2 ≤ c ≤ 3000 ===
private def bypassSeg (c c' : ℕ) (hc : 1 ≤ c ∧ c ≤ C_cols) (hc' : 1 ≤ c' ∧ c' ≤ C_cols) :
    MSeg start_cell (R_rows, c) :=
  (((horizMSeg 1 1 c' (by simp [R_rows]) (by simp [C_cols]) hc').join
    (vertMSeg 1 3 c' (by simp [R_rows]) hc')).join
    (horizMSeg 3 c' c (by simp [R_rows]) hc' hc)).join
    (vertMSeg 3 R_rows c (by simp [R_rows]) hc)

private lemma bypass_safe_except {c c' : ℕ} (hc : 1 ≤ c ∧ c ≤ C_cols)
    (hc' : 1 ≤ c' ∧ c' ≤ C_cols) (hadj : c' = c - 1 ∨ c' = c + 1)
    {S : Set Cell} (hS : S ∈ PeterSelections) (h2c : (2, c) ∈ S)
    (h3c' : (3, c') ∉ S) :
    ∀ p ∈ (bypassSeg c c' hc hc').cells, p ∉ S := by
  have hne : c' ≠ c := by rcases hadj with rfl | rfl <;> omega
  intro p hp
  simp only [bypassSeg, MSeg.mem_join, horizMSeg, vertMSeg, mem_horizCells,
    mem_vertCells (by omega : 1 ≤ 3), mem_vertCells (by simp [R_rows] : 3 ≤ R_rows)] at hp
  rcases hp with ((h1 | h2) | h3) | h4
  · rw [show p = (1, p.2) from Prod.ext h1.1 rfl]
    exact peter_row_safe hS (Or.inl rfl)
  · rcases h2 with ⟨hr1, hr3, hcol⟩
    have : p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 := by omega
    rcases this with hr | hr | hr
    · rw [show p = (1, c') from Prod.ext hr hcol]; exact peter_row_safe hS (Or.inl rfl)
    · rw [show p = (2, c') from Prod.ext hr hcol]; exact peter_same_row_safe hS h2c hne
    · rw [show p = (3, c') from Prod.ext hr hcol]; exact h3c'
  · rcases h3 with ⟨hr3, hmin, hmax⟩
    have : p.2 = c' ∨ p.2 = c := by rcases hadj with rfl | rfl <;> omega
    rcases this with hcol | hcol
    · rw [show p = (3, c') from Prod.ext hr3 hcol]; exact h3c'
    · rw [show p = (3, c) from Prod.ext hr3 hcol]; exact peter_same_col_safe hS h2c (by omega)
  · rcases h4 with ⟨hr3, _, hcol⟩
    rw [show p = (p.1, c) from Prod.ext rfl hcol]
    exact peter_same_col_safe hS h2c (by omega)

private def row2MidStrat (c : ℕ) (hc : 2 ≤ c ∧ c ≤ 3000) : JamesStrategy :=
  let sL := bypassSeg c (c - 1) (by simp [C_cols]; omega) (by simp [C_cols]; omega)
  let sR := bypassSeg c (c + 1) (by simp [C_cols]; omega) (by simp [C_cols]; omega)
  .tryPath sL.cells (sL.isValid (by simp [C_cols]; omega))
    (fun _ _ => singlePathStrat sR.cells (sR.isValid (by simp [C_cols]; omega)))

private lemma row2MidStrat_depth (c : ℕ) (hc : 2 ≤ c ∧ c ≤ 3000) :
    (row2MidStrat c hc).depth ≤ 2 :=
  depth_le_succ_of_forall _ _ 1 (fun _ _ => singlePathStrat_depth _ _)

private lemma row2MidStrat_winsOn (c : ℕ) (hc : 2 ≤ c ∧ c ≤ 3000)
    {S : Set Cell} (hS : S ∈ PeterSelections) (h2c : (2, c) ∈ S) :
    (row2MidStrat c hc).winsOn S := by
  unfold row2MidStrat
  dsimp only
  simp only [JamesStrategy.winsOn]
  cases hhit : pathFirstHit (bypassSeg c (c - 1) _ _).cells S with
  | none => trivial
  | some j =>
    have h3L : (3, c - 1) ∈ S := by
      by_contra hnot
      have hsafe := bypass_safe_except (c := c) (c' := c - 1) (by simp [C_cols]; omega)
        (by simp [C_cols]; omega) (Or.inl rfl) hS h2c hnot
      exact hsafe _ (List.getElem_mem j.isLt) (pathFirstHit_some_iff.mp hhit).1
    have h3R : (3, c + 1) ∉ S := peter_same_row_safe hS h3L (by omega)
    exact singlePathStrat_winsOn (bypass_safe_except (c := c) (c' := c + 1)
      (by simp [C_cols]; omega) (by simp [C_cols]; omega) (Or.inr rfl) hS h2c h3R)

-- === RESPONSE FOR P1 HIT AT (2, 3001): Mirrored Triangle Sweep P2 + Anti-Staircase ===
private def rowStep2 (r : ℕ) (hr : 3 ≤ r ∧ r ≤ 3000) : MSeg (r, 1) (r + 1, 1) :=
  ((horizMSeg r 1 (3002 - r) (by simp [R_rows]; omega) (by simp [C_cols])
      (by simp [C_cols]; omega)).join
    (horizMSeg r (3002 - r) 1 (by simp [R_rows]; omega) (by simp [C_cols]; omega)
      (by simp [C_cols]))).join
    (vertMSeg r (r + 1) 1 (by simp [R_rows]; omega) (by simp [C_cols]))

private lemma mem_rowStep2 {r : ℕ} (hr : 3 ≤ r ∧ r ≤ 3000) {p : Cell} :
    p ∈ (rowStep2 r hr).cells ↔ (p.1 = r ∧ 1 ≤ p.2 ∧ p.2 ≤ 3002 - r) ∨ p = (r + 1, 1) := by
  simp only [rowStep2, MSeg.mem_join, horizMSeg, vertMSeg, mem_horizCells,
    mem_vertCells (by omega : r ≤ r + 1)]
  constructor
  · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
    · left; omega
    · left; omega
    · by_cases h : p.1 = r
      · left; omega
      · right; ext <;> omega
  · rintro (⟨h1, h2, h3⟩ | rfl)
    · left; left; omega
    · right; dsimp; omega

private lemma exists_mirroredSweep (m : ℕ) (hm : m ≤ 2998) :
    ∃ s : MSeg start_cell (m + 3, 1), ∀ p : Cell,
      p ∈ s.cells ↔
        (1 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 = 1) ∨
        (3 ≤ p.1 ∧ p.1 ≤ m + 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3002 - p.1) ∨
        p = (m + 3, 1) := by
  induction m with
  | zero =>
    refine ⟨vertMSeg 1 3 1 (by simp [R_rows]) (by simp [C_cols]), fun p => ?_⟩
    simp only [vertMSeg, mem_vertCells (by omega : 1 ≤ 3)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : p.1 ≤ 2
      · left; omega
      · right; right; ext <;> omega
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, _, _⟩ | rfl)
      · omega
      · omega
      · dsimp; omega
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih (by omega)
    refine ⟨s.join (rowStep2 (m + 3) (by omega)), fun p => ?_⟩
    simp only [MSeg.mem_join, hs, mem_rowStep2]
    constructor
    · rintro ((h | h | rfl) | (h | h))
      · left; exact h
      · right; left; omega
      · right; left; dsimp; omega
      · right; left; omega
      · right; right; exact h
    · rintro (h | ⟨h1, h2, h3, h4⟩ | h)
      · left; left; exact h
      · by_cases heq : p.1 = m + 3
        · right; left; omega
        · left; right; left; omega
      · right; right; exact h

private lemma exists_path2Corner :
    ∃ s2 : MSeg start_cell (R_rows, 1), ∀ p : Cell,
      p ∈ s2.cells ↔
        (1 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 = 1) ∨
        (3 ≤ p.1 ∧ p.1 ≤ 3001 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3002 - p.1) ∨
        p = (R_rows, 1) := by
  obtain ⟨s, hs⟩ := exists_mirroredSweep 2998 (le_refl _)
  refine ⟨s.join (vertMSeg 3001 R_rows 1 (by simp [R_rows]) (by simp [C_cols])), fun p => ?_⟩
  simp only [MSeg.mem_join, hs, vertMSeg,
    mem_vertCells (by simp [R_rows] : 3001 ≤ R_rows)]
  constructor
  · rintro ((h | h | rfl) | ⟨h1, h2, h3⟩)
    · left; exact h
    · right; left; omega
    · right; left; dsimp; omega
    · by_cases heq : p.1 = 3001
      · right; left; omega
      · right; right; simp [R_rows] at h2 ⊢; ext <;> omega
  · rintro (h | ⟨h1, h2, h3, h4⟩ | rfl)
    · left; left; exact h
    · by_cases heq : p.1 = 3001
      · left; right; right; ext <;> omega
      · left; right; left; omega
    · right; simp [R_rows]

private def antiStair : (m : ℕ) → m ≤ 2998 → MSeg (2, 3000) (m + 2, 3000 - m)
  | 0, _ =>
    horizMSeg 2 3000 3000 (by simp [R_rows]) (by simp [C_cols]) (by simp [C_cols])
  | m + 1, hm =>
    (((antiStair m (by omega)).join
      (horizMSeg (m + 2) (3000 - m) (2999 - m) (by simp [R_rows]; omega)
        (by simp [C_cols]; omega) (by simp [C_cols]; omega))).join
      (vertMSeg (m + 2) (m + 3) (2999 - m) (by simp [R_rows]; omega) (by simp [C_cols]; omega))).castEnd
      (by ext <;> dsimp <;> omega)

private lemma mem_antiStair_safe (m : ℕ) (hm : m ≤ 2998) (p : Cell)
    (hp : p ∈ (antiStair m hm).cells) :
    (p.1 = 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3000) ∨
    (3 ≤ p.1 ∧ p.1 ≤ m + 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3002 - p.1) := by
  induction m with
  | zero =>
    simp only [antiStair, horizMSeg, mem_horizCells] at hp
    left; omega
  | succ m ih =>
    simp only [antiStair, MSeg.castEnd_cells, MSeg.mem_join, horizMSeg, vertMSeg, mem_horizCells,
      mem_vertCells (by omega : m + 2 ≤ m + 3)] at hp
    rcases hp with (h1 | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
    · rcases ih (by omega) h1 with h | h
      · left; exact h
      · right; omega
    · by_cases hm0 : m = 0
      · left; omega
      · right; omega
    · by_cases hr2 : p.1 = 2
      · left; omega
      · right; omega

private def antiEscapeSegRaw (r : ℕ) (hr : 3 ≤ r ∧ r ≤ 3001) : MSeg start_cell (R_rows, 3004 - r) :=
  let headSeg : MSeg start_cell (2, 3000) :=
    (horizMSeg 1 1 3000 (by simp [R_rows]) (by simp [C_cols]) (by simp [C_cols])).join
      (vertMSeg 1 2 3000 (by simp [R_rows]) (by simp [C_cols]))
  let midSeg : MSeg (2, 3000) (r - 1, 3003 - r) :=
    (antiStair (r - 3) (by omega)).castEnd (by ext <;> dsimp <;> omega)
  ((((headSeg.join midSeg).join
    (vertMSeg (r - 1) r (3003 - r) (by simp [R_rows]; omega) (by simp [C_cols]; omega))).join
    (horizMSeg r (3003 - r) (3004 - r) (by simp [R_rows]; omega)
      (by simp [C_cols]; omega) (by simp [C_cols]; omega))).join
    (vertMSeg r R_rows (3004 - r) (by simp [R_rows]; omega) (by simp [C_cols]; omega)))

private lemma exists_antiEscapeSeg (r : ℕ) (hr : 3 ≤ r ∧ r ≤ 3001) :
    ∃ s : MSeg start_cell (R_rows, 3004 - r), s = antiEscapeSegRaw r hr :=
  ⟨antiEscapeSegRaw r hr, rfl⟩

private noncomputable def antiEscapeSeg (r : ℕ) (hr : 3 ≤ r ∧ r ≤ 3001) :
    MSeg start_cell (R_rows, 3004 - r) :=
  (exists_antiEscapeSeg r hr).choose

private lemma antiEscapeSeg_eq (r : ℕ) (hr : 3 ≤ r ∧ r ≤ 3001) :
    antiEscapeSeg r hr = antiEscapeSegRaw r hr :=
  (exists_antiEscapeSeg r hr).choose_spec

private lemma antiEscape_wins (s2 : MSeg start_cell (R_rows, 1))
    (hmem2 : ∀ p : Cell, p ∈ s2.cells ↔
      (1 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 = 1) ∨
      (3 ≤ p.1 ∧ p.1 ≤ 3001 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3002 - p.1) ∨
      p = (R_rows, 1))
    {S : Set Cell} (hS : S ∈ PeterSelections) (h2top : (2, 3001) ∈ S)
    {j : Fin s2.cells.length} (hhit : pathFirstHit s2.cells S = some j)
    {r c : ℕ} (hrc : s2.cells[j.val] = (r, c)) :
    ∃ hr : 3 ≤ r ∧ r ≤ 3001, ∀ p ∈ (antiEscapeSeg r hr).cells, p ∉ S := by
  have hmemS : (r, c) ∈ S := by
    have h := (pathFirstHit_some_iff.mp hhit).1
    rwa [hrc] at h
  have hpr := hS.1 r c hmemS
  simp only [PeterRows, Columns, R_rows, C_cols, Set.mem_setOf_eq] at hpr
  have hrc_in : (r, c) ∈ s2.cells := by
    rw [← hrc]; exact List.getElem_mem j.isLt
  have hr_ge3 : 3 ≤ r ∧ r ≤ 3001 ∧ 1 ≤ c ∧ c ≤ 3002 - r := by
    rw [hmem2] at hrc_in
    simp only [R_rows] at hrc_in
    rcases hrc_in with ⟨h1, h2, h3⟩ | h | h
    · have hr2 : r = 2 := by omega
      subst hr2; subst h3
      exact absurd hmemS (peter_same_row_safe hS h2top (by omega))
    · omega
    · have := congrArg Prod.fst h; dsimp at this; omega
  have hr : 3 ≤ r ∧ r ≤ 3001 := ⟨hr_ge3.1, hr_ge3.2.1⟩
  refine ⟨hr, ?_⟩
  have habove_safe : ∀ k c', 3 ≤ k → k < r → 1 ≤ c' → c' ≤ 3002 - k → (k, c') ∉ S := by
    intro k c' hk3 hkr hc'1 hc'2
    have hmemP : (k, c') ∈ s2.cells := by
      rw [hmem2]; right; left; omega
    exact not_mem_of_row_lt_firstHit s2 hhit hmemP (by rw [hrc]; exact hkr)
  have hanti_mines : ∀ k, 2 ≤ k → k < r → (k, 3003 - k) ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk2 hkr
      by_cases hkeq2 : k = 2
      · subst hkeq2; exact h2top
      · have hkPR : k ∈ PeterRows := by simp only [PeterRows, R_rows, Set.mem_setOf_eq]; omega
        obtain ⟨ck, hckS, _⟩ := hS.2.1 k hkPR
        have hckCol := (hS.1 k ck hckS).2
        simp only [Columns, C_cols, Set.mem_setOf_eq] at hckCol
        have hck_gt : 3002 - k < ck := by
          by_contra hle
          exact habove_safe k ck (by omega) hkr hckCol.1 (by omega) hckS
        have hck_le : ck ≤ 3003 - k := by
          by_contra hgt
          have hk'2 : 2 ≤ 3003 - ck := by omega
          have hk'lt : 3003 - ck < k := by omega
          have hmine := ih (3003 - ck) hk'lt hk'2 (by omega)
          have heq_sub : 3003 - (3003 - ck) = ck := by omega
          rw [heq_sub] at hmine
          have := hS.2.2 k ck (3003 - ck) ck hckS hmine rfl
          omega
        have hck_eq : ck = 3003 - k := by omega
        rwa [hck_eq] at hckS
  have hmine_rm1 : (r - 1, 3004 - r) ∈ S := by
    have := hanti_mines (r - 1) (by omega) (by omega)
    have heq : 3003 - (r - 1) = 3004 - r := by omega
    rwa [heq] at this
  intro p hp
  rw [antiEscapeSeg_eq] at hp
  simp only [antiEscapeSegRaw, MSeg.mem_join, MSeg.castEnd_cells, horizMSeg, vertMSeg, mem_horizCells,
    mem_vertCells (by omega : 1 ≤ 2),
    mem_vertCells (by omega : r - 1 ≤ r),
    mem_vertCells (by simp [R_rows]; omega : r ≤ R_rows)] at hp
  rcases hp with ((((hh1 | hv0) | hmid) | hv1) | hh2) | hv2
  · rw [show p = (1, p.2) from Prod.ext hh1.1 rfl]
    exact peter_row_safe hS (Or.inl rfl)
  · rcases hv0 with ⟨h1, h2, h3⟩
    by_cases hr1 : p.1 = 1
    · rw [show p = (1, 3000) from Prod.ext hr1 h3]; exact peter_row_safe hS (Or.inl rfl)
    · rw [show p = (2, 3000) from Prod.ext (by omega) h3]
      exact peter_same_row_safe hS h2top (by omega)
  · rcases mem_antiStair_safe (r - 3) (by omega) p hmid with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · rw [show p = (2, p.2) from Prod.ext h1 rfl]
      exact peter_same_row_safe hS h2top (by omega)
    · rw [show p = (p.1, p.2) from rfl]
      exact habove_safe p.1 p.2 h1 (by omega) h3 h4
  · rcases hv1 with ⟨h1, h2, h3⟩
    by_cases hpr1 : p.1 = r - 1
    · by_cases hr3 : r = 3
      · rw [show p = (2, 3000) from Prod.ext (by omega) (by omega)]
        exact peter_same_row_safe hS h2top (by omega)
      · rw [show p = (r - 1, 3003 - r) from Prod.ext hpr1 h3]
        exact habove_safe (r - 1) (3003 - r) (by omega) (by omega) (by omega) (by omega)
    · rw [show p = (r, 3003 - r) from Prod.ext (by omega) h3]
      exact peter_same_row_safe hS hmemS (by omega)
  · rcases hh2 with ⟨h1, h2, h3⟩
    by_cases hpc : p.2 = 3003 - r
    · rw [show p = (r, 3003 - r) from Prod.ext h1 hpc]
      exact peter_same_row_safe hS hmemS (by omega)
    · rw [show p = (r, 3004 - r) from Prod.ext h1 (by omega)]
      exact peter_same_col_safe hS hmine_rm1 (by omega)
  · rcases hv2 with ⟨h1, h2, h3⟩
    rw [show p = (p.1, 3004 - r) from Prod.ext rfl h3]
    exact peter_same_col_safe hS hmine_rm1 (by omega)

private noncomputable def cornerStratOf (s2 : MSeg start_cell (R_rows, 1)) : JamesStrategy :=
  .tryPath s2.cells (s2.isValid (by simp [C_cols])) (fun j hj =>
    let r := (s2.cells[j]'hj).1
    if hr : 3 ≤ r ∧ r ≤ 3001 then
      singlePathStrat (antiEscapeSeg r hr).cells
        ((antiEscapeSeg r hr).isValid (by simp [C_cols]; omega))
    else .giveUp)

private lemma cornerStratOf_depth (s2 : MSeg start_cell (R_rows, 1)) :
    (cornerStratOf s2).depth ≤ 2 := by
  apply depth_le_succ_of_forall
  intro j hj
  dsimp only
  split_ifs
  · exact singlePathStrat_depth _ _
  · simp [JamesStrategy.depth]

private lemma cornerStratOf_winsOn (s2 : MSeg start_cell (R_rows, 1))
    (hmem2 : ∀ p : Cell, p ∈ s2.cells ↔
      (1 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 = 1) ∨
      (3 ≤ p.1 ∧ p.1 ≤ 3001 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3002 - p.1) ∨
      p = (R_rows, 1))
    {S : Set Cell} (hS : S ∈ PeterSelections) (h2top : (2, 3001) ∈ S) :
    (cornerStratOf s2).winsOn S := by
  unfold cornerStratOf
  simp only [JamesStrategy.winsOn]
  cases hhit : pathFirstHit s2.cells S with
  | none => trivial
  | some j =>
    dsimp only
    obtain ⟨hr, hsafe⟩ := antiEscape_wins s2 hmem2 hS h2top hhit (r := (s2.cells[j.val]'j.isLt).1)
      (c := (s2.cells[j.val]'j.isLt).2) Prod.mk.eta.symm
    rw [dif_pos hr]
    exact singlePathStrat_winsOn hsafe

-- === MASTER STRATEGY (DEPTH ≤ 3) ===
private noncomputable def winningStrat3Of (s1 : MSeg start_cell (R_rows, 3001))
    (s2 : MSeg start_cell (R_rows, 1)) : JamesStrategy :=
  .tryPath s1.cells (s1.isValid (by simp [C_cols])) (fun i hi =>
    let cell := s1.cells[i]'hi
    if hr3 : 3 ≤ cell.1 ∧ cell.1 ≤ 3001 then
      singlePathStrat (diagEscapeSeg cell.1 hr3).cells
        ((diagEscapeSeg cell.1 hr3).isValid (by simp [C_cols]; omega))
    else if hcMid : cell.1 = 2 ∧ 2 ≤ cell.2 ∧ cell.2 ≤ 3000 then
      row2MidStrat cell.2 hcMid.2
    else if cell = (2, 3001) then
      cornerStratOf s2
    else .giveUp)

private lemma winningStrat3Of_depth (s1 : MSeg start_cell (R_rows, 3001))
    (s2 : MSeg start_cell (R_rows, 1)) : (winningStrat3Of s1 s2).depth ≤ 3 := by
  apply depth_le_succ_of_forall
  intro i hi
  dsimp only
  split_ifs
  · exact le_trans (singlePathStrat_depth _ _) (by omega)
  · exact row2MidStrat_depth _ _
  · exact cornerStratOf_depth s2
  · simp [JamesStrategy.depth]

private lemma winningStrat3Of_wins (s1 : MSeg start_cell (R_rows, 3001))
    (hmem1 : ∀ p : Cell, p ∈ s1.cells ↔
      (p.1 = 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2) ∨
      (2 ≤ p.1 ∧ p.1 ≤ 3001 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 3001) ∨
      p = (R_rows, 3001))
    (s2 : MSeg start_cell (R_rows, 1))
    (hmem2 : ∀ p : Cell, p ∈ s2.cells ↔
      (1 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 = 1) ∨
      (3 ≤ p.1 ∧ p.1 ≤ 3001 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3002 - p.1) ∨
      p = (R_rows, 1)) :
    (winningStrat3Of s1 s2).wins := by
  intro S hS
  unfold winningStrat3Of
  simp only [JamesStrategy.winsOn]
  cases hhit : pathFirstHit s1.cells S with
  | none => trivial
  | some i =>
    dsimp only
    let r := (s1.cells[i.val]'i.isLt).1
    let c := (s1.cells[i.val]'i.isLt).2
    have hrc : s1.cells[i.val]'i.isLt = (r, c) := Prod.mk.eta.symm
    have hmemS : (r, c) ∈ S := by
      have h := (pathFirstHit_some_iff.mp hhit).1
      rwa [hrc] at h
    have hpr := hS.1 r c hmemS
    simp only [PeterRows, Columns, R_rows, C_cols, Set.mem_setOf_eq] at hpr
    have hrc_in : (r, c) ∈ s1.cells := by
      rw [← hrc]; exact List.getElem_mem i.isLt
    have hrc_tri : 2 ≤ r ∧ r ≤ 3001 ∧ r ≤ c ∧ c ≤ 3001 := by
      rw [hmem1] at hrc_in
      simp only [R_rows] at hrc_in
      rcases hrc_in with h | h | h
      · omega
      · omega
      · have := congrArg Prod.fst h; dsimp at this; omega
    by_cases hr3 : 3 ≤ r ∧ r ≤ 3001
    · rw [dif_pos hr3]
      exact singlePathStrat_winsOn (diagEscape_wins s1 hmem1 hS hhit hrc hr3.1)
    · rw [dif_neg hr3]
      have hr2 : r = 2 := by omega
      by_cases hcMid : r = 2 ∧ 2 ≤ c ∧ c ≤ 3000
      · rw [dif_pos hcMid]
        have h2c : (2, c) ∈ S := by rwa [hr2] at hmemS
        exact row2MidStrat_winsOn c hcMid.2 hS h2c
      · rw [dif_neg hcMid]
        have htop : s1.cells[i.val]'i.isLt = (2, 3001) := by
          rw [hrc]; ext <;> dsimp <;> omega
        rw [if_pos htop]
        have h2top : (2, 3001) ∈ S := by
          have h := (pathFirstHit_some_iff.mp hhit).1
          rwa [htop] at h
        exact cornerStratOf_winsOn s2 hmem2 hS h2top

private lemma upper_three : HasWinningStrategyBeforeNPenalties 3 := by
  obtain ⟨s1, hmem1⟩ := exists_path1
  obtain ⟨s2, hmem2⟩ := exists_path2Corner
  exact ⟨by omega, winningStrat3Of s1 s2,
    winningStrat3Of_wins s1 hmem1 s2 hmem2,
    winningStrat3Of_depth s1 s2⟩

end PBAdvanced023Proof

-- Formalization of the Claim provided in the problem statement
theorem PBAdvanced023 : SmallestWinningPenaltyBound = 3 := by
  unfold SmallestWinningPenaltyBound
  apply le_antisymm
  · exact Nat.sInf_le PBAdvanced023Proof.upper_three
  · apply le_csInf ⟨3, PBAdvanced023Proof.upper_three⟩
    intro n hn
    have hpos : 0 < n := hn.1
    by_contra hlt
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl
    · exact PBAdvanced023Proof.not_hasWinning_one hn
    · exact PBAdvanced023Proof.not_hasWinning_two hn
