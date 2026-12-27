import Mathlib

namespace Imo_2024_p5

-- A cell on the board for the game.
abbrev Cell (N : ℕ) : Type := Fin (N + 2) × Fin (N + 1)

-- A row that is neither the first nor the last (and thus contains a monster).
abbrev InteriorRow (N : ℕ) : Type := (Set.Icc 1 ⟨N, by omega⟩ : Set (Fin (N + 2)))

-- Data for valid positions of the monsters.
abbrev MonsterData (N : ℕ) : Type := InteriorRow N ↪ Fin (N + 1)

-- The cells with monsters as a Set, given an injection from rows to columns.
def MonsterData.monsterCells {N} (m : MonsterData N) :
    Set (Cell N) :=
  Set.range (fun x : InteriorRow N ↦ ((x : Fin (N + 2)), m x))

-- Whether two cells are adjacent.
def Adjacent {N} (x y : Cell N) : Prop :=
  Nat.dist x.1 y.1 + Nat.dist x.2 y.2 = 1

-- A valid path from the first to the last row.
structure Path (N : ℕ) where
  -- The cells on the path.
  cells : List (Cell N)
  nonempty : cells ≠ []
  head_first_row : (cells.head nonempty).1 = 0
  last_last_row : (cells.getLast nonempty).1 = N + 1
  valid_move_seq : cells.Chain' Adjacent

-- The first monster on a path, or `none`.
noncomputable def Path.firstMonster {N} (p : Path N) (m : MonsterData N) : Option (Cell N) :=
  letI := Classical.propDecidable
  p.cells.find? (fun x ↦ (x ∈ m.monsterCells : Bool))

-- A strategy, given the results of initial attempts, returns a path for the next attempt.
abbrev Strategy (N : ℕ) : Type := ⦃k : ℕ⦄ → (Fin k → Option (Cell N)) → Path N

-- Playing a strategy, k attempts.
noncomputable def Strategy.play {N} (s : Strategy N) (m : MonsterData N) :
    (k : ℕ) → Fin k → Option (Cell N)
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (s.play m k) ((s (s.play m k)).firstMonster m)

-- The predicate for a strategy winning within the given number of attempts.
def Strategy.WinsIn {N} (s : Strategy N) (m : MonsterData N) (k : ℕ) : Prop :=
  none ∈ Set.range (s.play m k)

-- Whether a strategy forces a win within the given number of attempts.
def Strategy.ForcesWinIn {N} (s : Strategy N) (k : ℕ) : Prop :=
  ∀ m, s.WinsIn m k

abbrev imo_2024_p5_solution : ℕ := 3

/-! ### Basic helper lemmas for `List.find?`, `MonsterData`, and `Path` -/

private lemma find?_eq_none_of_forall {α : Type*} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false) : l.find? p = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.find?_cons, h a (List.mem_cons_self ..)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma find?_ne_none_of_mem {α : Type*} (p : α → Bool) (l : List α)
    {x : α} (hx : x ∈ l) (hpx : p x = true) : l.find? p ≠ none := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.find?_cons]
    cases hpa : p a
    · rcases List.mem_cons.1 hx with rfl | hxt
      · rw [hpx] at hpa; cases hpa
      · exact ih hxt
    · simp

private lemma find?_append_of_forall_false {α : Type*} (p : α → Bool) (l₁ l₂ : List α)
    (h : ∀ x ∈ l₁, p x = false) : (l₁ ++ l₂).find? p = l₂.find? p := by
  induction l₁ with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.find?_cons, h a (List.mem_cons_self ..)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma find?_eq_some_props {α : Type*} (p : α → Bool) (l : List α) {x : α}
    (h : l.find? p = some x) :
    p x = true ∧ ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ ∀ y ∈ l₁, p y = false := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a
    · rw [hpa] at h
      obtain ⟨hpx, l₁, l₂, hteq, hl₁⟩ := ih h
      refine ⟨hpx, a :: l₁, l₂, by simp [hteq], ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hyl₁
      · exact hpa
      · exact hl₁ y hyl₁
    · rw [hpa] at h
      injection h with hax
      subst hax
      exact ⟨hpa, [], t, rfl, by simp⟩

private lemma monsterCells_row_bounds {N : ℕ} (m : MonsterData N) {x : Cell N}
    (hx : x ∈ m.monsterCells) : 1 ≤ x.1.1 ∧ x.1.1 ≤ N := by
  rcases hx with ⟨r, rfl⟩
  have hr := r.2
  simp only [Set.mem_Icc] at hr
  have h1 : (1 : Fin (N + 2)).1 ≤ r.1.1 := hr.1
  have h2 : r.1.1 ≤ (⟨N, by omega⟩ : Fin (N + 2)).1 := hr.2
  have h1' : (1 : Fin (N + 2)).1 = 1 % (N + 2) := rfl
  have hmod : 1 % (N + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  dsimp at h2 ⊢
  omega

private lemma monsterCells_unique_col {N : ℕ} (m : MonsterData N) {x y : Cell N}
    (hx : x ∈ m.monsterCells) (hy : y ∈ m.monsterCells) (hrow : x.1 = y.1) : x.2 = y.2 := by
  rcases hx with ⟨rx, rfl⟩
  rcases hy with ⟨ry, rfl⟩
  have hreq : rx = ry := Subtype.ext hrow
  subst hreq
  rfl

private lemma monsterCells_unique_row {N : ℕ} (m : MonsterData N) {x y : Cell N}
    (hx : x ∈ m.monsterCells) (hy : y ∈ m.monsterCells) (hcol : x.2 = y.2) : x.1 = y.1 := by
  rcases hx with ⟨rx, rfl⟩
  rcases hy with ⟨ry, rfl⟩
  have hreq : rx = ry := m.injective hcol
  exact congrArg Subtype.val hreq

private lemma firstMonster_eq_none_of {N : ℕ} (p : Path N) (m : MonsterData N)
    (h : ∀ x ∈ p.cells, x ∉ m.monsterCells) : p.firstMonster m = none := by
  unfold Path.firstMonster
  apply find?_eq_none_of_forall
  intro x hx
  simp [h x hx]

private lemma firstMonster_ne_none_of_mem {N : ℕ} (p : Path N) (m : MonsterData N)
    {x : Cell N} (hxp : x ∈ p.cells) (hxm : x ∈ m.monsterCells) :
    p.firstMonster m ≠ none := by
  unfold Path.firstMonster
  apply find?_ne_none_of_mem _ _ hxp
  simp [hxm]

private lemma firstMonster_eq_some_of_split {N : ℕ} (p : Path N) (m : MonsterData N)
    {pre suf : List (Cell N)} {x : Cell N}
    (hsplit : p.cells = pre ++ x :: suf)
    (hpre : ∀ y ∈ pre, y ∉ m.monsterCells)
    (hxm : x ∈ m.monsterCells) : p.firstMonster m = some x := by
  unfold Path.firstMonster
  rw [hsplit, find?_append_of_forall_false]
  · simp [hxm]
  · intro y hy; simp [hpre y hy]

private lemma firstMonster_eq_some_elim {N : ℕ} (p : Path N) (m : MonsterData N) {x : Cell N}
    (h : p.firstMonster m = some x) :
    x ∈ m.monsterCells ∧ ∃ l₁ l₂, p.cells = l₁ ++ x :: l₂ ∧ ∀ y ∈ l₁, y ∉ m.monsterCells := by
  unfold Path.firstMonster at h
  obtain ⟨hx, l₁, l₂, hsplit, hl₁⟩ := find?_eq_some_props _ _ h
  refine ⟨by simpa using hx, l₁, l₂, hsplit, ?_⟩
  intro y hy
  have := hl₁ y hy
  simpa using this

private lemma isChain_append_cons {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α} {a b : α}
    (h₁ : (l₁ ++ [a]).IsChain R) (h₂ : (b :: l₂).IsChain R) (hab : R a b) :
    ((l₁ ++ [a]) ++ (b :: l₂)).IsChain R := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, List.singleton_append]
    exact List.isChain_cons_cons.2 ⟨hab, h₂⟩
  | cons x t ih =>
    simp only [List.cons_append] at h₁ ⊢
    cases t with
    | nil =>
      simp only [List.nil_append] at h₁ ⊢
      have hxa : R x a := (List.isChain_cons_cons.1 h₁).1
      exact List.isChain_cons_cons.2 ⟨hxa, List.isChain_cons_cons.2 ⟨hab, h₂⟩⟩
    | cons y t' =>
      have hx : R x y := (List.isChain_cons_cons.1 h₁).1
      have ht : ((y :: t') ++ [a]).IsChain R := (List.isChain_cons_cons.1 h₁).2
      exact List.isChain_cons_cons.2 ⟨hx, ih ht⟩

private lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hc₁ : l₁.IsChain R) (hc₂ : l₂.IsChain R)
    (hadj : R (l₁.getLast h₁) (l₂.head h₂)) : (l₁ ++ l₂).IsChain R := by
  cases l₂ with
  | nil => contradiction
  | cons b t =>
    have hdrop : l₁ = l₁.dropLast ++ [l₁.getLast h₁] := (List.dropLast_append_getLast h₁).symm
    rw [hdrop]
    exact isChain_append_cons (hdrop ▸ hc₁) hc₂ hadj

/-! ### Part 1: Lower bound (`3 ≤ k`) -/

private lemma first_ge_row {N : ℕ} (R : ℕ) (hR1 : 1 ≤ R)
    (l : List (Cell N)) (hl : l ≠ [])
    (hhead : (l.head hl).1.1 < R)
    (hlast : R ≤ (l.getLast hl).1.1)
    (hchain : l.IsChain Adjacent) :
    ∃ pre suf : List (Cell N), ∃ prev curr : Cell N,
      l = pre ++ prev :: curr :: suf ∧
      (∀ y ∈ pre, y.1.1 < R) ∧
      prev.1.1 = R - 1 ∧ curr.1.1 = R ∧ prev.2 = curr.2 := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hhead hlast
      omega
    | cons b t' =>
      simp only [List.head_cons] at hhead
      have hab : Adjacent a b := (List.isChain_cons_cons.1 hchain).1
      have htchain : (b :: t').IsChain Adjacent := (List.isChain_cons_cons.1 hchain).2
      have hdist : Nat.dist a.1.1 b.1.1 + Nat.dist a.2.1 b.2.1 = 1 := hab
      have hab_row : b.1.1 ≤ a.1.1 + 1 := by
        unfold Nat.dist at hdist; omega
      by_cases hb : R ≤ b.1.1
      · refine ⟨[], t', a, b, rfl, by simp, ?_, ?_, ?_⟩
        · omega
        · omega
        · ext
          unfold Nat.dist at hdist
          omega
      · have hblt : b.1.1 < R := by omega
        have hlast' : R ≤ ((b :: t').getLast (List.cons_ne_nil b t')).1.1 := by
          simpa using hlast
        obtain ⟨pre, suf, prev, curr, heq, hpre, hprev, hcurr, hcol⟩ :=
          ih (List.cons_ne_nil b t') hblt hlast' htchain
        refine ⟨a :: pre, suf, prev, curr, by simp [heq], ?_, hprev, hcurr, hcol⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hyp
        · exact hhead
        · exact hpre y hyp

private def interiorRowOf {N : ℕ} (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ N) : InteriorRow N :=
  ⟨⟨r, by omega⟩, by
    refine ⟨?_, ?_⟩
    · change (1 : Fin (N + 2)).1 ≤ r
      have : (1 : Fin (N + 2)).1 = 1 % (N + 2) := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
      exact h1
    · exact h2⟩

private def baseEmb (N : ℕ) : InteriorRow N ↪ Fin (N + 1) :=
  ⟨fun r => ⟨r.1.1 - 1, by
    have hr := r.2
    simp only [Set.mem_Icc] at hr
    have hle : r.1.1 ≤ (⟨N, by omega⟩ : Fin (N + 2)).1 := hr.2
    dsimp at hle
    omega⟩, by
    intro a b hab
    have ha := a.2; have hb := b.2
    simp only [Set.mem_Icc] at ha hb
    have ha1 : 1 ≤ a.1.1 := by
      have h := ha.1; change (1 : Fin (N + 2)).1 ≤ a.1.1 at h
      have h1 : (1 : Fin (N + 2)).1 = 1 % (N + 2) := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega)] at h; exact h
    have hb1 : 1 ≤ b.1.1 := by
      have h := hb.1; change (1 : Fin (N + 2)).1 ≤ b.1.1 at h
      have h1 : (1 : Fin (N + 2)).1 = 1 % (N + 2) := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega)] at h; exact h
    have hv : a.1.1 - 1 = b.1.1 - 1 := congrArg Fin.val hab
    exact Subtype.ext (Fin.ext (by omega))⟩

private def makeMonsterData1 {N : ℕ} (hN : 1 ≤ N) (c₁ : Fin (N + 1)) : MonsterData N :=
  (baseEmb N).trans (Equiv.swap (⟨0, by omega⟩ : Fin (N + 1)) c₁).toEmbedding

private lemma makeMonsterData1_row1 {N : ℕ} (hN : 1 ≤ N) (c₁ : Fin (N + 1)) :
    makeMonsterData1 hN c₁ (interiorRowOf 1 le_rfl hN) = c₁ := by
  have hb : baseEmb N (interiorRowOf 1 le_rfl hN) = ⟨0, by omega⟩ := rfl
  simp only [makeMonsterData1, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hb,
    Equiv.swap_apply_left]

private def makeMonsterData2 {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ : Fin (N + 1)) :
    MonsterData N :=
  let e₁ : Equiv.Perm (Fin (N + 1)) := Equiv.swap ⟨0, by omega⟩ c₁
  let e₂ : Equiv.Perm (Fin (N + 1)) := Equiv.swap ⟨1, by omega⟩ (e₁.symm c₂)
  (baseEmb N).trans (e₂.trans e₁).toEmbedding

private lemma makeMonsterData2_row1 {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ : Fin (N + 1)) (hne : c₂ ≠ c₁) :
    makeMonsterData2 hN c₁ c₂ (interiorRowOf 1 le_rfl (by omega)) = c₁ := by
  have hb : baseEmb N (interiorRowOf 1 le_rfl (by omega)) = ⟨0, by omega⟩ := rfl
  simp only [makeMonsterData2, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.trans_apply, hb]
  have hc2'_ne0 : (Equiv.swap (⟨0, by omega⟩ : Fin (N + 1)) c₁).symm c₂ ≠ ⟨0, by omega⟩ := by
    intro h
    have := congrArg (Equiv.swap (⟨0, by omega⟩ : Fin (N + 1)) c₁) h
    simp only [Equiv.apply_symm_apply, Equiv.swap_apply_left] at this
    exact hne this
  have h0ne1 : (⟨0, by omega⟩ : Fin (N + 1)) ≠ ⟨1, by omega⟩ := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  rw [Equiv.swap_apply_of_ne_of_ne h0ne1 hc2'_ne0.symm, Equiv.swap_apply_left]

private lemma makeMonsterData2_row2 {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ : Fin (N + 1)) :
    makeMonsterData2 hN c₁ c₂ (interiorRowOf 2 (by omega) hN) = c₂ := by
  have hb : baseEmb N (interiorRowOf 2 (by omega) hN) = ⟨1, by omega⟩ := rfl
  simp only [makeMonsterData2, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.trans_apply, hb, Equiv.swap_apply_left, Equiv.apply_symm_apply]

private lemma lower_bound (s : Strategy 2022) (k : ℕ) (hk : s.ForcesWinIn k) : 3 ≤ k := by
  by_contra hlt
  have hk2 : k ≤ 2 := by omega
  let p₁ : Path 2022 := s Fin.elim0
  have hhead1 : (p₁.cells.head p₁.nonempty).1.1 < 1 := by
    rw [p₁.head_first_row]; simp
  have hlast1 : 1 ≤ (p₁.cells.getLast p₁.nonempty).1.1 := by
    rw [p₁.last_last_row]; decide
  obtain ⟨pre₁, suf₁, prev₁, curr₁, hsplit₁, hpre₁, hprev₁, hcurr₁, _⟩ :=
    first_ge_row 1 le_rfl p₁.cells p₁.nonempty hhead1 hlast1 p₁.valid_move_seq
  have hfirst1 : ∀ m : MonsterData 2022,
      m (interiorRowOf 1 le_rfl (by omega)) = curr₁.2 →
      p₁.firstMonster m = some curr₁ := by
    intro m hm1
    have hsplit₁' : p₁.cells = (pre₁ ++ [prev₁]) ++ curr₁ :: suf₁ := by
      simpa [List.append_assoc] using hsplit₁
    apply firstMonster_eq_some_of_split p₁ m hsplit₁'
    · intro y hy hym
      have hrb := monsterCells_row_bounds m hym
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hyp | rfl
      · have := hpre₁ y hyp; omega
      · omega
    · refine ⟨interiorRowOf 1 le_rfl (by omega), Prod.ext ?_ hm1⟩
      exact Fin.ext (by simp [interiorRowOf, hcurr₁])
  let p₂ : Path 2022 := s (Fin.snoc Fin.elim0 (some curr₁))
  have hno_win : ∀ m : MonsterData 2022,
      p₁.firstMonster m = some curr₁ → p₂.firstMonster m ≠ none → False := by
    intro m hm1 hm2
    obtain ⟨i, hi⟩ := hk m
    have hplay1 : s.play m 1 = Fin.snoc (α := fun _ => Option (Cell 2022)) Fin.elim0 (some curr₁) := by
      simp only [Strategy.play, p₁, hm1]
    have hplay2 : s.play m 2 = Fin.snoc (α := fun _ => Option (Cell 2022))
        (Fin.snoc (α := fun _ => Option (Cell 2022)) Fin.elim0 (some curr₁)) (p₂.firstMonster m) := by
      change Fin.snoc (α := fun _ => Option (Cell 2022)) (s.play m 1) ((s (s.play m 1)).firstMonster m) = _
      rw [hplay1]
    interval_cases k
    · exact Fin.elim0 i
    · rw [hplay1] at hi
      fin_cases i
      dsimp only at hi
      have h0 : (⟨0, by omega⟩ : Fin 1) = Fin.last 0 := rfl
      rw [h0, Fin.snoc_last] at hi
      cases hi
    · rw [hplay2] at hi
      fin_cases i
      · dsimp only at hi
        have h0 : (⟨0, by omega⟩ : Fin 2) = Fin.castSucc (Fin.last 0) := rfl
        rw [h0, Fin.snoc_castSucc, Fin.snoc_last] at hi
        cases hi
      · dsimp only at hi
        have h1 : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
        rw [h1, Fin.snoc_last] at hi
        exact hm2 hi
  by_cases hmem : curr₁ ∈ p₂.cells
  · let m := makeMonsterData1 (N := 2022) (by omega) curr₁.2
    have hm1 : m (interiorRowOf 1 le_rfl (by omega)) = curr₁.2 :=
      makeMonsterData1_row1 (N := 2022) (by omega) curr₁.2
    have hcm : curr₁ ∈ m.monsterCells := by
      refine ⟨interiorRowOf 1 le_rfl (by omega), Prod.ext ?_ hm1⟩
      exact Fin.ext (by simp [interiorRowOf, hcurr₁])
    exact hno_win m (hfirst1 m hm1) (firstMonster_ne_none_of_mem p₂ m hmem hcm)
  · have hhead2 : (p₂.cells.head p₂.nonempty).1.1 < 2 := by
      rw [p₂.head_first_row]; simp
    have hlast2 : 2 ≤ (p₂.cells.getLast p₂.nonempty).1.1 := by
      rw [p₂.last_last_row]; decide
    obtain ⟨pre₂, suf₂, prev₂, curr₂, hsplit₂, _, hprev₂, hcurr₂, hcol₂⟩ :=
      first_ge_row 2 (by omega) p₂.cells p₂.nonempty hhead2 hlast2 p₂.valid_move_seq
    have hprev2_mem : prev₂ ∈ p₂.cells := by rw [hsplit₂]; simp
    have hcurr2_mem : curr₂ ∈ p₂.cells := by rw [hsplit₂]; simp
    have hne : curr₂.2 ≠ curr₁.2 := by
      intro heq
      have hpeq : prev₂ = curr₁ := Prod.ext (Fin.ext (by omega)) (by rw [hcol₂, heq])
      exact hmem (hpeq ▸ hprev2_mem)
    let m := makeMonsterData2 (N := 2022) (by omega) curr₁.2 curr₂.2
    have hm1 : m (interiorRowOf 1 le_rfl (by omega)) = curr₁.2 :=
      makeMonsterData2_row1 (N := 2022) (by omega) curr₁.2 curr₂.2 hne
    have hm2 : m (interiorRowOf 2 (by omega) (by omega)) = curr₂.2 :=
      makeMonsterData2_row2 (N := 2022) (by omega) curr₁.2 curr₂.2
    have hcm2 : curr₂ ∈ m.monsterCells := by
      refine ⟨interiorRowOf 2 (by omega) (by omega), Prod.ext ?_ hm2⟩
      exact Fin.ext (by simp [interiorRowOf, hcurr₂])
    exact hno_win m (hfirst1 m hm1) (firstMonster_ne_none_of_mem p₂ m hcurr2_mem hcm2)

/-! ### Part 2: Upper bound (`∃ s : Strategy 2022, s.ForcesWinIn 3`) -/

-- Vertical downward segment: (r, c), (r+1, c), ..., (r + len, c)
private def downSeg {N : ℕ} (r : ℕ) (len : ℕ) (c : Fin (N + 1)) (h : r + len < N + 2) :
    List (Cell N) :=
  match len with
  | 0 => [(⟨r, h⟩, c)]
  | k + 1 => (⟨r, by omega⟩, c) :: downSeg (r + 1) k c (by omega)

private lemma downSeg_ne_nil {N : ℕ} (r len : ℕ) (c : Fin (N + 1)) (h : r + len < N + 2) :
    downSeg r len c h ≠ [] := by
  cases len <;> simp [downSeg]

private lemma downSeg_head {N : ℕ} (r len : ℕ) (c : Fin (N + 1)) (h : r + len < N + 2) :
    (downSeg r len c h).head (downSeg_ne_nil r len c h) = (⟨r, by omega⟩, c) := by
  cases len <;> rfl

private lemma downSeg_getLast {N : ℕ} (r len : ℕ) (c : Fin (N + 1)) (h : r + len < N + 2) :
    (downSeg r len c h).getLast (downSeg_ne_nil r len c h) = (⟨r + len, h⟩, c) := by
  induction len generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [downSeg, List.getLast_cons (downSeg_ne_nil (r + 1) k c (by omega))]
    rw [ih (r + 1) (by omega)]
    exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

private lemma downSeg_isChain {N : ℕ} (r len : ℕ) (c : Fin (N + 1)) (h : r + len < N + 2) :
    (downSeg r len c h).IsChain Adjacent := by
  induction len generalizing r with
  | zero => exact List.isChain_singleton _
  | succ k ih =>
    simp only [downSeg]
    rw [List.isChain_cons']
    refine ⟨?_, ih (r + 1) (by omega)⟩
    intro y hy
    have hhead : (downSeg (r + 1) k c (by omega)).head? = some (⟨r + 1, by omega⟩, c) := by
      rw [List.head?_eq_some_head (downSeg_ne_nil _ _ _ _), downSeg_head]
    rw [hhead] at hy
    injection hy with hy'
    subst hy'
    simp [Adjacent, Nat.dist]

private lemma mem_downSeg {N : ℕ} {r len : ℕ} {c : Fin (N + 1)} {h : r + len < N + 2}
    {x : Cell N} (hx : x ∈ downSeg r len c h) :
    r ≤ x.1.1 ∧ x.1.1 ≤ r + len ∧ x.2 = c := by
  induction len generalizing r with
  | zero =>
    simp only [downSeg, List.mem_singleton] at hx
    subst hx; exact ⟨le_rfl, by dsimp; omega, rfl⟩
  | succ k ih =>
    simp only [downSeg, List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact ⟨le_rfl, by dsimp; omega, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih hxt
      exact ⟨by omega, by omega, h3⟩

-- Horizontal rightward segment: (r, c), (r, c+1), ..., (r, c + len)
private def rightSeg {N : ℕ} (r : Fin (N + 2)) (c len : ℕ) (h : c + len < N + 1) :
    List (Cell N) :=
  match len with
  | 0 => [(r, ⟨c, h⟩)]
  | k + 1 => (r, ⟨c, by omega⟩) :: rightSeg r (c + 1) k (by omega)

private lemma rightSeg_ne_nil {N : ℕ} (r : Fin (N + 2)) (c len : ℕ) (h : c + len < N + 1) :
    rightSeg r c len h ≠ [] := by
  cases len <;> simp [rightSeg]

private lemma rightSeg_head {N : ℕ} (r : Fin (N + 2)) (c len : ℕ) (h : c + len < N + 1) :
    (rightSeg r c len h).head (rightSeg_ne_nil r c len h) = (r, ⟨c, by omega⟩) := by
  cases len <;> rfl

private lemma rightSeg_getLast {N : ℕ} (r : Fin (N + 2)) (c len : ℕ) (h : c + len < N + 1) :
    (rightSeg r c len h).getLast (rightSeg_ne_nil r c len h) = (r, ⟨c + len, h⟩) := by
  induction len generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [rightSeg, List.getLast_cons (rightSeg_ne_nil r (c + 1) k (by omega))]
    rw [ih (c + 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))

private lemma rightSeg_isChain {N : ℕ} (r : Fin (N + 2)) (c len : ℕ) (h : c + len < N + 1) :
    (rightSeg r c len h).IsChain Adjacent := by
  induction len generalizing c with
  | zero => exact List.isChain_singleton _
  | succ k ih =>
    simp only [rightSeg]
    rw [List.isChain_cons']
    refine ⟨?_, ih (c + 1) (by omega)⟩
    intro y hy
    have hhead : (rightSeg r (c + 1) k (by omega)).head? = some (r, ⟨c + 1, by omega⟩) := by
      rw [List.head?_eq_some_head (rightSeg_ne_nil _ _ _ _), rightSeg_head]
    rw [hhead] at hy
    injection hy with hy'
    subst hy'
    simp [Adjacent, Nat.dist]

private lemma mem_rightSeg_iff {N : ℕ} (r : Fin (N + 2)) (c len : ℕ) (h : c + len < N + 1)
    (x : Cell N) :
    x ∈ rightSeg r c len h ↔ x.1 = r ∧ c ≤ x.2.1 ∧ x.2.1 ≤ c + len := by
  induction len generalizing c with
  | zero =>
    simp only [rightSeg, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, le_rfl, le_rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact Prod.ext h1 (Fin.ext (by dsimp; omega))
  | succ k ih =>
    simp only [rightSeg, List.mem_cons, ih (c + 1) (by omega)]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨rfl, le_rfl, by dsimp; omega⟩
      · exact ⟨h1, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hc : x.2.1 = c
      · left; exact Prod.ext h1 (Fin.ext hc)
      · right; exact ⟨h1, by omega, by omega⟩

-- Horizontal leftward segment: (r, c), (r, c-1), ..., (r, 0)
private def leftSeg {N : ℕ} (r : Fin (N + 2)) (c : ℕ) (h : c < N + 1) : List (Cell N) :=
  match c with
  | 0 => [(r, ⟨0, h⟩)]
  | k + 1 => (r, ⟨k + 1, h⟩) :: leftSeg r k (by omega)

private lemma leftSeg_ne_nil {N : ℕ} (r : Fin (N + 2)) (c : ℕ) (h : c < N + 1) :
    leftSeg r c h ≠ [] := by
  cases c <;> simp [leftSeg]

private lemma leftSeg_head {N : ℕ} (r : Fin (N + 2)) (c : ℕ) (h : c < N + 1) :
    (leftSeg r c h).head (leftSeg_ne_nil r c h) = (r, ⟨c, h⟩) := by
  cases c <;> rfl

private lemma leftSeg_getLast {N : ℕ} (r : Fin (N + 2)) (c : ℕ) (h : c < N + 1) :
    (leftSeg r c h).getLast (leftSeg_ne_nil r c h) = (r, ⟨0, by omega⟩) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    simp only [leftSeg, List.getLast_cons (leftSeg_ne_nil r k (by omega))]
    exact ih (by omega)

private lemma leftSeg_isChain {N : ℕ} (r : Fin (N + 2)) (c : ℕ) (h : c < N + 1) :
    (leftSeg r c h).IsChain Adjacent := by
  induction c with
  | zero => exact List.isChain_singleton _
  | succ k ih =>
    simp only [leftSeg]
    rw [List.isChain_cons']
    refine ⟨?_, ih (by omega)⟩
    intro y hy
    have hhead : (leftSeg r k (by omega)).head? = some (r, ⟨k, by omega⟩) := by
      rw [List.head?_eq_some_head (leftSeg_ne_nil _ _ _), leftSeg_head]
    rw [hhead] at hy
    injection hy with hy'
    subst hy'
    simp [Adjacent, Nat.dist]

private lemma mem_leftSeg {N : ℕ} {r : Fin (N + 2)} {c : ℕ} {h : c < N + 1}
    {x : Cell N} (hx : x ∈ leftSeg r c h) :
    x.1 = r ∧ x.2.1 ≤ c := by
  induction c with
  | zero =>
    simp only [leftSeg, List.mem_singleton] at hx
    subst hx; exact ⟨rfl, le_rfl⟩
  | succ k ih =>
    simp only [leftSeg, List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact ⟨rfl, le_rfl⟩
    · obtain ⟨h1, h2⟩ := ih hxt
      exact ⟨h1, by omega⟩

-- Staircase segment from (k, k) down-right to (k + len, k + len):
private def stairSeg {N : ℕ} (k len : ℕ) (h : k + len < N + 1) : List (Cell N) :=
  match len with
  | 0 => [(⟨k, by omega⟩, ⟨k, h⟩)]
  | d + 1 => (⟨k, by omega⟩, ⟨k, by omega⟩) :: (⟨k, by omega⟩, ⟨k + 1, by omega⟩) ::
      stairSeg (k + 1) d (by omega)

private lemma stairSeg_ne_nil {N : ℕ} (k len : ℕ) (h : k + len < N + 1) :
    stairSeg (N := N) k len h ≠ [] := by
  cases len <;> simp [stairSeg]

private lemma stairSeg_head {N : ℕ} (k len : ℕ) (h : k + len < N + 1) :
    (stairSeg (N := N) k len h).head (stairSeg_ne_nil k len h) =
      (⟨k, by omega⟩, ⟨k, by omega⟩) := by
  cases len <;> rfl

private lemma stairSeg_getLast {N : ℕ} (k len : ℕ) (h : k + len < N + 1) :
    (stairSeg (N := N) k len h).getLast (stairSeg_ne_nil k len h) =
      (⟨k + len, by omega⟩, ⟨k + len, h⟩) := by
  induction len generalizing k with
  | zero => rfl
  | succ d ih =>
    have hne1 : stairSeg (N := N) (k + 1) d (by omega) ≠ [] := stairSeg_ne_nil _ _ _
    have hne2 : ((⟨k, by omega⟩, ⟨k + 1, by omega⟩) : Cell N) ::
        stairSeg (N := N) (k + 1) d (by omega) ≠ [] := List.cons_ne_nil _ _
    simp only [stairSeg]
    rw [List.getLast_cons hne2, List.getLast_cons hne1, ih (k + 1) (by omega)]
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

private lemma stairSeg_isChain {N : ℕ} (k len : ℕ) (h : k + len < N + 1) :
    (stairSeg (N := N) k len h).IsChain Adjacent := by
  induction len generalizing k with
  | zero => exact List.isChain_singleton _
  | succ d ih =>
    simp only [stairSeg]
    refine List.isChain_cons_cons.2 ⟨?_, ?_⟩
    · simp [Adjacent, Nat.dist]
    · rw [List.isChain_cons']
      refine ⟨?_, ih (k + 1) (by omega)⟩
      intro y hy
      have hhead : (stairSeg (N := N) (k + 1) d (by omega)).head? =
          some (⟨k + 1, by omega⟩, ⟨k + 1, by omega⟩) := by
        rw [List.head?_eq_some_head (stairSeg_ne_nil _ _ _), stairSeg_head]
      rw [hhead] at hy
      injection hy with hy'
      subst hy'
      simp [Adjacent, Nat.dist]

private lemma mem_stairSeg {N : ℕ} {k len : ℕ} {h : k + len < N + 1}
    {x : Cell N} (hx : x ∈ stairSeg (N := N) k len h) :
    k ≤ x.1.1 ∧ x.1.1 ≤ k + len ∧ (x.2.1 = x.1.1 ∨ x.2.1 = x.1.1 + 1) := by
  induction len generalizing k with
  | zero =>
    simp only [stairSeg, List.mem_singleton] at hx
    subst hx; exact ⟨le_rfl, by dsimp; omega, Or.inl rfl⟩
  | succ d ih =>
    simp only [stairSeg, List.mem_cons] at hx
    rcases hx with rfl | rfl | hxt
    · exact ⟨le_rfl, by dsimp; omega, Or.inl rfl⟩
    · exact ⟨le_rfl, by dsimp; omega, Or.inr rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih hxt
      exact ⟨by omega, by omega, h3⟩

private lemma stairSeg_row_mono {N : ℕ} (k len : ℕ) (h : k + len < N + 1) :
    (stairSeg (N := N) k len h).Pairwise (fun x y => x.1.1 ≤ y.1.1) := by
  induction len generalizing k with
  | zero => simp [stairSeg]
  | succ d ih =>
    simp only [stairSeg, List.pairwise_cons]
    refine ⟨?_, ?_, ih (k + 1) (by omega)⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hyt
      · exact le_rfl
      · exact le_trans (Nat.le_succ k) (mem_stairSeg hyt).1
    · intro y hy
      exact le_trans (Nat.le_succ k) (mem_stairSeg hy).1

private lemma stairSeg_prefix_mem {N : ℕ} (k a b : ℕ) (ha : a ≤ b) (hb : k + b < N + 1) :
    ∀ x ∈ stairSeg (N := N) k a (by omega),
      x ∈ stairSeg (N := N) k b hb ∧ x.1.1 ≤ k + a := by
  intro x hx
  induction a generalizing k b with
  | zero =>
    simp only [stairSeg, List.mem_singleton] at hx
    subst hx
    refine ⟨?_, by dsimp; omega⟩
    cases b with
    | zero => simp [stairSeg]
    | succ d => simp [stairSeg]
  | succ a' ih =>
    cases b with
    | zero => omega
    | succ b' =>
      simp only [stairSeg, List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | hxt
      · exact ⟨Or.inl rfl, by dsimp; omega⟩
      · exact ⟨Or.inr (Or.inl rfl), by dsimp; omega⟩
      · obtain ⟨hm, hle⟩ := ih (k + 1) b' (by omega) (by omega) hxt
        exact ⟨Or.inr (Or.inr hm), by omega⟩

private lemma mem_left_of_pairwise_lt {α : Type*} {f : α → ℕ} {l l₁ l₂ : List α} {x y : α}
    (hp : l.Pairwise (fun a b => f a ≤ f b))
    (hsplit : l = l₁ ++ x :: l₂) (hy : y ∈ l) (hlt : f y < f x) : y ∈ l₁ := by
  rw [hsplit] at hp hy
  simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with h1 | rfl | h2
  · exact h1
  · omega
  · have hp' : (x :: l₂).Pairwise (fun a b => f a ≤ f b) := (List.pairwise_append.1 hp).2.1
    have hle : f x ≤ f y := (List.pairwise_cons.1 hp').1 y h2
    omega

/-! ### Explicit paths for the 3-attempt winning strategy (`2 ≤ N`) -/

-- Path 1: Sweep row 1 from col 0 to col N, then go down col N.
private def sweepRow1 (N : ℕ) (hN : 2 ≤ N) : Path N where
  cells := (⟨0, by omega⟩, ⟨0, by omega⟩) ::
    (rightSeg (⟨1, by omega⟩ : Fin (N + 2)) 0 N (by omega) ++
     downSeg 2 (N - 1) ⟨N, by omega⟩ (by omega))
  nonempty := List.cons_ne_nil _ _
  head_first_row := rfl
  last_last_row := by
    have hne : downSeg (N := N) 2 (N - 1) ⟨N, by omega⟩ (by omega) ≠ [] :=
      downSeg_ne_nil _ _ _ _
    have hne' : rightSeg (N := N) ⟨1, by omega⟩ 0 N (by omega) ++
        downSeg 2 (N - 1) ⟨N, by omega⟩ (by omega) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hne
    rw [List.getLast_cons hne', List.getLast_append_of_ne_nil _ hne, downSeg_getLast]
    show 2 + (N - 1) = N + 1
    omega
  valid_move_seq := by
    show List.IsChain Adjacent _
    have hne1 := rightSeg_ne_nil (N := N) ⟨1, by omega⟩ 0 N (by omega)
    have hne2 := downSeg_ne_nil (N := N) 2 (N - 1) ⟨N, by omega⟩ (by omega)
    have htail : (rightSeg (⟨1, by omega⟩ : Fin (N + 2)) 0 N (by omega) ++
        downSeg 2 (N - 1) ⟨N, by omega⟩ (by omega)).IsChain Adjacent := by
      apply isChain_append_of_adj hne1 hne2 (rightSeg_isChain ..) (downSeg_isChain ..)
      rw [rightSeg_getLast, downSeg_head]
      simp [Adjacent, Nat.dist]
    rw [List.isChain_cons']
    refine ⟨?_, htail⟩
    intro y hy
    have hhead : (rightSeg (N := N) ⟨1, by omega⟩ 0 N (by omega) ++
        downSeg 2 (N - 1) ⟨N, by omega⟩ (by omega)).head? =
        some (⟨1, by omega⟩, ⟨0, by omega⟩) := by
      rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hne1 _),
          List.head_append_of_ne_nil hne1, rightSeg_head]
    rw [hhead] at hy
    injection hy with hy'
    subst hy'
    simp [Adjacent, Nat.dist]

private lemma sweepRow1_firstMonster {N : ℕ} (hN : 2 ≤ N) (m : MonsterData N) :
    (sweepRow1 N hN).firstMonster m = some (⟨1, by omega⟩, m (interiorRowOf 1 le_rfl (by omega))) := by
  let c₁ := m (interiorRowOf 1 le_rfl (by omega))
  have hc1_mem : (⟨1, by omega⟩, c₁) ∈ m.monsterCells :=
    ⟨interiorRowOf 1 le_rfl (by omega), rfl⟩
  have htarget : (⟨1, by omega⟩, c₁) ∈ (sweepRow1 N hN).cells := by
    simp only [sweepRow1, List.mem_cons, List.mem_append]
    right; left
    rw [mem_rightSeg_iff]
    refine ⟨rfl, Nat.zero_le _, ?_⟩
    have hc1lt : c₁.1 < N + 1 := c₁.2
    dsimp; omega
  have hne : (sweepRow1 N hN).firstMonster m ≠ none :=
    firstMonster_ne_none_of_mem _ _ htarget hc1_mem
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨hxm, l₁, l₂, hsplit, hl₁⟩ := firstMonster_eq_some_elim _ _ hx
  have hrb := monsterCells_row_bounds m hxm
  by_cases hx1 : x.1 = ⟨1, by omega⟩
  · have hcol : x.2 = c₁ := monsterCells_unique_col m hxm hc1_mem hx1
    have hxeq : x = (⟨1, by omega⟩, c₁) := Prod.ext hx1 hcol
    rw [hx, hxeq]
  · exfalso
    have hrow_ge2 : 2 ≤ x.1.1 := by
      have : x.1.1 ≠ 1 := fun h => hx1 (Fin.ext h)
      omega
    have hpw : (sweepRow1 N hN).cells.Pairwise (fun a b => a.1.1 ≤ b.1.1) := by
      simp only [sweepRow1, List.pairwise_cons]
      refine ⟨fun _ _ => Nat.zero_le _, ?_⟩
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · have : ∀ k len (h : k + len < N + 1),
            (rightSeg (N := N) ⟨1, by omega⟩ k len h).Pairwise (fun a b => a.1.1 ≤ b.1.1) := by
          intro k len
          induction len generalizing k with
          | zero => intro _; simp [rightSeg]
          | succ d ih =>
            intro h; simp only [rightSeg, List.pairwise_cons]
            refine ⟨fun y hy => ?_, ih (k + 1) (by omega)⟩
            have := (mem_rightSeg_iff _ _ _ _ y).1 hy
            rw [this.1]
        exact this 0 N (by omega)
      · have : ∀ r len (h : r + len < N + 2),
            (downSeg (N := N) r len ⟨N, by omega⟩ h).Pairwise (fun a b => a.1.1 ≤ b.1.1) := by
          intro r len
          induction len generalizing r with
          | zero => intro _; simp [downSeg]
          | succ d ih =>
            intro h; simp only [downSeg, List.pairwise_cons]
            refine ⟨fun y hy => ?_, ih (r + 1) (by omega)⟩
            have := (mem_downSeg hy).1; omega
        exact this 2 (N - 1) (by omega)
      · intro a ha b hb
        have ha' := (mem_rightSeg_iff _ _ _ _ a).1 ha
        have hb' := mem_downSeg hb
        rw [ha'.1]
        show 1 ≤ b.1.1
        omega
    have hmem_l1 := mem_left_of_pairwise_lt hpw hsplit htarget (show 1 < x.1.1 by omega)
    exact hl₁ _ hmem_l1 hc1_mem

-- Detour path around (1, c₁) via column c_side (adjacent to c₁)
private def detourPath {N : ℕ} (hN : 2 ≤ N) (c₁ c_side : Fin (N + 1))
    (hadj : Nat.dist c_side.1 c₁.1 = 1) : Path N where
  cells := (⟨0, by omega⟩, c_side) :: (⟨1, by omega⟩, c_side) :: (⟨2, by omega⟩, c_side) ::
    downSeg 2 (N - 1) c₁ (by omega)
  nonempty := List.cons_ne_nil _ _
  head_first_row := rfl
  last_last_row := by
    have hne := downSeg_ne_nil (N := N) 2 (N - 1) c₁ (by omega)
    simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hne, downSeg_getLast]
    show 2 + (N - 1) = N + 1
    omega
  valid_move_seq := by
    show List.IsChain Adjacent _
    refine List.isChain_cons_cons.2 ⟨by simp [Adjacent, Nat.dist], ?_⟩
    refine List.isChain_cons_cons.2 ⟨by simp [Adjacent, Nat.dist], ?_⟩
    rw [List.isChain_cons']
    refine ⟨?_, downSeg_isChain ..⟩
    intro y hy
    have hhead : (downSeg (N := N) 2 (N - 1) c₁ (by omega)).head? = some (⟨2, by omega⟩, c₁) := by
      rw [List.head?_eq_some_head (downSeg_ne_nil _ _ _ _), downSeg_head]
    rw [hhead] at hy
    injection hy with hy'
    subst hy'
    unfold Adjacent
    simp only [Nat.dist_self, zero_add]
    exact hadj

private lemma detourPath_firstMonster {N : ℕ} (hN : 2 ≤ N) (m : MonsterData N)
    (c₁ c_side : Fin (N + 1)) (hadj : Nat.dist c_side.1 c₁.1 = 1)
    (hm1 : (⟨1, by omega⟩, c₁) ∈ m.monsterCells) :
    (detourPath hN c₁ c_side hadj).firstMonster m = none ∨
    (detourPath hN c₁ c_side hadj).firstMonster m = some (⟨2, by omega⟩, c_side) := by
  have hcne : c_side ≠ c₁ := by
    intro h; rw [h] at hadj; simp [Nat.dist] at hadj
  have hsafe0 : (⟨0, by omega⟩, c_side) ∉ m.monsterCells := by
    intro h; have hrb := monsterCells_row_bounds m h; dsimp at hrb; omega
  have hsafe1 : (⟨1, by omega⟩, c_side) ∉ m.monsterCells := by
    intro h
    exact hcne (monsterCells_unique_col m h hm1 rfl)
  have hsafe_down : ∀ x ∈ downSeg (N := N) 2 (N - 1) c₁ (by omega), x ∉ m.monsterCells := by
    intro x hx hxm
    have hmem := mem_downSeg hx
    have hrow := monsterCells_unique_row m hxm hm1 hmem.2.2
    have hv : x.1.1 = 1 := congrArg Fin.val hrow
    omega
  by_cases h2 : (⟨2, by omega⟩, c_side) ∈ m.monsterCells
  · right
    apply firstMonster_eq_some_of_split _ _ (pre := [(⟨0, by omega⟩, c_side), (⟨1, by omega⟩, c_side)])
      (suf := downSeg 2 (N - 1) c₁ (by omega)) rfl
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hsafe0
      · exact hsafe1
    · exact h2
  · left
    apply firstMonster_eq_none_of
    intro x hx
    simp only [detourPath, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hxd
    · exact hsafe0
    · exact hsafe1
    · exact h2
    · exact hsafe_down x hxd

-- Staircase path for left-edge case c₁ = 0:
private def stairRightPath {N : ℕ} (hN : 2 ≤ N) : Path N where
  cells := (⟨0, by omega⟩, ⟨1, by omega⟩) ::
    (stairSeg 1 (N - 1) (by omega) ++ [(⟨N + 1, by omega⟩, ⟨N, by omega⟩)])
  nonempty := List.cons_ne_nil _ _
  head_first_row := rfl
  last_last_row := by
    have hne : (stairSeg (N := N) 1 (N - 1) (by omega) ++
        [(⟨N + 1, by omega⟩, ⟨N, by omega⟩)]) ≠ [] := by simp
    rw [List.getLast_cons hne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp
  valid_move_seq := by
    show List.IsChain Adjacent _
    have hne1 := stairSeg_ne_nil (N := N) 1 (N - 1) (by omega)
    let lastCell : Cell N := (⟨N + 1, by omega⟩, ⟨N, by omega⟩)
    have htail : (stairSeg (N := N) 1 (N - 1) (by omega) ++ [lastCell]).IsChain Adjacent := by
      apply isChain_append_of_adj hne1 (List.cons_ne_nil _ _) (stairSeg_isChain ..)
        (List.isChain_singleton _)
      rw [stairSeg_getLast]
      simp only [List.head_cons, lastCell, Adjacent, Nat.dist]
      omega
    rw [List.isChain_cons']
    refine ⟨?_, htail⟩
    intro y hy
    have hhead : (stairSeg (N := N) 1 (N - 1) (by omega) ++ [lastCell]).head? =
        some (⟨1, by omega⟩, ⟨1, by omega⟩) := by
      rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hne1 _),
          List.head_append_of_ne_nil hne1, stairSeg_head]
    rw [hhead] at hy
    injection hy with hy'
    subst hy'
    simp [Adjacent, Nat.dist]

private lemma stairRightPath_pairwise {N : ℕ} (hN : 2 ≤ N) :
    (stairRightPath hN).cells.Pairwise (fun x y => x.1.1 ≤ y.1.1) := by
  simp only [stairRightPath, List.pairwise_cons]
  refine ⟨fun _ _ => Nat.zero_le _, ?_⟩
  rw [List.pairwise_append]
  refine ⟨stairSeg_row_mono .., by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  have := (mem_stairSeg ha).2.1
  dsimp; omega

-- Escape path for left-edge case when stairRightPath hits monster at row r (2 ≤ r ≤ N):
private def escapeLeftPath {N : ℕ} (hN : 2 ≤ N) (r : ℕ) (hr2 : 2 ≤ r) (hrN : r ≤ N) : Path N where
  cells := (⟨0, by omega⟩, ⟨1, by omega⟩) ::
    (stairSeg 1 (r - 2) (by omega) ++
     (leftSeg (⟨r, by omega⟩ : Fin (N + 2)) (r - 1) (by omega) ++
      downSeg (r + 1) (N - r) ⟨0, by omega⟩ (by omega)))
  nonempty := List.cons_ne_nil _ _
  head_first_row := rfl
  last_last_row := by
    have hne3 := downSeg_ne_nil (N := N) (r + 1) (N - r) ⟨0, by omega⟩ (by omega)
    have hne23 : leftSeg (N := N) ⟨r, by omega⟩ (r - 1) (by omega) ++
        downSeg (r + 1) (N - r) ⟨0, by omega⟩ (by omega) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hne3
    have hne123 : stairSeg (N := N) 1 (r - 2) (by omega) ++
        (leftSeg ⟨r, by omega⟩ (r - 1) (by omega) ++
         downSeg (r + 1) (N - r) ⟨0, by omega⟩ (by omega)) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hne23
    rw [List.getLast_cons hne123, List.getLast_append_of_ne_nil _ hne23,
        List.getLast_append_of_ne_nil _ hne3, downSeg_getLast]
    show r + 1 + (N - r) = N + 1
    omega
  valid_move_seq := by
    show List.IsChain Adjacent _
    have hne1 := stairSeg_ne_nil (N := N) 1 (r - 2) (by omega)
    have hne2 := leftSeg_ne_nil (N := N) ⟨r, by omega⟩ (r - 1) (by omega)
    have hne3 := downSeg_ne_nil (N := N) (r + 1) (N - r) ⟨0, by omega⟩ (by omega)
    have hc23 : (leftSeg (N := N) ⟨r, by omega⟩ (r - 1) (by omega) ++
        downSeg (r + 1) (N - r) ⟨0, by omega⟩ (by omega)).IsChain Adjacent := by
      apply isChain_append_of_adj hne2 hne3 (leftSeg_isChain ..) (downSeg_isChain ..)
      rw [leftSeg_getLast, downSeg_head]
      simp [Adjacent, Nat.dist]
    have hne23 : leftSeg (N := N) ⟨r, by omega⟩ (r - 1) (by omega) ++
        downSeg (r + 1) (N - r) ⟨0, by omega⟩ (by omega) ≠ [] :=
      List.append_ne_nil_of_left_ne_nil hne2 _
    have hc123 : (stairSeg (N := N) 1 (r - 2) (by omega) ++
        (leftSeg ⟨r, by omega⟩ (r - 1) (by omega) ++
         downSeg (r + 1) (N - r) ⟨0, by omega⟩ (by omega))).IsChain Adjacent := by
      apply isChain_append_of_adj hne1 hne23 (stairSeg_isChain ..) hc23
      rw [stairSeg_getLast, List.head_append_of_ne_nil hne2, leftSeg_head]
      simp only [Adjacent, Nat.dist]
      omega
    rw [List.isChain_cons']
    refine ⟨?_, hc123⟩
    intro y hy
    have hhead : (stairSeg (N := N) 1 (r - 2) (by omega) ++
        (leftSeg ⟨r, by omega⟩ (r - 1) (by omega) ++
         downSeg (r + 1) (N - r) ⟨0, by omega⟩ (by omega))).head? =
        some (⟨1, by omega⟩, ⟨1, by omega⟩) := by
      rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hne1 _),
          List.head_append_of_ne_nil hne1, stairSeg_head]
    rw [hhead] at hy
    injection hy with hy'
    subst hy'
    simp [Adjacent, Nat.dist]

private lemma escapeLeftPath_wins {N : ℕ} (hN : 2 ≤ N) (m : MonsterData N)
    (hm1 : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ m.monsterCells)
    {x : Cell N} (hx : (stairRightPath hN).firstMonster m = some x) :
    ∃ (hr2 : 2 ≤ x.1.1) (hrN : x.1.1 ≤ N),
      (escapeLeftPath hN x.1.1 hr2 hrN).firstMonster m = none := by
  obtain ⟨hxm, l₁, l₂, hsplit, hl₁⟩ := firstMonster_eq_some_elim _ _ hx
  have hrb := monsterCells_row_bounds m hxm
  have hx_mem : x ∈ (stairRightPath hN).cells := by rw [hsplit]; simp
  have hx_in_stair : x ∈ stairSeg (N := N) 1 (N - 1) (by omega) := by
    simp only [stairRightPath, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx_mem
    rcases hx_mem with rfl | h | rfl
    · dsimp at hrb; omega
    · exact h
    · dsimp at hrb; omega
  have hx_props := mem_stairSeg hx_in_stair
  have hr2 : 2 ≤ x.1.1 := by
    by_contra hlt
    have hx1 : x.1 = ⟨1, by omega⟩ := Fin.ext (show x.1.1 = 1 by omega)
    have hcol := monsterCells_unique_col m hxm hm1 hx1
    have hcol0 : x.2.1 = 0 := congrArg Fin.val hcol
    omega
  refine ⟨hr2, hrb.2, ?_⟩
  apply firstMonster_eq_none_of
  intro y hy hym
  simp only [escapeLeftPath, List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | hy1 | hy2 | hy3
  · have hyb := monsterCells_row_bounds m hym; dsimp at hyb; omega
  · obtain ⟨hy_in_full, hy_row_le⟩ :=
      stairSeg_prefix_mem 1 (x.1.1 - 2) (N - 1) (by omega) (by omega) y hy1
    have hy_in_sr : y ∈ (stairRightPath hN).cells := by
      simp only [stairRightPath, List.mem_cons, List.mem_append]
      right; left; exact hy_in_full
    have hylt : y.1.1 < x.1.1 := by omega
    have hyl1 := mem_left_of_pairwise_lt (stairRightPath_pairwise hN) hsplit hy_in_sr hylt
    exact hl₁ y hyl1 hym
  · obtain ⟨hy_row, hy_col⟩ := mem_leftSeg hy2
    have hrow_eq : y.1 = x.1 := Fin.ext (by simpa using congrArg Fin.val hy_row)
    have hcol_eq := monsterCells_unique_col m hym hxm hrow_eq
    have hv : y.2.1 = x.2.1 := congrArg Fin.val hcol_eq
    omega
  · obtain ⟨hy_r1, _, hy_c⟩ := mem_downSeg hy3
    have hrow_eq := monsterCells_unique_row m hym hm1 hy_c
    have hv : y.1.1 = 1 := congrArg Fin.val hrow_eq
    omega

/-! ### Column-reflection symmetry for right-edge case `c₁ = N` -/

private def flipColFin {N : ℕ} (c : Fin (N + 1)) : Fin (N + 1) :=
  ⟨N - c.1, by omega⟩

private lemma flipColFin_invol {N : ℕ} (c : Fin (N + 1)) : flipColFin (flipColFin c) = c := by
  ext; dsimp [flipColFin]; omega

private def flipCell {N : ℕ} (x : Cell N) : Cell N :=
  (x.1, flipColFin x.2)

private lemma flipCell_adj {N : ℕ} {x y : Cell N} (h : Adjacent x y) :
    Adjacent (flipCell x) (flipCell y) := by
  simp only [Adjacent, flipCell, flipColFin, Nat.dist] at h ⊢
  have hx := x.2.2; have hy := y.2.2
  omega

private lemma isChain_map_flipCell {N : ℕ} (l : List (Cell N)) (h : l.IsChain Adjacent) :
    (l.map flipCell).IsChain Adjacent := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton _
    | cons b t' =>
      simp only [List.map_cons]
      have h1 := List.isChain_cons_cons.1 h
      exact List.isChain_cons_cons.2 ⟨flipCell_adj h1.1, ih h1.2⟩

private def flipPath {N : ℕ} (p : Path N) : Path N where
  cells := p.cells.map flipCell
  nonempty := by simp [p.nonempty]
  head_first_row := by
    rw [List.head_map]; exact p.head_first_row
  last_last_row := by
    rw [List.getLast_map]; exact p.last_last_row
  valid_move_seq := isChain_map_flipCell p.cells p.valid_move_seq

private def flipMonsterData {N : ℕ} (m : MonsterData N) : MonsterData N :=
  m.trans ⟨flipColFin, fun a b hab => by
    have := congrArg flipColFin hab
    simpa [flipColFin_invol] using this⟩

private lemma mem_flipMonsterCells {N : ℕ} (m : MonsterData N) (x : Cell N) :
    flipCell x ∈ m.monsterCells ↔ x ∈ (flipMonsterData m).monsterCells := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, Prod.ext ?_ ?_⟩
    · have h1 : (r : Fin (N + 2)) = (flipCell x).1 := congrArg Prod.fst hr
      exact h1
    · have h2 : m r = flipColFin x.2 := congrArg Prod.snd hr
      simp only [flipMonsterData, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
      rw [h2, flipColFin_invol]
  · rintro ⟨r, hr⟩
    refine ⟨r, Prod.ext ?_ ?_⟩
    · have h1 : (r : Fin (N + 2)) = x.1 := congrArg Prod.fst hr
      exact h1
    · have h2 : flipColFin (m r) = x.2 := congrArg Prod.snd hr
      dsimp [flipCell]
      rw [← h2, flipColFin_invol]

private lemma find?_map {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).find? p = (l.find? (fun a => p (f a))).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.find?_cons]
    cases p (f a) <;> simp [ih]

private lemma flipPath_firstMonster {N : ℕ} (p : Path N) (m : MonsterData N) :
    (flipPath p).firstMonster m = (p.firstMonster (flipMonsterData m)).map flipCell := by
  unfold Path.firstMonster
  simp only [flipPath, find?_map]
  congr 1
  congr 1
  funext x
  simp [mem_flipMonsterCells]

/-! ### Putting the 3-attempt winning strategy together -/

private def turboStrategy (N : ℕ) (hN : 2 ≤ N) : Strategy N :=
  fun {k} obs =>
    match k with
    | 0 => sweepRow1 N hN
    | 1 =>
      match obs 0 with
      | some (_, c₁) =>
        if h0 : c₁.1 = 0 then
          stairRightPath hN
        else if hlast : c₁.1 = N then
          flipPath (stairRightPath hN)
        else
          detourPath hN c₁ ⟨c₁.1 - 1, by omega⟩ (by simp [Nat.dist]; omega)
      | none => sweepRow1 N hN
    | _ + 2 =>
      match obs 0, obs 1 with
      | some (_, c₁), some x =>
        if h0 : c₁.1 = 0 then
          if hr : 2 ≤ x.1.1 ∧ x.1.1 ≤ N then
            escapeLeftPath hN x.1.1 hr.1 hr.2
          else sweepRow1 N hN
        else if hlast : c₁.1 = N then
          if hr : 2 ≤ x.1.1 ∧ x.1.1 ≤ N then
            flipPath (escapeLeftPath hN x.1.1 hr.1 hr.2)
          else sweepRow1 N hN
        else
          detourPath hN c₁ ⟨c₁.1 + 1, by omega⟩ (by simp [Nat.dist])
      | _, _ => sweepRow1 N hN

private lemma turboStrategy_wins (N : ℕ) (hN : 2 ≤ N) :
    (turboStrategy N hN).ForcesWinIn 3 := by
  intro m
  let s := turboStrategy N hN
  let c₁ : Fin (N + 1) := m (interiorRowOf 1 le_rfl (by omega))
  have hm1_cell : (⟨1, by omega⟩, c₁) ∈ m.monsterCells := ⟨interiorRowOf 1 le_rfl (by omega), rfl⟩
  have h1 : (s Fin.elim0).firstMonster m = some (⟨1, by omega⟩, c₁) := by
    simpa [s, turboStrategy] using sweepRow1_firstMonster hN m
  have hplay1 : s.play m 1 = Fin.snoc Fin.elim0 (some (⟨1, by omega⟩, c₁)) := by
    simp [Strategy.play, h1]
  have hobs1_0 : s.play m 1 0 = some (⟨1, by omega⟩, c₁) := by
    rw [hplay1]; rfl
  let o₂ := (s (s.play m 1)).firstMonster m
  have hplay2 : s.play m 2 = Fin.snoc (s.play m 1) o₂ := rfl
  have hobs2_0 : s.play m 2 0 = some (⟨1, by omega⟩, c₁) := by
    rw [hplay2]
    have h0eq : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
    rw [h0eq, Fin.snoc_castSucc]
    exact hobs1_0
  have hobs2_1 : s.play m 2 1 = o₂ := by
    rw [hplay2]
    have h1eq : (1 : Fin 2) = Fin.last 1 := rfl
    rw [h1eq, Fin.snoc_last]
  by_cases ho2 : o₂ = none
  · refine ⟨1, ?_⟩
    show s.play m 3 1 = none
    have h1eq : (1 : Fin 3) = Fin.castSucc (1 : Fin 2) := rfl
    rw [h1eq, Strategy.play, Fin.snoc_castSucc, hobs2_1, ho2]
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ho2
    refine ⟨2, ?_⟩
    show s.play m 3 2 = none
    have h2eq : (2 : Fin 3) = Fin.last 2 := rfl
    rw [h2eq, Strategy.play, Fin.snoc_last]
    have hs2 : s (s.play m 2) =
        if h0 : c₁.1 = 0 then
          if hr : 2 ≤ x.1.1 ∧ x.1.1 ≤ N then
            escapeLeftPath hN x.1.1 hr.1 hr.2
          else sweepRow1 N hN
        else if hlast : c₁.1 = N then
          if hr : 2 ≤ x.1.1 ∧ x.1.1 ≤ N then
            flipPath (escapeLeftPath hN x.1.1 hr.1 hr.2)
          else sweepRow1 N hN
        else
          detourPath hN c₁ ⟨c₁.1 + 1, by omega⟩ (by simp [Nat.dist]) := by
      dsimp only [s, turboStrategy]
      rw [hobs2_0, hobs2_1, hx]
    rw [hs2]
    by_cases h0 : c₁.1 = 0
    · rw [dif_pos h0]
      have hs1 : s (s.play m 1) = stairRightPath hN := by
        dsimp only [s, turboStrategy]; rw [hobs1_0]; simp [h0]
      have hsr : (stairRightPath hN).firstMonster m = some x := by
        rw [← hs1]; exact hx
      have hm1_0 : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ m.monsterCells := by
        have hc1eq : c₁ = ⟨0, by omega⟩ := Fin.ext h0
        rw [← hc1eq]; exact hm1_cell
      obtain ⟨hr2, hrN, hwin⟩ := escapeLeftPath_wins hN m hm1_0 hsr
      rw [dif_pos ⟨hr2, hrN⟩]
      exact hwin
    · rw [dif_neg h0]
      by_cases hlast : c₁.1 = N
      · rw [dif_pos hlast]
        have hs1 : s (s.play m 1) = flipPath (stairRightPath hN) := by
          dsimp only [s, turboStrategy]; rw [hobs1_0]; dsimp only; rw [dif_neg h0, dif_pos hlast]
        have hfsr : (flipPath (stairRightPath hN)).firstMonster m = some x := by
          rw [← hs1]; exact hx
        rw [flipPath_firstMonster] at hfsr
        cases hfm : (stairRightPath hN).firstMonster (flipMonsterData m) with
        | none => rw [hfm] at hfsr; simp at hfsr
        | some y =>
          rw [hfm] at hfsr
          simp only [Option.map_some, Option.some.injEq] at hfsr
          subst hfsr
          have hm1_flip : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ (flipMonsterData m).monsterCells := by
            rw [← mem_flipMonsterCells]
            have hfc : flipCell (N := N) (⟨1, by omega⟩, ⟨0, by omega⟩) = (⟨1, by omega⟩, c₁) := by
              exact Prod.ext rfl (Fin.ext (by simp [flipCell, flipColFin, hlast]))
            rw [hfc]; exact hm1_cell
          obtain ⟨hr2, hrN, hwin⟩ := escapeLeftPath_wins hN (flipMonsterData m) hm1_flip hfm
          dsimp only [flipCell]
          rw [dif_pos ⟨hr2, hrN⟩, flipPath_firstMonster, hwin]
          rfl
      · rw [dif_neg hlast]
        have hs1 : s (s.play m 1) =
            detourPath hN c₁ ⟨c₁.1 - 1, by omega⟩ (by simp [Nat.dist]; omega) := by
          dsimp only [s, turboStrategy]; rw [hobs1_0]; simp [h0, hlast]
        have hd1 : (detourPath hN c₁ ⟨c₁.1 - 1, by omega⟩ (by simp [Nat.dist]; omega)).firstMonster m =
            some x := by
          rw [← hs1]; exact hx
        have hd1_cases := detourPath_firstMonster hN m c₁ ⟨c₁.1 - 1, by omega⟩
          (by simp [Nat.dist]; omega) hm1_cell
        rcases hd1_cases with hnone | hsome
        · rw [hnone] at hd1; cases hd1
        · have hx_eq : x = (⟨2, by omega⟩, ⟨c₁.1 - 1, by omega⟩) := by
            rw [hsome] at hd1; exact Option.some.inj hd1.symm
          have hm2 : (⟨2, by omega⟩, ⟨c₁.1 - 1, by omega⟩) ∈ m.monsterCells := by
            rw [← hx_eq]
            exact (firstMonster_eq_some_elim _ _ hd1).1
          have hd2_cases := detourPath_firstMonster hN m c₁ ⟨c₁.1 + 1, by omega⟩
            (by simp [Nat.dist]) hm1_cell
          rcases hd2_cases with hwin | hhit
          · exact hwin
          · exfalso
            have hm2' : (⟨2, by omega⟩, ⟨c₁.1 + 1, by omega⟩) ∈ m.monsterCells :=
              (firstMonster_eq_some_elim _ _ hhit).1
            have hceq := monsterCells_unique_col m hm2 hm2' rfl
            have hv : c₁.1 - 1 = c₁.1 + 1 := congrArg Fin.val hceq
            omega

private lemma upper_bound : ∃ s : Strategy 2022, s.ForcesWinIn 3 :=
  ⟨turboStrategy 2022 (by omega), turboStrategy_wins 2022 (by omega)⟩

/--
Turbo the snail plays a game on a board with 2024 rows and 2023 columns. There are hidden monsters in 2022 of the cells. Initially, Turbo does not know where any of the monsters are, but he knows that there is exactly one monster in each row except the first row and the last row, and that each column contains at most one monster. Turbo makes a series of attempts to go from the first row to the last row. On each attempt, he chooses to start on any cell in the first row, then repeatedly moves to an adjacent cell sharing a common side. (He is allowed to return to a previously visited cell.) If he reaches a cell with a monster, his attempt ends and he is transported back to the first row to start a new attempt. The monsters do not move, and Turbo remembers whether or not each cell he has visited contains a monster. If he reaches any cell in the last row, his attempt ends and the game is over. Determine the minimum value of $n$ for which Turbo has a strategy that guarantees reaching the last row on the $n^{th}$ attempt or earlier, regardless of the locations of the monsters.
-/
theorem imo_2024_p5 : IsLeast {k | ∃ s : Strategy 2022, s.ForcesWinIn k} imo_2024_p5_solution := by
  constructor
  · exact upper_bound
  · rintro k ⟨s, hs⟩
    exact lower_bound s k hs
