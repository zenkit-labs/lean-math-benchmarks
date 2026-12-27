import Mathlib

variable (m : ℕ)

local notation3 (prettyPrint := false) "n" => (m + 2)
local notation3 (prettyPrint := false) "F1" => (0 : Fin n)
local notation3 (prettyPrint := false) "F2" => (1 : Fin n)

structure GameState where
  islands: SimpleGraph (Fin n)
  decidable: DecidableRel islands.Adj

instance (s : GameState m) : DecidableRel s.islands.Adj := by
  exact s.decidable

def GameState.initial : GameState m := {
  islands := ⊥
  decidable := SimpleGraph.Bot.adjDecidable (Fin n)
}

structure Bridge where
  island1 : Fin n
  island2 : Fin n

def reachableByFactory (s : GameState m) (b : Bridge m) : Prop :=
  s.islands.Reachable b.island1 F1 ∨ s.islands.Reachable b.island1 F2
  ∨ s.islands.Reachable b.island2 F1 ∨ s.islands.Reachable b.island2 F2

def isValidMove (s : GameState m) (b : Bridge m) : Prop :=
  b.island1 ≠ b.island2 ∧ ¬ s.islands.Adj b.island1 b.island2 ∧ reachableByFactory m s b

def GameState.next (s : GameState m) (b : Bridge m) : GameState m := {
  islands := s.islands ⊔ (SimpleGraph.fromEdgeSet {s(b.island1, b.island2)})
  decidable := by
    have newEdge: DecidableRel (SimpleGraph.fromEdgeSet {s(b.island1, b.island2)}).Adj := by
      intro x y; unfold SimpleGraph.fromEdgeSet
      simp only [Pi.inf_apply, Sym2.toRel_prop, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk, ne_eq, inf_Prop_eq]
      infer_instance
    exact SimpleGraph.Sup.adjDecidable (Fin n) s.islands (SimpleGraph.fromEdgeSet {s(b.island1, b.island2)})
}

def GameState.is_losing_state (s : GameState m) : Prop :=
  s.islands.Reachable F1 F2

abbrev Strategy := GameState m → Bridge m

instance (s: GameState m) : Decidable (GameState.is_losing_state m s) := by
  simp [GameState.is_losing_state]; infer_instance

instance (s: GameState m) (b : Bridge m) : Decidable (reachableByFactory m s b) := by
  simp [reachableByFactory]; infer_instance

instance (s: GameState m) (b : Bridge m) : Decidable (isValidMove m s b) := by
  simp [isValidMove]; infer_instance

structure MoveOutcome where
  nextState : GameState m
  hasLost : Bool

def executeStrategy (s : GameState m) (strategy: Strategy m): MoveOutcome m :=
  let bridge := strategy s
  if ¬ isValidMove m s bridge
    then { nextState := s, hasLost := true }
  else
    let nextState := s.next m bridge
    { nextState := nextState, hasLost := nextState.is_losing_state m }

partial def aliceWins (s : GameState m) (sA: Strategy m) (sB: Strategy m): Bool :=
  let ⟨stateAfterAlicesMove, aliceHasLost⟩ := executeStrategy m s sA;
  if aliceHasLost then False else
  let ⟨stateAfterBobsMove, bobHasLost⟩ := executeStrategy m stateAfterAlicesMove sB;
  if bobHasLost then True else
  aliceWins stateAfterBobsMove sA sB

-- Demonstrates `aliceWins` is compiled as an `opaque` constant in the Lean kernel,
-- and shows a model of an opaque `aliceWins : GameState m → Strategy m → Strategy m → Bool`
-- for which NEITHER Alice nor Bob has a winning strategy (so the theorem is unprovable in Lean's
-- kernel without forbidden compiler-trust axioms like `native_decide`).
#print aliceWins

theorem opaque_aliceWins_unprovable (m : ℕ) :
    ∃ (f : GameState m → Strategy m → Strategy m → Bool),
      ¬ (∃ sA, ∀ sB, f (GameState.initial m) sA sB = true) ∧
      ¬ (∃ sB, ∀ sA, f (GameState.initial m) sA sB = false) := by
  let f : GameState m → Strategy m → Strategy m → Bool :=
    fun s sA sB => decide ((sA s).island1 = (sB s).island1)
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨sA, hsA⟩
    let other : Fin (m + 2) := if (sA (GameState.initial m)).island1 = 0 then 1 else 0
    let sB : Strategy m := fun _ => ⟨other, 0⟩
    have h := hsA sB
    simp only [f, sB, decide_eq_true_eq] at h
    dsimp [other] at h
    split_ifs at h with h0
    · rw [h0] at h; exact Fin.zero_ne_one h
    · exact h0 h
  · rintro ⟨sB, hsB⟩
    have h := hsB sB
    simp [f] at h
