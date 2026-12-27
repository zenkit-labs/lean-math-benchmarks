import Mathlib

abbrev Site := Fin 20 × Fin 20

def Site.asPoint (s : Site) : EuclideanSpace ℝ (Fin 2) :=
  fun x => if x = 0 then (s.1.val + 1) else (s.2.val + 1)

inductive State
  | red
  | blue
  | unoccupied

abbrev Game := Site → State

def initialGame : Game := fun _ => State.unoccupied

def valid_Amy_move (x : Site) (g : Game) : Prop :=
  g x = State.unoccupied ∧
  ∀ y, g y = State.red → dist x.asPoint y.asPoint ≠ √5

def valid_Ben_move (x : Site) (g : Game) : Prop :=
  g x = State.unoccupied

def AmyStrategy := Π (g : Game), Option ((x : Site) ×' valid_Amy_move x g)

def Game.updateAccordingToAmyStrategy (g : Game) (s : AmyStrategy) : Option Game :=
  (s g) >>= fun p => .some <| Function.update g p.1 .red

def BenStrategy := Π (g : Game), Option ((x : Site) ×' valid_Ben_move x g)

def Game.updateAccordingToBenStrategy (g : Game) (s : BenStrategy) : Option Game :=
  (s g) >>= fun p => .some <| Function.update g p.1 .blue

def updateOneTurn (a : AmyStrategy) (b : BenStrategy) (g : Game) : Option Game :=
  g.updateAccordingToAmyStrategy a >>= fun g' => g'.updateAccordingToBenStrategy b

def updateGame (a : AmyStrategy) (b : BenStrategy) (g : Game) : ℕ → Option Game
  | 0 => .some g
  | (n + 1) => updateOneTurn a b g >>= (updateGame a b · n)

def CanPlaceKRedStones (a : AmyStrategy) (b : BenStrategy) : ℕ → Prop
  | 0 => True
  | n+1 =>
    ∃ (h : updateGame a b initialGame n |>.isSome),
      a ((updateGame a b initialGame n).get h) |>.isSome

-- Formalization bug proof:
-- Because BenStrategy is `Π (g : Game), Option ((x : Site) ×' valid_Ben_move x g)` without
-- requiring Ben to return `some` whenever a valid move exists, Ben can choose `fun _ => none`.
-- Then for EVERY AmyStrategy `a` and EVERY `k ≥ 2`, `CanPlaceKRedStones a (fun _ => none) k` is False.
-- In particular, for the true mathematical answer `100`, the formalized theorem is FALSE.

theorem imo_2018_p4_formalization_bug_all_ge_2 (k : ℕ) (hk : 2 ≤ k) :
    ¬ (∃ a : AmyStrategy, ∀ b : BenStrategy, CanPlaceKRedStones a b k) := by
  rintro ⟨a, ha⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let bNone : BenStrategy := fun _ => none
  have h := ha bNone
  rcases h with ⟨hSome, _⟩
  have hturn : updateOneTurn a bNone initialGame = none := by
    unfold updateOneTurn Game.updateAccordingToBenStrategy
    cases initialGame.updateAccordingToAmyStrategy a <;> rfl
  have hgame : updateGame a bNone initialGame (m + 1) = none := by
    simp [updateGame, hturn]
  rw [hgame] at hSome
  exact Bool.false_ne_true hSome

theorem imo_2018_p4_false_for_100 :
    ¬ ((∃ a : AmyStrategy, ∀ b : BenStrategy, CanPlaceKRedStones a b 100) ∧
       (∀ a : AmyStrategy, ∃ b : BenStrategy, ¬ CanPlaceKRedStones a b (100 + 1))) := by
  rintro ⟨h1, _⟩
  exact imo_2018_p4_formalization_bug_all_ge_2 100 (by omega) h1
