import Mathlib

universe u

structure IsTournament {V : Type u} (G : Digraph V) : Prop where
  irrefl : ∀ (u : V), ¬ G.Adj u u
  adj : ∀ (u v : V), u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u)

inductive Digraph.Walk {V : Type u} (G : Digraph V) : V → V → Type u
  | nil {u : V} (h : G.Adj u u) : Digraph.Walk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : Digraph.Walk G v w) : Digraph.Walk G u w
  deriving DecidableEq

structure Digraph.StronglyConnected {V : Type u} (G : Digraph V) : Prop where
  exists_walk ⦃u v : V⦄ (neq : u ≠ v) : Nonempty (Digraph.Walk G u v)

def Digraph.Walk.support {V : Type u} {G : Digraph V} {u v : V} : Digraph.Walk G u v → List V
  | .nil _ => [u]
  | .cons _ p => u :: p.support

def Digraph.Walk.IsPath {V : Type u} {G : Digraph V} {u v : V} (p : Digraph.Walk G u v) : Prop :=
  p.support.Nodup

structure Digraph.Walk.IsHamiltonianCycle
    {V : Type u} {G : Digraph V} {u : V} (p : Digraph.Walk G u u) : Prop where
  is_path : p.IsPath
  visit_all (v : V) : v ∈ p.support

/-- Formal disproof of unmodified `brualdi_ch13_9`:
`Digraph.Walk.nil` erroneously requires a self-loop `G.Adj u u`, so no irreflexive tournament
admits any walk; meanwhile on `V = PUnit`, the empty tournament is vacuously strongly connected,
refuting `T.StronglyConnected ↔ ∃ u (p : T.Walk u u), p.IsHamiltonianCycle`. -/
theorem brualdi_ch13_9_disproof :
    ¬ (∀ {V : Type} (T : Digraph V) (_ : IsTournament T),
      T.StronglyConnected ↔ ∃ (u : V) (p : T.Walk u u), p.IsHamiltonianCycle) := by
  intro H
  let T : Digraph PUnit := ⟨fun _ _ => False⟩
  have hT : IsTournament T :=
    { irrefl := fun _ h => h
      adj := fun u v hne => absurd (Subsingleton.elim u v) hne }
  have hsc : T.StronglyConnected :=
    ⟨fun {u v} hne => absurd (Subsingleton.elim u v) hne⟩
  obtain ⟨u, p, _⟩ := (H T hT).mp hsc
  cases p with
  | nil h => exact h
  | cons h _ => exact h

#print axioms brualdi_ch13_9_disproof
