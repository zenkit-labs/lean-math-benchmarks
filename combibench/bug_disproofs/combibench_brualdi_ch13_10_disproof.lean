import Mathlib

universe u

structure IsTournament {V : Type u} (G : Digraph V) : Prop where
  irrefl : ∀ (u : V), ¬ G.Adj u u
  adj : ∀ (u v : V), u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u)

inductive Digraph.Walk {V : Type u} (G : Digraph V) : V → V → Type u
  | nil {u : V} (h : G.Adj u u) : Digraph.Walk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : Digraph.Walk G v w) : Digraph.Walk G u w
  deriving DecidableEq

def Digraph.Walk.support {V : Type u} {G : Digraph V} {u v : V} : Digraph.Walk G u v → List V
  | .nil _ => [u]
  | .cons _ p => u :: p.support

def Digraph.Walk.IsPath {V : Type u} {G : Digraph V} {u v : V} (p : Digraph.Walk G u v) : Prop :=
  p.support.Nodup

def Digraph.Walk.length {V : Type u} {G : Digraph V} {u v : V} : Digraph.Walk G u v → ℕ
  | .nil _ => 0
  | .cons _ p => 1 + p.length

/-- Formal disproof of `combibench::brualdi_ch13_10`:
`Digraph.Walk.nil` requires a self-loop `G.Adj u u`, contradicting `IsTournament.irrefl`.
Hence on `V = PUnit` with the empty tournament `T`, no walk `T.Walk u x` exists at all. -/
theorem brualdi_ch13_10_disproof :
    ¬ (∀ {V : Type} (T : Digraph V) (_ : IsTournament T),
      ∃ (u : V), ∀ (x : V), ∃ (p : T.Walk u x), p.IsPath ∧ p.length ≤ 2) := by
  intro h
  let T : Digraph PUnit := ⟨fun _ _ => False⟩
  have hT : IsTournament T := ⟨fun _ hf => hf, fun u v huv => (huv (Subsingleton.elim u v)).elim⟩
  obtain ⟨u, hu⟩ := h T hT
  obtain ⟨p, _⟩ := hu u
  cases p with
  | nil hloop => exact hloop
  | cons hadj _ => exact hadj

#print axioms brualdi_ch13_10_disproof
