import Mathlib

universe u

inductive Digraph.Walk {V : Type u} (G : Digraph V) : V → V → Type u
  | nil {u : V} (h : G.Adj u u) : Digraph.Walk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : Digraph.Walk G v w) : Digraph.Walk G u w
  deriving DecidableEq

structure Digraph.StronglyConnected {V : Type u} (G : Digraph V) : Prop where
  exists_walk ⦃u v : V⦄ (neq : u ≠ v) : Nonempty (Digraph.Walk G u v)

def Digraph.Walk.support {V : Type u} {G : Digraph V} {u v : V} : Digraph.Walk G u v → List V
  | .nil h => [u]
  | .cons _ p => u :: p.support

theorem brualdi_ch13_6_false :
    ¬ (∀ {V : Type} (T : Digraph V),
      T.StronglyConnected ↔ ∃ (u : V) (p : T.Walk u u), ∀ v : V, v ∈ p.support) := by
  intro h
  let T : Digraph Unit := ⟨fun _ _ => False⟩
  have hsc : T.StronglyConnected :=
    ⟨fun {u v} hne => absurd (Subsingleton.elim u v) hne⟩
  obtain ⟨u, p, _⟩ := (h T).1 hsc
  cases p with
  | nil h => exact h
  | cons h _ => exact h

theorem brualdi_ch13_6_false_complete_nat :
    ¬ (∀ {V : Type} (T : Digraph V),
      T.StronglyConnected ↔ ∃ (u : V) (p : T.Walk u u), ∀ v : V, v ∈ p.support) := by
  intro h
  let T : Digraph ℕ := ⟨fun _ _ => True⟩
  have hsc : T.StronglyConnected :=
    ⟨fun {u v} _ => ⟨Digraph.Walk.cons trivial (Digraph.Walk.nil trivial)⟩⟩
  obtain ⟨u, p, hcov⟩ := (h T).1 hsc
  let m : ℕ := p.support.foldr max 0 + 1
  have hm : m ∈ p.support := hcov m
  have hle : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro x hx; cases hx
    | cons a t ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih x hx) (le_max_right _ _)
  have := hle p.support m hm
  omega

#print axioms brualdi_ch13_6_false
#print axioms brualdi_ch13_6_false_complete_nat
