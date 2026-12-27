import Mathlib

structure TwoConnected {V : Type*} (G : SimpleGraph V) : Prop where
  selfconnected : G.Connected
  remains_connected : ∀ x : V, ((⊤ : SimpleGraph.Subgraph G).deleteVerts {x}).coe.Connected

/-- Formal disproof of `combibench::brualdi_ch12_62`:
The statement omits `[Nonempty V]` (and `|V| ≥ 3`). On `V = Empty` with `G = ⊥`,
the RHS `∀ x : Empty, ...` holds vacuously, whereas `TwoConnected G` implies `G.Connected`
hence `Nonempty Empty`, contradiction. -/
theorem brualdi_ch12_62_disproof :
    ¬ (∀ {V : Type} (G : SimpleGraph V),
      TwoConnected G ↔ ∀ x : V, ∀ e ∈ G.edgeSet,
        ∃ G' : SimpleGraph.Subgraph G, x ∈ G'.verts ∧ e ∈ G'.edgeSet ∧ G'.coe.IsCycles) := by
  intro h
  have hiff := h (⊥ : SimpleGraph Empty)
  have hrhs : ∀ x : Empty, ∀ e ∈ (⊥ : SimpleGraph Empty).edgeSet,
      ∃ G' : SimpleGraph.Subgraph (⊥ : SimpleGraph Empty),
        x ∈ G'.verts ∧ e ∈ G'.edgeSet ∧ G'.coe.IsCycles := fun x => x.elim
  have h2c : TwoConnected (⊥ : SimpleGraph Empty) := hiff.mpr hrhs
  exact IsEmpty.false h2c.selfconnected.nonempty.some

#print axioms brualdi_ch12_62_disproof
