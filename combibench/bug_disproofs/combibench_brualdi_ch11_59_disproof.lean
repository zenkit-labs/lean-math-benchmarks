import Mathlib

open SimpleGraph

/-- Formal disproof of `brualdi_ch11_59`: removing an edge from a tree on `V`
cannot yield two trees `T1, T2 : SimpleGraph V` on the SAME full vertex set `V`
(for `V = Fin 2`, `T = ⊤`, `e = s(0, 1)`, `T.edgeSet \ {e} = ∅` so `T1` has no edges
and cannot be connected on `Fin 2`). -/
theorem brualdi_ch11_59_disproof :
    ¬ (∀ {V : Type} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) (_ : IsTree T) (e : Sym2 V) (_ : e ∈ T.edgeSet),
      ∃ (T1 T2 : SimpleGraph V), IsTree T1 ∧ IsTree T2 ∧
      T1.edgeSet ∪ T2.edgeSet = T.edgeSet \ {e} ∧
      Disjoint (T1.support) (T2.support)) := by
  intro H
  let T : SimpleGraph (Fin 2) := ⊤
  have hTconn : T.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact Reachable.refl _
    · exact Adj.reachable h
  have hTacyc : T.IsAcyclic := by
    intro v p hp
    have hlen := hp.three_le_length
    have hnodup := hp.support_nodup
    have hcard : p.support.tail.length ≤ Fintype.card (Fin 2) := by
      simpa using hnodup.length_le_card
    have hsl : p.support.length = p.length + 1 := p.length_support
    have htl : p.support.tail.length = p.length := by
      rw [List.length_tail, hsl]; omega
    have : Fintype.card (Fin 2) = 2 := by simp
    omega
  have hT : IsTree T := ⟨hTconn, hTacyc⟩
  have he : s((0 : Fin 2), (1 : Fin 2)) ∈ T.edgeSet := by simp [T]
  obtain ⟨T1, T2, hT1, -, hU, -⟩ := H T hT s(0, 1) he
  have hempty : T.edgeSet \ {s((0 : Fin 2), (1 : Fin 2))} = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> simp [T]
  rw [hempty] at hU
  have hT1empty : T1.edgeSet = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have : x ∈ T1.edgeSet ∪ T2.edgeSet := Or.inl hx
    rw [hU] at this
    exact this
  obtain ⟨w⟩ := hT1.isConnected.preconnected (0 : Fin 2) (1 : Fin 2)
  cases w with
  | @cons _ u _ hadj _ =>
    have : s((0 : Fin 2), u) ∈ T1.edgeSet := hadj
    rw [hT1empty] at this
    exact this

#print axioms brualdi_ch11_59_disproof
