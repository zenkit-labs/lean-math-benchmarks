import Mathlib

open SimpleGraph BigOperators Classical

variable (n : ℕ) {V : Type*} (G : SimpleGraph V)

def SimpleGraph.IsDominatingSet (D : Set V) : Prop :=
  ∀ v : V, ¬ (v ∈ D) →  ∃ u ∈ D, G.Adj u v

lemma IsDominatingSet.univ : G.IsDominatingSet Set.univ := by simp [IsDominatingSet]

noncomputable def SimpleGraph.eDominationNum : ℕ∞ := iInf (fun s ↦ if
  (G.IsDominatingSet s) then s.card else ⊤ : (Finset V) → ℕ∞)

noncomputable def SimpleGraph.dominationNum : ℕ := G.eDominationNum.toNat

abbrev Q_3 := (pathGraph 2) □ (pathGraph 2) □ (pathGraph 2)

abbrev brualdi_ch12_37_solution : ℕ := 2

private abbrev cubeV := ((Fin 2 × Fin 2) × Fin 2)

private lemma cube_singleton_not_dom (u : cubeV) :
    ¬ Q_3.IsDominatingSet ({u} : Finset cubeV) := by
  intro h
  rcases u with ⟨⟨a, b⟩, c⟩
  let v : cubeV := (((1 - a, 1 - b), 1 - c))
  have hvu : v ≠ ((a, b), c) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [v]
  have hnotmem : v ∉ ({((a, b), c)} : Finset cubeV) := by
    simpa [Finset.mem_singleton] using hvu
  have hdom := h v hnotmem
  rcases hdom with ⟨w, hw, hadj⟩
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
  subst w
  have hnv : ¬ Q_3.Adj ((a, b), c) v := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [Q_3, SimpleGraph.boxProd_adj, pathGraph_adj, v]
  exact hnv hadj

private lemma cube_empty_not_dom :
    ¬ Q_3.IsDominatingSet (∅ : Finset cubeV) := by
  intro h
  have := h (((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2)) (by simp)
  simp at this

private lemma cube_dom_card_ge_two (s : Finset cubeV) :
    Q_3.IsDominatingSet s → 2 ≤ s.card := by
  intro hs
  by_contra hlt
  have hle : s.card ≤ 1 := by omega
  interval_cases hc : s.card
  · have hs0 : s = ∅ := Finset.card_eq_zero.mp hc
    subst hs0
    exact cube_empty_not_dom hs
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
    exact cube_singleton_not_dom u hs

private lemma cube_two_dom :
    Q_3.IsDominatingSet ({(((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2)),
                          (((1 : Fin 2), (1 : Fin 2)), (1 : Fin 2))} : Finset cubeV) := by
  intro v hv
  rcases v with ⟨⟨a, b⟩, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Q_3, SimpleGraph.boxProd_adj, pathGraph_adj] at hv ⊢

private lemma cube_two_card :
    ({(((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2)),
      (((1 : Fin 2), (1 : Fin 2)), (1 : Fin 2))} : Finset cubeV).card = 2 := by
  decide

private lemma cube_eDominationNum : Q_3.eDominationNum = (2 : ℕ∞) := by
  unfold SimpleGraph.eDominationNum
  apply le_antisymm
  · refine le_trans (iInf_le _ ({(((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2)),
                          (((1 : Fin 2), (1 : Fin 2)), (1 : Fin 2))} : Finset cubeV)) ?_
    rw [if_pos cube_two_dom, cube_two_card]
    norm_num
  · refine le_iInf ?_
    intro s
    by_cases hs : Q_3.IsDominatingSet s
    · simp only [if_pos hs]
      exact ENat.coe_le_coe.mpr (cube_dom_card_ge_two s hs)
    · simp only [if_neg hs]
      exact le_top

theorem brualdi_ch12_37 : Q_3.dominationNum = brualdi_ch12_37_solution:= by
  unfold SimpleGraph.dominationNum
  rw [cube_eDominationNum]
  norm_num [brualdi_ch12_37_solution]
