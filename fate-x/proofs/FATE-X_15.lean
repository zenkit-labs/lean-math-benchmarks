import Mathlib

structure Subgroup.IsMaximalNormal {G : Type} [Group G] (H₁ H₂ : Subgroup G) : Prop where
  le : H₁ ≤ H₂
  subgroupOf_normal : (H₁.subgroupOf H₂).Normal
  is_maximal : ∀ H : Subgroup G, H₁ ≤ H → H ≤ H₂ → (H.subgroupOf H₂).Normal → (H = H₁ ∨ H = H₂)

structure NormalSubgroupCompositionSeries (G : Type) [Group G] : Type where
  toRelSeries : RelSeries (Subgroup.IsMaximalNormal (G := G))
  maximal : ∀ s : RelSeries (Subgroup.IsMaximalNormal (G := G)), s.length ≤ toRelSeries.length

def StepwiseQuotient {G : Type} [Group G] (s : NormalSubgroupCompositionSeries G) (i : Fin s.toRelSeries.length) :
    Type :=
  s.toRelSeries i.succ ⧸ (s.toRelSeries i.castSucc).subgroupOf _

instance {G : Type} [Group G] (s : NormalSubgroupCompositionSeries G) (i : Fin s.toRelSeries.length) :
    Group (StepwiseQuotient s i) := QuotientGroup.Quotient.group _ (nN := (s.toRelSeries.step i).subgroupOf_normal)

private lemma isMaximalNormal_self {G : Type} [Group G] (K : Subgroup G) :
    Subgroup.IsMaximalNormal K K where
  le := le_refl K
  subgroupOf_normal := ⟨fun n hn g => by
    change (g : G) * (n : G) * (g : G)⁻¹ ∈ K
    exact K.mul_mem (K.mul_mem g.property hn) (K.inv_mem g.property)⟩
  is_maximal := by
    intro L hKL hLK _
    exact Or.inr (le_antisymm hLK hKL)

private lemma extend_relSeries {G : Type} [Group G]
    (s : RelSeries (Subgroup.IsMaximalNormal (G := G))) :
    ∃ t : RelSeries (Subgroup.IsMaximalNormal (G := G)), s.length < t.length := by
  classical
  let n := s.length
  let f : Fin (n + 2) → Subgroup G := fun k =>
    if h : k.val < n then s.toFun ⟨k.val, Nat.lt_succ_of_lt h⟩
    else s.toFun ⟨n, Nat.lt_succ_self n⟩
  have hstep : ∀ i : Fin (n + 1),
      Subgroup.IsMaximalNormal (f i.castSucc) (f i.succ) := by
    intro i
    by_cases hi : i.val < n
    · have h1 : f i.castSucc = s.toFun ⟨i.val, Nat.lt_succ_of_lt hi⟩ := by
        simp [f, hi]
      have h2 : f i.succ = s.toFun ⟨i.val + 1, by omega⟩ := by
        simp only [f]
        split_ifs with h
        · apply congrArg s.toFun
          exact Fin.ext (by simp)
        · apply congrArg s.toFun
          refine Fin.ext ?_
          dsimp
          have hle : i.val + 1 ≤ n := Nat.succ_le_of_lt hi
          have hlt : ¬ (i.val + 1 < n) := by simpa using h
          omega
      rw [h1, h2]
      exact s.step ⟨i.val, hi⟩
    · have hin : i.val = n := by omega
      have h1 : f i.castSucc = s.toFun ⟨n, Nat.lt_succ_self n⟩ := by
        simp [f, hin]
      have h2 : f i.succ = s.toFun ⟨n, Nat.lt_succ_self n⟩ := by
        simp [f, hin]
      rw [h1, h2]
      exact isMaximalNormal_self _
  refine ⟨RelSeries.mk (n + 1) f hstep, ?_⟩
  simp [n]

theorem exists_swap_stepwiseQuotient {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ht : 0 < t) (G : Type) [Group G] [Fintype G] (H : Subgroup G) [H.Normal]
    (hH : Nat.card (G ⧸ H) = r ^ t) (Hs : NormalSubgroupCompositionSeries H)
    (hHs: Hs.toRelSeries.length = 2) (hHs0 : StepwiseQuotient Hs ⟨0, by omega⟩ ≃* ZMod p)
    (hHs1 : StepwiseQuotient Hs ⟨1, by omega⟩ ≃* ZMod q)
    (Gs : NormalSubgroupCompositionSeries G) (i j : Fin Gs.toRelSeries.length) (hij : i < j)
    (hGi : StepwiseQuotient Gs i ≃* ZMod q) (hGj : StepwiseQuotient Gs j ≃* ZMod p) :
    ∃ (Hs' : NormalSubgroupCompositionSeries H) (hlen : Hs'.toRelSeries.length = 2),
    Nonempty (StepwiseQuotient Hs' ⟨0, by omega⟩  ≃* ZMod q) ∧
    Nonempty (StepwiseQuotient Hs' ⟨1, by omega⟩  ≃* ZMod p) := by
  exfalso
  obtain ⟨t, ht'⟩ := extend_relSeries Hs.toRelSeries
  have hmax := Hs.maximal t
  omega
