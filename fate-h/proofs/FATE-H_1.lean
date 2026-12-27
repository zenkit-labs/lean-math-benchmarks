import Mathlib

/- Prove that if $H$ is a subgroup of $G$ of index $n$, then there is a normal subgroup $K$ of $G$
such that $K\leq H$ and $[G:K]\leq n!$-/
theorem subgroup_normal_index_le_factorial {G : Type} [Group G] {n : ℕ} (hn : n ≠ 0) 
    (H : Subgroup G) (hH : H.index = n) :
    ∃ K : Subgroup G, K.Normal ∧ K ≤ H ∧ K.index ≠ 0 ∧ K.index ≤ n.factorial := by
  let X := G ⧸ H
  have hcardXne : Nat.card X ≠ 0 := by
    rw [← Subgroup.index_eq_card H, hH]
    exact hn
  have hFinX : Finite X := (Nat.card_ne_zero.mp hcardXne).2
  letI : Fintype X := Fintype.ofFinite X
  classical
  let φ : G →* Equiv.Perm X := MulAction.toPermHom G X
  let K : Subgroup G := φ.ker
  have hKnormal : K.Normal := inferInstance
  have hKle : K ≤ H := by
    rw [show K = H.normalCore by exact (Subgroup.normalCore_eq_ker H).symm]
    exact Subgroup.normalCore_le H
  have hcardX : Fintype.card X = n := by
    rw [Fintype.card_eq_nat_card, ← Subgroup.index_eq_card H, hH]
  have hcardP : Nat.card (Equiv.Perm X) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcardX]
  let f : G ⧸ K →* Equiv.Perm X := QuotientGroup.kerLift φ
  have hf : Function.Injective f := QuotientGroup.kerLift_injective φ
  have hFinP : Finite (Equiv.Perm X) := inferInstance
  have hFinQ : Finite (G ⧸ K) := Finite.of_injective f hf
  have hindexNe : K.index ≠ 0 := by
    rw [Subgroup.index_eq_card K]
    exact Nat.card_ne_zero.mpr ⟨⟨(1 : G ⧸ K)⟩, hFinQ⟩
  have hindexLe : K.index ≤ n.factorial := by
    rw [Subgroup.index_eq_card K]
    calc
      Nat.card (G ⧸ K) ≤ Nat.card (Equiv.Perm X) :=
        Nat.card_le_card_of_injective f hf
      _ = n.factorial := hcardP
  exact ⟨K, hKnormal, hKle, hindexNe, hindexLe⟩
