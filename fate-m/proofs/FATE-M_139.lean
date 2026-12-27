import Mathlib

/--
Prove that if $G$ is a group and has exactly one subgroup $H$ of order $n$,
then $H$ is a normal subgroup of $G$.s
-/
theorem normal_of_card_eq_unique {G : Type*} [Group G] {H : Subgroup G}
    (hH : ∀ K : Subgroup G, (Nat.card K = Nat.card H) → (K = H)) : H.Normal := by
  refine ⟨fun n hn g => ?_⟩
  let e : G ≃* G := MulAut.conj g
  let K : Subgroup G := H.map e.toMonoidHom
  have hinj : Function.Injective e.toMonoidHom := e.injective
  have hcard : Nat.card K = Nat.card H := by
    exact (Nat.card_congr (H.equivMapOfInjective e.toMonoidHom hinj).toEquiv).symm
  have hKH : K = H := hH K hcard
  have hnK : e n ∈ K := ⟨n, hn, rfl⟩
  rw [hKH] at hnK
  simpa [e, MulAut.conj_apply] using hnK
