import Mathlib

/--
Counterexample showing that the formalized statement of FATE-M_131 is FALSE:
the formalization wrote `Subgroup.center G` ($Z(G)$) instead of `Subgroup.centralizer (H : Set G)` ($C_G(H)$).
Take $G = S_3 = \text{Equiv.Perm (Fin 3)}$ and $H = \langle (0\ 1) \rangle$.
Then $|H| = 2$, $(0\ 1) \in N_G(H)$, but $(0\ 1) \notin Z(G)$.
-/
theorem fate_m_131_counterexample :
    ¬ (∀ {G : Type} [Group G] (H : Subgroup G), Nat.card H = 2 →
      (Subgroup.center G) = (Subgroup.normalizer H)) := by
  intro hfor
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers s
  have hcard : Nat.card H = 2 := by
    rw [Nat.card_zpowers]
    have hs1 : s ≠ 1 := by
      intro h1
      have := Equiv.Perm.ext_iff.mp h1 0
      simp [s] at this
    have hs2 : s ^ 2 = 1 := by
      rw [sq]
      exact Equiv.swap_mul_self 0 1
    exact orderOf_eq_prime hs2 hs1
  have heq := hfor H hcard
  have hs_norm : s ∈ Subgroup.normalizer H := Subgroup.le_normalizer (Subgroup.mem_zpowers s)
  have hs_center : s ∈ Subgroup.center (Equiv.Perm (Fin 3)) := heq ▸ hs_norm
  have hcomm := Subgroup.mem_center_iff.mp hs_center (Equiv.swap 0 2)
  have h0 := Equiv.Perm.ext_iff.mp hcomm 0
  simp [s] at h0
  exact absurd h0 (by decide)

#print axioms fate_m_131_counterexample
