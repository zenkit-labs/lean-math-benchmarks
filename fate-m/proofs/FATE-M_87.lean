import Mathlib

/--
If $f: G \rightarrow H$ is a homomorphism and if $(|G|,|H|)=1$, prove that $f(x)=1$ for all $x \in G$.
-/
theorem forall_coe_one_of_card_coprime {G H : Type*} [Group G] [Group H] (f : G →* H) [Fintype G] [Fintype H]
    (h : (Fintype.card G).Coprime (Fintype.card H)) : ∀ x : G, f x = 1 := by
  intro x
  have h1 : orderOf (f x) ∣ Fintype.card G :=
    (orderOf_map_dvd f x).trans (orderOf_dvd_card (x := x))
  have h2 : orderOf (f x) ∣ Fintype.card H := orderOf_dvd_card (x := f x)
  have h3 : orderOf (f x) ∣ Nat.gcd (Fintype.card G) (Fintype.card H) :=
    Nat.dvd_gcd h1 h2
  rw [h.gcd_eq_one] at h3
  exact (orderOf_eq_one_iff).mp (Nat.dvd_one.mp h3)
