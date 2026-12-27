import Mathlib

/--
Prove that $|\operatorname{Aut}(Z/pZ)|=p-1$.
-/
theorem ZMod.addAut_card_eq_prime_sub_one {p : ℕ} [Fact p.Prime] :
    Nat.card (AddAut (ZMod p)) = p - 1 := by
  calc
    Nat.card (AddAut (ZMod p)) = Nat.card ((ZMod p)ˣ) :=
      Nat.card_congr (ZMod.AddAutEquivUnits (n := p)).toEquiv
    _ = Fintype.card ((ZMod p)ˣ) := Nat.card_eq_fintype_card
    _ = p - 1 := ZMod.card_units p
