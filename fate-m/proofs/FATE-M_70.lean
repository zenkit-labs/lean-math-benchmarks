import Mathlib

open Classical

/--
Let $R$ be a finite ring, and consider its additive group and its group of units.
Show that these two groups cannot be isomorphic.
-/
theorem not_mulEquiv_units {R : Type} [Fintype R] [Ring R] (h1 : Nontrivial R) :
    (Multiplicative R ≃* Rˣ) → False := by
  intro e
  haveI : Nontrivial R := h1
  have hcard : Fintype.card Rˣ = Fintype.card R := by
    exact (Fintype.card_congr e.toEquiv).symm.trans
      (Fintype.card_congr (Multiplicative.ofAdd (α := R))).symm
  let f : Rˣ → R := fun u => (u : R)
  have hf : Function.Injective f := by
    intro u v h
    ext
    exact h
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf, hcard⟩
  rcases hbij.2 0 with ⟨u, hu⟩
  exact Units.ne_zero u hu
