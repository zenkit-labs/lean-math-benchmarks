import Mathlib

open Polynomial

theorem not_irreducible_iff_finrank_lt {E E': Type} [Field E] [CharZero E] [Field E'] [Algebra E E'] {q : ℕ}
    [Fact q.Prime] {b : E} (hb : b ≠ 0) (not_pow : ∀ c : E, c ^ q ≠ b) {a : E'}
    (ha : a ^ q = algebraMap E E' b) (haE : ⊤ = IntermediateField.adjoin E {a}) :
    ¬ Irreducible (X ^ q - C b) ↔ Module.finrank E E' < q := by
  classical
  let f : E[X] := X ^ q - C b
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have hqne : q ≠ 0 := hqpos.ne'
  have hf_eval : aeval a f = 0 := by
    simp [f, ha]
  have hf_monic : f.Monic := by
    simpa [f] using monic_X_pow_sub_C (n := q) (a := b) hqne
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hdvd : minpoly E a ∣ f := minpoly.dvd E a hf_eval
  have hint : IsIntegral E a := ⟨f, hf_monic, by simpa [aeval_def] using hf_eval⟩
  have hmin_monic : (minpoly E a).Monic := minpoly.monic hint
  have hmin_deg_le : (minpoly E a).natDegree ≤ q := by
    have := Polynomial.natDegree_le_of_dvd hdvd hf_ne
    simpa [f, natDegree_X_pow_sub_C, hqne] using this
  have hfin_ad := IntermediateField.adjoin.finrank hint
  have hfin : Module.finrank E E' = (minpoly E a).natDegree := by
    rw [← (IntermediateField.topEquiv (F := E) (E := E')).toLinearEquiv.finrank_eq]
    rw [haE]
    exact hfin_ad
  rw [hfin]
  constructor
  · intro hnirr
    by_contra hge
    have hqle : q ≤ (minpoly E a).natDegree := Nat.le_of_not_lt hge
    have hdegeq : (minpoly E a).natDegree = q := le_antisymm hmin_deg_le hqle
    have hmin_eq' : f = minpoly E a := by
      apply eq_of_monic_of_dvd_of_natDegree_le hmin_monic hf_monic hdvd
      simp [f, natDegree_X_pow_sub_C, hqne, hdegeq]
    have hmin_eq : minpoly E a = f := hmin_eq'.symm
    have hirr : Irreducible f := by
      rw [← hmin_eq]
      exact minpoly.irreducible hint
    exact hnirr hirr
  · intro hlt
    intro hirr
    have hmin_eq : minpoly E a = f :=
      (minpoly.eq_of_irreducible_of_monic hirr hf_eval hf_monic).symm
    have : (minpoly E a).natDegree = q := by
      rw [hmin_eq]
      simp [f, natDegree_X_pow_sub_C, hqne]
    omega
