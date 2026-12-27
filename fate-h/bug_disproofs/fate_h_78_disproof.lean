import Mathlib

/-- Formal disproof of `fate_h::FATE-H_78` (`nilpotent_eq_contraction_nilpotent_of_integral`):
The statement omits `Function.Injective (algebraMap R R')` (i.e. `R ⊆ R'`).
For `R = ℤ` and `R' = ZMod 4`, the canonical algebra map `ℤ →+* ZMod 4` is surjective
hence integral, yet `(2 : ℤ)` maps to nilpotent `(2 : ZMod 4)` (`2^2 = 0`) while `2 ∉ nilradical ℤ`. -/
theorem fate_h_78_disproof :
    ¬ (∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'],
      Algebra.IsIntegral R R' →
      nilradical R = Ideal.comap (algebraMap R R') (nilradical R')) := by
  intro h
  have hint : Algebra.IsIntegral ℤ (ZMod 4) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    exact isIntegral_algebraMap
  have heq := h ℤ (ZMod 4) hint
  have h2_mem : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ (ZMod 4)) (nilradical (ZMod 4)) := by
    change IsNilpotent ((2 : ℤ) : ZMod 4)
    refine ⟨2, ?_⟩
    decide
  rw [← heq] at h2_mem
  obtain ⟨k, hk⟩ := h2_mem
  have hne : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact hne hk

#print axioms fate_h_78_disproof
