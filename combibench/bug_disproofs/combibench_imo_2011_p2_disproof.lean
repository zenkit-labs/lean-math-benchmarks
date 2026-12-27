import Mathlib

open EuclideanGeometry Real Filter

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩

variable {n} [Fintype n] [DecidableEq n]

-- The value of the following doesn't matter. All that matters is that it exists
noncomputable instance : Module.Oriented ℝ (EuclideanSpace ℝ n) n where
  positiveOrientation := (Pi.basisFun ℝ n).orientation

structure IsWindmillProcess (S : Set (EuclideanSpace ℝ (Fin 2)))
    (f : ℕ → EuclideanSpace ℝ (Fin 2)) where
  forall_mem n : f n ∈ S
  oangle_le_oangle n x : x ∈ S →
    toIocMod two_pi_pos 0 (oangle (f n) (f (n + 1)) (f (n + 2))).toReal
      ≤ toIocMod two_pi_pos 0 (oangle (f n) (f (n + 1)) x).toReal

theorem imo_2011_p2_is_false :
    ¬ (∀ (l : List (EuclideanSpace ℝ (Fin 2))),
      l.Triplewise (¬ Collinear ℝ {·, ·, ·}) →
      ∃ f : ℕ → EuclideanSpace ℝ (Fin 2),
        IsWindmillProcess {x | x ∈ l} f ∧ ∀ x ∈ l, ∃ᶠ n in atTop, f n = x) := by
  intro h
  have hnil : ([] : List (EuclideanSpace ℝ (Fin 2))).Triplewise (¬ Collinear ℝ {·, ·, ·}) :=
    List.Triplewise.nil
  obtain ⟨f, hf, -⟩ := h [] hnil
  exact List.not_mem_nil (hf.forall_mem 0)

#print axioms imo_2011_p2_is_false
