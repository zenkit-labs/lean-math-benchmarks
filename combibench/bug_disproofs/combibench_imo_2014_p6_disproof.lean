import Mathlib

def General_position (L : Finset (ℝ × ℝ × ℝ)) : Prop :=
  (∀ l ∈ L, l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
  (∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 → l1.1 * l2.2.1 ≠ l1.2.1 * l2.1) ∧
  (∀ l1 ∈ L, ∀ l2 ∈ L, ∀ l3 ∈ L, l1 ≠ l2 → l1 ≠ l3 → l2 ≠ l3 →
    (¬ ∃ (p : ℝ × ℝ), l1.1 * p.1 + l1.2.1 * p.2 + l1.2.2 = 0 ∧
      l2.1 * p.1 + l2.2.1 * p.2 + l2.2.2 = 0 ∧ l3.1 * p.1 + l3.2.1 * p.2 + l3.2.2 = 0))

def finite_regions (S : Set (ℝ × ℝ)) (L : Finset (ℝ × ℝ × ℝ)) : Prop :=
  S ≠ ∅ ∧ (∃ a b : ℝ, ∀ p ∈ S, |p.1| ≤ a ∧ |p.2| ≤ b) ∧ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ l ∈ L,
    Real.sign (l.1 * p.1 + l.2.1 * p.2 + l.2.2) = Real.sign (l.1 * q.1 + l.2.1 * q.2 + l.2.2))

/--
Clean Lean disproof showing that the CombiBench formalization of `imo_2014_p6` is false:
1. `finite_regions` does not require `S` to be a maximal open connected region of the plane
   minus the lines in `L`, so the singleton `{(0, 0)}` satisfies `finite_regions {(0, 0)} S`
   for EVERY finite set of lines `S`.
2. For every `n : ℕ`, the family of `n` lines `{(1, k, k^2) | k ∈ range n}` is in
   `General_position` and has cardinality `n`.
-/
theorem imo_2014_p6_disproof :
    ¬ (∀ᶠ n in Filter.atTop,
      ∀ (L : Finset (ℝ × ℝ × ℝ)), General_position L ∧ L.card = n →
      ∃ B ≤ L, B.card ≥ Nat.sqrt n ∧ ∀ S ≤ B, ∀ (R : Set (ℝ × ℝ)), ¬finite_regions R S) := by
  intro h
  rcases Filter.eventually_atTop.mp h with ⟨N, hN⟩
  let f : ℕ → ℝ × ℝ × ℝ := fun k => ((1 : ℝ), (k : ℝ), (k : ℝ) ^ 2)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h2 : (a : ℝ) = (b : ℝ) := by
      have := congrArg (fun x => x.2.1) hab
      simpa [f] using this
    exact Nat.cast_injective h2
  let L : Finset (ℝ × ℝ × ℝ) := (Finset.range N).image f
  have hcard : L.card = N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hGP : General_position L := by
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_image.mp hl with ⟨k, _, rfl⟩
      exact Or.inl one_ne_zero
    · intro l1 hl1 l2 hl2 hne
      rcases Finset.mem_image.mp hl1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hl2 with ⟨k2, _, rfl⟩
      have hk : k1 ≠ k2 := fun h => hne (by rw [h])
      have hkR : (k1 : ℝ) ≠ (k2 : ℝ) := Nat.cast_injective.ne hk
      simp only [f, one_mul, mul_one]
      exact hkR.symm
    · intro l1 hl1 l2 hl2 l3 hl3 h12 h13 h23
      rcases Finset.mem_image.mp hl1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hl2 with ⟨k2, _, rfl⟩
      rcases Finset.mem_image.mp hl3 with ⟨k3, _, rfl⟩
      have hk12 : (k1 : ℝ) ≠ (k2 : ℝ) := Nat.cast_injective.ne (fun h => h12 (by rw [h]))
      have hk13 : (k1 : ℝ) ≠ (k3 : ℝ) := Nat.cast_injective.ne (fun h => h13 (by rw [h]))
      have hk23 : (k2 : ℝ) ≠ (k3 : ℝ) := Nat.cast_injective.ne (fun h => h23 (by rw [h]))
      rintro ⟨p, hp1, hp2, hp3⟩
      simp only [f, one_mul] at hp1 hp2 hp3
      have hdiff12 : ((k1 : ℝ) - (k2 : ℝ)) * (p.2 + (k1 : ℝ) + (k2 : ℝ)) = 0 := by linarith [hp1, hp2]
      have hdiff13 : ((k1 : ℝ) - (k3 : ℝ)) * (p.2 + (k1 : ℝ) + (k3 : ℝ)) = 0 := by linarith [hp1, hp3]
      have hsum12 : p.2 + (k1 : ℝ) + (k2 : ℝ) = 0 :=
        (mul_eq_zero.mp hdiff12).resolve_left (sub_ne_zero.mpr hk12)
      have hsum13 : p.2 + (k1 : ℝ) + (k3 : ℝ) = 0 :=
        (mul_eq_zero.mp hdiff13).resolve_left (sub_ne_zero.mpr hk13)
      exact hk23 (by linarith)
  rcases hN N le_rfl L ⟨hGP, hcard⟩ with ⟨B, _, _, hNoFin⟩
  apply hNoFin B le_rfl {((0 : ℝ), (0 : ℝ))}
  refine ⟨Set.singleton_ne_empty _, ⟨0, 0, ?_⟩, ?_⟩
  · intro p hp
    simp [Set.mem_singleton_iff.mp hp]
  · intro p hp q hq hpq
    exact absurd (by rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hq]) hpq

#print axioms imo_2014_p6_disproof
