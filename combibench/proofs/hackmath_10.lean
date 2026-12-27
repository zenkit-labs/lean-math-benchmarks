import Mathlib

abbrev hackmath_10_solution : ℕ := 756

private def comp (n : ℕ) : Finset (Fin 3 → ℕ) :=
  ((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
      (fun g => ∑ i : Fin 3, (g i : ℕ) = n)).image
    (fun g i => (g i : ℕ))

private lemma mem_comp_iff {n : ℕ} {f : Fin 3 → ℕ} :
    f ∈ comp n ↔ ∑ i : Fin 3, f i = n := by
  constructor
  · intro h
    unfold comp at h
    rw [Finset.mem_image] at h
    rcases h with ⟨g, hg, hgf⟩
    rw [Finset.mem_filter] at hg
    have hs : ∑ i : Fin 3, (g i : ℕ) = n := hg.2
    rw [← hgf]
    exact hs
  · intro hs
    unfold comp
    rw [Finset.mem_image]
    refine ⟨fun i => ⟨f i, ?_⟩, ?_, ?_⟩
    · have hle : f i ≤ ∑ j : Fin 3, f j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
      omega
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa using hs
    · funext i
      rfl

private lemma comp_card_7 : (comp 7).card = 36 := by decide

private lemma comp_card_5 : (comp 5).card = 21 := by decide

/--
How many different ways can three people divide seven pears and five apples?
-/
theorem hackmath_10 (sols : Finset (Fin 3 → (ℕ × ℕ)))
    (h_sols : ∀ f, f ∈ sols ↔ (∑ i, (f i).1 = 7 ∧ ∑ i, (f i).2 = 5)) :
    sols.card = hackmath_10_solution := by
  let φ : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → (Fin 3 → ℕ × ℕ) :=
    fun p i => (p.1 i, p.2 i)
  have hφinj : Function.Injective φ := by
    intro p q hpq
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (congrFun hpq i)
    · funext i
      exact congrArg Prod.snd (congrFun hpq i)
  have hsols_eq : sols = (comp 7 ×ˢ comp 5).image φ := by
    ext f
    rw [h_sols f]
    constructor
    · rintro ⟨h1, h2⟩
      rw [Finset.mem_image]
      refine ⟨(fun i => (f i).1, fun i => (f i).2), ?_, ?_⟩
      · rw [Finset.mem_product, mem_comp_iff, mem_comp_iff]
        exact ⟨h1, h2⟩
      · funext i
        rfl
    · intro hf
      rw [Finset.mem_image] at hf
      rcases hf with ⟨p, hp, hpf⟩
      rw [Finset.mem_product, mem_comp_iff, mem_comp_iff] at hp
      rw [← hpf]
      exact hp
  rw [hsols_eq, Finset.card_image_of_injective _ hφinj,
    Finset.card_product, comp_card_7, comp_card_5]
