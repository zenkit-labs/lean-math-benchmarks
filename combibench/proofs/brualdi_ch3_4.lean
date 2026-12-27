import Mathlib

/--
Show that if $n+1$ integers are chosen from the set ${1,2, \ldots, 2 n}$, then there are always two which differ by 1.
-/
theorem brualdi_ch3_4 (n : ℕ) (S : Finset ℕ) (elem_range : ∀ s ∈ S, (1 ≤ s ∧ s ≤ 2 * n))
    (card : S.card = n + 1) : ∃ s ∈ S, ∃ s' ∈ S, s = s' + 1 := by
  by_contra h
  push_neg at h
  let f : ℕ → ℕ := fun x => (x + 1) / 2
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy hxy
    simp only [f] at hxy
    have hxr := elem_range x hx
    have hyr := elem_range y hy
    by_contra hne
    have hxy' : x = y + 1 ∨ y = x + 1 := by omega
    rcases hxy' with h' | h'
    · exact h x hx y hy h'
    · exact h y hy x hx h'
  have himg : (S.image f).card = S.card := by
    rw [Finset.card_image_of_injOn hinj]
  have hsub : S.image f ⊆ Finset.Icc 1 n := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    simp only [Finset.mem_Icc, f]
    have hxr := elem_range x hx
    omega
  have hle : (S.image f).card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
  have hcardIcc : (Finset.Icc 1 n).card = n := by
    rw [Nat.card_Icc]
    omega
  omega
