import Mathlib

/--
Let $A$ and $B$ be two non-empty subsets of a finite group $G$. If $|A| + |B| > |G|$, then $G = AB$.
-/
theorem sum_eq_top_of_card_add_gt {G : Type*} [Group G] [Finite G] (A B : Set G) [ha : Nonempty A] [hb : Nonempty B]
    (h : A.ncard + B.ncard > (⊤ : Set G).ncard) :
    (⊤ : Set G) = {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b} := by
  classical
  have hmain : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b := by
    intro g
    let C : Set G := (fun b : G => g * b⁻¹) '' B
    have hC : C.ncard = B.ncard := by
      apply Set.ncard_image_of_injective
      intro x y hxy
      exact inv_injective (mul_left_cancel hxy)
    have hinter : (A ∩ C).Nonempty := by
      by_contra hnone
      have hd : Disjoint A C := by
        rw [Set.disjoint_left]
        intro x hxA hxC
        exact hnone ⟨x, hxA, hxC⟩
      have hunion : (A ∪ C).ncard = A.ncard + C.ncard := Set.ncard_union_eq hd
      have hle : (A ∪ C).ncard ≤ (⊤ : Set G).ncard :=
        Set.ncard_le_ncard (Set.subset_univ (A ∪ C))
      rw [hunion, hC] at hle
      omega
    rcases hinter with ⟨a, haA, haC⟩
    rcases haC with ⟨b, hbB, hba⟩
    refine ⟨a, haA, b, hbB, ?_⟩
    rw [← hba]
    group
  ext g
  exact ⟨fun _ => hmain g, fun _ => trivial⟩
