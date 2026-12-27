import Mathlib

/--
A collection of subsets of ${1,2, \ldots, n}$ has the property that each pair of subsets has at least one element in common. Prove that there are at most $2^{n-1}$ subsets in the collection.
-/
theorem brualdi_ch3_27 (n : ℕ) (hn : n ≥ 1)
    (subsets : Set (Set (Set.Icc 1 n)))
    (cond : ∀ S ∈ subsets, ∀ T ∈ subsets, (S ∩ T).Nonempty) :
    ∃ (m : ℕ), m ≤ 2 ^ (n - 1) ∧ Nonempty (Fin m ≃ subsets) := by
  classical
  have hcard_Icc : Fintype.card (Set.Icc 1 n : Set ℕ) = n := by
    rw [Fintype.card_of_subtype (Finset.Icc 1 n) (by intro x; simp)]
    simp
  let F : Finset (Set (Set.Icc 1 n)) := Finset.univ.filter (· ∈ subsets)
  refine ⟨Fintype.card subsets, ?_, ⟨(Fintype.equivFin subsets).symm⟩⟩
  have hFm : F.card = Fintype.card subsets := by
    simp [F, Fintype.card_subtype]
  have hdisj : Disjoint F (F.image compl) := by
    rw [Finset.disjoint_left]
    intro S hSF hSc
    rw [Finset.mem_image] at hSc
    rcases hSc with ⟨T, hTF, rfl⟩
    have hS : Tᶜ ∈ subsets := by simpa [F] using hSF
    have hT : T ∈ subsets := by simpa [F] using hTF
    rcases cond T hT Tᶜ hS with ⟨x, hxT, hxTc⟩
    exact hxTc hxT
  have himg : (F.image compl).card = F.card :=
    Finset.card_image_of_injective F compl_injective
  have hle : (F ∪ F.image compl).card ≤ (Finset.univ : Finset (Set (Set.Icc 1 n))).card :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, himg] at hle
  have huniv : (Finset.univ : Finset (Set (Set.Icc 1 n))).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_set, hcard_Icc]
  rw [huniv] at hle
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  omega
