import Mathlib

open Nat

private lemma card_factorial_partitions_ge (n : ℕ) (h3 : 3 ∣ n) (hn : 30 ≤ n)
    [Fintype n.Partition]
    [DecidablePred fun p : n.Partition =>
      ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 99, i = Nat.factorial k] :
    ((@Finset.univ n.Partition _).filter
      (fun p => ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 99, i = Nat.factorial k)).card ≥ n := by
  let d : ℕ := n / 3
  have hnd : 3 * d = n := by
    dsimp [d]
    rw [mul_comm]
    exact Nat.div_mul_cancel h3
  have hd10 : 10 ≤ d := by omega
  let F : ℕ × ℕ → n.Partition := fun p =>
    if h : 6 * p.1 + 2 * p.2 ≤ n then
      Nat.Partition.mk
        (Multiset.replicate p.1 6 + Multiset.replicate p.2 2 +
          Multiset.replicate (n - 6 * p.1 - 2 * p.2) 1)
        (by
          intro i hi
          simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
          rcases hi with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
        (by
          simp [Multiset.sum_add, Multiset.sum_replicate]
          omega)
    else
      Nat.Partition.mk (Multiset.replicate n 1)
        (by
          intro i hi
          simp only [Multiset.mem_replicate] at hi
          rcases hi with ⟨_, rfl⟩
          omega)
        (by simp [Multiset.sum_replicate])
  let S : Finset (ℕ × ℕ) := (Finset.range 3) ×ˢ (Finset.range d)
  have hcond : ∀ p ∈ S, 6 * p.1 + 2 * p.2 ≤ n := by
    intro p hp
    simp only [S, Finset.mem_product, Finset.mem_range] at hp
    omega
  have hMaps : Set.MapsTo F (S : Set (ℕ × ℕ))
      (((@Finset.univ n.Partition _).filter
        (fun p => ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 99, i = Nat.factorial k) :
          Finset n.Partition) : Set n.Partition) := by
    intro p hp
    simp only [Finset.mem_coe] at hp ⊢
    have hcp : 6 * p.1 + 2 * p.2 ≤ n := hcond p hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [F]
    rw [dif_pos hcp]
    intro i hi
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
  have hInj : Set.InjOn F (S : Set (ℕ × ℕ)) := by
    intro p hp q hq hEq
    simp only [Finset.mem_coe] at hp hq
    have hcp := hcond p hp
    have hcq := hcond q hq
    dsimp [F] at hEq
    rw [dif_pos hcp, dif_pos hcq] at hEq
    have hparts := congrArg Nat.Partition.parts hEq
    have hx : p.1 = q.1 := by
      have h := congrArg (Multiset.count 6) hparts
      simp [Multiset.count_add, Multiset.count_replicate] at h
      exact h
    have hy : p.2 = q.2 := by
      have h := congrArg (Multiset.count 2) hparts
      simp [Multiset.count_add, Multiset.count_replicate] at h
      exact h
    exact Prod.ext hx hy
  have hle := Finset.card_le_card_of_injOn F hMaps hInj
  have hcardS : S.card = n := by
    simp [S, Finset.card_product, hnd]
  omega

/--
Prove that there are at least 100! ways to partition the number 100! into summands from the set $\{1!, 2!, 3!, \ldots, 99!\}$. (Partitions differing in the order of summands are considered the same; any summand can be taken multiple times. We remind that $n!=1 \cdot 2 \cdot \ldots \cdot n$.)
-/
theorem izho_2019_p1 : ((@Finset.univ 100!.Partition).filter
    (fun p => ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 99, i = Nat.factorial k)).card ≥ 100! := by
  exact card_factorial_partitions_ge 100!
    (Nat.dvd_factorial (by norm_num) (by norm_num))
    (le_trans (by norm_num) (Nat.self_le_factorial 100))
