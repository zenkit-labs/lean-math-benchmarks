import Mathlib

/--
Prove that the partition function satisfies $p_{n} > p_{n-1}$ when $2 ≤ n$.
-/
theorem brualdi_ch8_30 (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Nat.Partition (n - 1)) < Fintype.card (Nat.Partition n) := by
  classical
  let f : Nat.Partition (n - 1) → Nat.Partition n := fun p =>
    { parts := p.parts + {1}
      parts_pos := by
        intro i hi
        rcases Multiset.mem_add.mp hi with h | h
        · exact p.parts_pos h
        · rw [Multiset.mem_singleton] at h
          subst h
          exact Nat.zero_lt_one
      parts_sum := by
        rw [Multiset.sum_add, p.parts_sum]
        simp
        omega }
  have hf : Function.Injective f := by
    intro p q h
    have hparts : p.parts = q.parts := by
      apply Multiset.ext.mpr
      intro a
      have hc : Multiset.count a (p.parts + {1}) = Multiset.count a (q.parts + {1}) := by
        simpa [f] using congrArg (fun s => Multiset.count a (Nat.Partition.parts s)) h
      simp only [Multiset.count_add, Multiset.count_singleton] at hc
      omega
    cases p with
    | mk pp hpp hps =>
      cases q with
      | mk qq hqq hqs =>
        subst hparts
        simp
  have hsurj : ¬ Function.Surjective f := by
    intro hs
    let q : Nat.Partition n :=
      { parts := {n}
        parts_pos := by
          intro i hi
          rw [Multiset.mem_singleton] at hi
          subst hi
          omega
        parts_sum := by simp }
    obtain ⟨p, hp⟩ := hs q
    have hparts : p.parts + {1} = ({n} : Multiset ℕ) := by
      simpa [f, q] using congrArg Nat.Partition.parts hp
    have hmem : 1 ∈ ({n} : Multiset ℕ) := by
      rw [← hparts]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton.mpr rfl))
    rw [Multiset.mem_singleton] at hmem
    omega
  exact Fintype.card_lt_of_injective_not_surjective f hf hsurj
