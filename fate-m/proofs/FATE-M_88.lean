import Mathlib

/--
Let $G$ be a finite group written multiplicatively. Prove that if $|G|$ is odd, then every
$x \in G$ has a unique square root; that is, there exists exactly one $g \in G$ with $g^{2}=x$.
-/
theorem existUnique_square_root_of_odd_card {G : Type u} [Fintype G] [Group G]
    (hg : Odd (Fintype.card G)) : ∀ (x : G), ∃! (y : G), y ^ 2 = x := by
  rcases hg with ⟨k, hk⟩
  intro x
  refine ⟨x ^ (k + 1), ?_, ?_⟩
  · have hcard : x ^ Fintype.card G = 1 := pow_card_eq_one
    calc
      (x ^ (k + 1)) ^ 2 = x ^ (2 * (k + 1)) := by
        rw [← pow_mul]
        congr 1
        omega
      _ = x ^ (Fintype.card G + 1) := by
        congr 1
        omega
      _ = x ^ Fintype.card G * x := by rw [pow_succ]
      _ = x := by rw [hcard, one_mul]
  · intro y hy
    have hcard : y ^ Fintype.card G = 1 := pow_card_eq_one
    calc
      y = y ^ (Fintype.card G + 1) := by rw [pow_succ, hcard, one_mul]
      _ = y ^ (2 * (k + 1)) := by
        congr 1
        omega
      _ = (y ^ 2) ^ (k + 1) := by rw [pow_mul]
      _ = x ^ (k + 1) := by rw [hy]
