import Mathlib

private lemma pow_mul_eq_of_relation {G : Type*} [Group G] (a b : G)
    (h : a * b = b * (a ^ 3)) (n : ℕ) :
    a ^ n * b = b * a ^ (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        a ^ (n + 1) * b = a ^ n * (a * b) := by group
        _ = a ^ n * (b * a ^ 3) := by rw [h]
        _ = (a ^ n * b) * a ^ 3 := by group
        _ = (b * a ^ (3 * n)) * a ^ 3 := by rw [ih]
        _ = b * a ^ (3 * n + 3) := by group
        _ = b * a ^ (3 * (n + 1)) := by
              have : 3 * (n + 1) = 3 * n + 3 := by ring
              rw [this]

/--
Suppose that $G$ is a group and $a$ and $b$ are elements of $G$ that satisfy $a * b=b * a^{3}$.
Then the element $(a * b)^{2}$ can be written in the form $b^{k} a^{r}$.
-/
theorem mul_pow_two_eq_of_relation {G : Type*} [Group G] (a b : G) (h : a * b = b * (a ^ 3)) :
    ∃ k r : ℕ, (a * b) ^ 2 = b ^ k * a ^ r := by
  have h3 := pow_mul_eq_of_relation a b h 3
  refine ⟨2, 12, ?_⟩
  calc
    (a * b) ^ 2 = (a * b) * (a * b) := by rw [pow_two]
    _ = (b * a ^ 3) * (b * a ^ 3) := by rw [h]
    _ = b * (a ^ 3 * b) * a ^ 3 := by group
    _ = b * (b * a ^ 9) * a ^ 3 := by rw [h3]
    _ = b ^ 2 * a ^ 12 := by
          rw [← mul_assoc b b (a ^ 9), mul_assoc (b * b) (a ^ 9) (a ^ 3),
            ← pow_add, ← sq]
