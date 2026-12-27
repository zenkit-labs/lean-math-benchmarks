import Mathlib

/-
For a positive integer $n$, let $A_{n}$ be the number of perfect powers less than or equal to $n$. Here, a perfect power is a number that can be expressed in the form $a^{b}$, where $a$ is a positive integer and $b$ is an integer greater than or equal to 2. Prove that there are infinitely many $n$ such that $A_{n}$ divides $n+2024$.
-/
open scoped Classical

private lemma sq_le_two_pow (t : ℕ) (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    nlinarith

private lemma discrete_ivt {f : ℕ → ℤ} (hstep : ∀ n, f (n + 1) ≤ f n + 1)
    {a b : ℕ} (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ n, a ≤ n ∧ n ≤ b ∧ f n = 0 := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, by omega⟩
  | succ m hm ih =>
    by_cases hfm : 0 ≤ f m
    · obtain ⟨n, h1, h2, h3⟩ := ih hfm
      exact ⟨n, h1, Nat.le_succ_of_le h2, h3⟩
    · have hs := hstep m
      exact ⟨m + 1, Nat.le_succ_of_le hm, le_rfl, by omega⟩

private lemma card_perfect_powers_le (t : ℕ) (ht : 1 ≤ t) :
    (Finset.Icc 1 (4 ^ t) |>.filter fun m => ∃ b a, 0 < a ∧ 2 ≤ b ∧ m = a ^ b).card
      ≤ 2 ^ t * (2 * t) := by
  let S := Finset.Icc 1 (4 ^ t) |>.filter fun m => ∃ b a, 0 < a ∧ 2 ≤ b ∧ m = a ^ b
  let B := (Finset.Icc 1 (2 ^ t)) ×ˢ (Finset.Icc 2 (2 * t))
  have hsub : S ⊆ B.image (fun p => p.1 ^ p.2) := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨_, hmle⟩, b, a, ha, hb, rfl⟩
    have h4 : 4 ^ t = 2 ^ (2 * t) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4] at hmle
    by_cases ha1 : a = 1
    · subst ha1
      refine Finset.mem_image.mpr ⟨(1, 2), ?_, by simp⟩
      simp only [B, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨le_rfl, Nat.one_le_two_pow⟩, ⟨le_rfl, by omega⟩⟩
    · have ha2 : 2 ≤ a := by omega
      have ha_le : a ≤ 2 ^ t := by
        have hsq : a ^ 2 ≤ (2 ^ t) ^ 2 := by
          calc a ^ 2 ≤ a ^ b := Nat.pow_le_pow_right ha hb
            _ ≤ 2 ^ (2 * t) := hmle
            _ = (2 ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
        exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hsq
      have hb_le : b ≤ 2 * t := by
        have h2b : 2 ^ b ≤ 2 ^ (2 * t) := by
          calc 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha2 b
            _ ≤ 2 ^ (2 * t) := hmle
        exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2b
      refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
      simp only [B, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨ha, ha_le⟩, ⟨hb, hb_le⟩⟩
  calc S.card ≤ (B.image (fun p => p.1 ^ p.2)).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ = (Finset.Icc 1 (2 ^ t)).card * (Finset.Icc 2 (2 * t)).card := Finset.card_product _ _
    _ ≤ 2 ^ t * (2 * t) := by
      rw [Nat.card_Icc, Nat.card_Icc]
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      apply Nat.mul_le_mul <;> omega

theorem PBAdvanced001 (A : ℕ → ℕ)
    (hA : ∀ n, A n = (Finset.Icc 1 n |>.filter fun m => ∃ b a, 0 < a ∧ 2 ≤ b ∧ m = a ^ b).card) :
    {n : ℕ | 0 < n ∧ A n ∣ n + 2024}.Infinite := by
  have hA1 : A 1 = 1 := by
    rw [hA 1]
    have hset : (Finset.Icc 1 1 |>.filter fun m => ∃ b a, 0 < a ∧ 2 ≤ b ∧ m = a ^ b) = {1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, 2, 1, by omega, le_rfl, by norm_num⟩
    rw [hset, Finset.card_singleton]
  have hA_mono : ∀ n, A n ≤ A (n + 1) := by
    intro n
    rw [hA n, hA (n + 1)]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    exact Finset.Icc_subset_Icc_right (Nat.le_succ n)
  have hA_pos : ∀ n, 1 ≤ n → 1 ≤ A n := by
    intro n hn
    rw [hA n]
    apply Finset.card_pos.mpr
    refine ⟨1, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hn⟩, 2, 1, by omega, le_rfl, by norm_num⟩
  apply Set.infinite_of_forall_exists_gt
  intro M
  set k := M + 2026
  let f : ℕ → ℤ := fun n => (n + 2024 : ℤ) - (k : ℤ) * (A n : ℤ)
  have hstep : ∀ n, f (n + 1) ≤ f n + 1 := by
    intro n
    have hm : (A n : ℤ) ≤ (A (n + 1) : ℤ) := Nat.cast_le.mpr (hA_mono n)
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    dsimp only [f]
    push_cast
    nlinarith
  have hf1 : f 1 ≤ 0 := by
    dsimp only [f]
    rw [hA1]
    omega
  set t := max 4 (2 * k)
  have ht4 : 4 ≤ t := le_max_left _ _
  have ht2k : 2 * k ≤ t := le_max_right _ _
  have hN_ge : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
  have hfN : 0 ≤ f (4 ^ t) := by
    dsimp only [f]
    have hcard : A (4 ^ t) ≤ 2 ^ t * (2 * t) := by
      rw [hA]
      exact card_perfect_powers_le t (by omega)
    have hsq : t ^ 2 ≤ 2 ^ t := sq_le_two_pow t ht4
    have h2kt : 2 * k * t ≤ 2 ^ t := by nlinarith
    have hmul : k * A (4 ^ t) ≤ 4 ^ t := by
      calc k * A (4 ^ t) ≤ k * (2 ^ t * (2 * t)) := Nat.mul_le_mul_left k hcard
        _ = 2 ^ t * (2 * k * t) := by ring
        _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_left (2 ^ t) h2kt
        _ = 4 ^ t := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    omega
  obtain ⟨n, hn1, _, hfn⟩ := discrete_ivt hstep hN_ge hf1 hfN
  have heq : n + 2024 = k * A n := by
    dsimp only [f] at hfn
    omega
  have hpos : 1 ≤ A n := hA_pos n hn1
  refine ⟨n, ⟨by omega, ⟨k, by linarith⟩⟩, ?_⟩
  have hkm : k * 1 ≤ k * A n := Nat.mul_le_mul_left k hpos
  omega
