import Mathlib

/-
For a real number $r$, let $A(r)$ denote the fractional part of $2r$ in its decimal representation. For a real number $r$ and a positive integer $n$, define $B(n,r)$ as
$$
B(n,r)=\sum_{k=1}^n A(kr).
$$
Find all positive real numbers $r$ such that $n(n+1)r - B(n,r)$ is a multiple of $n$ for all positive integers $n$.

-/
theorem PBAdvanced019
    (A : ℝ → ℝ) (hA : ∀ r, A r = Int.fract (2 * r))
    (B : ℕ → ℝ → ℝ) (hB : ∀ n r, B n r = ∑ k ∈ Finset.Icc 1 n, A (k * r)) :
    {r : ℝ | 0 < r ∧ ∀ n > 0, ∃ (m : ℤ), n * (n + 1) * r - B n r = n * m}
      = {(n : ℝ) | (n : ℕ) (_ : 0 < n)} := by
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hr, hdiv⟩
    have hB_eq : ∀ n : ℕ, 0 < n → B n r = n * Int.fract ((n + 1 : ℝ) * r) := by
      intro n hn
      obtain ⟨m, hm⟩ := hdiv n hn
      have hB_nonneg : 0 ≤ B n r := by
        rw [hB]
        exact Finset.sum_nonneg fun k _ => by rw [hA]; exact Int.fract_nonneg _
      have hB_lt : B n r < n := by
        rw [hB]
        calc ∑ k ∈ Finset.Icc 1 n, A (k * r)
            < ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
              apply Finset.sum_lt_sum_of_nonempty
              · exact Finset.nonempty_Icc.mpr hn
              · intro k _
                rw [hA]
                exact Int.fract_lt_one _
          _ = n := by simp
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hm_le : (m : ℝ) ≤ (n + 1 : ℝ) * r := by
        nlinarith
      have hm_gt : (n + 1 : ℝ) * r - 1 < (m : ℝ) := by
        nlinarith
      have hfloor : ⌊(n + 1 : ℝ) * r⌋ = m := by
        rw [Int.floor_eq_iff]
        exact ⟨hm_le, by linarith⟩
      rw [Int.fract, hfloor]
      linarith
    have hfract_zero : Int.fract r = 0 := by
      by_contra hne
      have hpos : 0 < Int.fract r := lt_of_le_of_ne (Int.fract_nonneg r) (Ne.symm hne)
      have hlt1 : Int.fract r < 1 := Int.fract_lt_one r
      set c := min (Int.fract r) (1 - Int.fract r)
      have hc_pos : 0 < c := lt_min hpos (by linarith)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
      set n := N + 1
      have hn1 : 0 < n := Nat.succ_pos N
      have hn2 : 0 < n + 1 := Nat.succ_pos n
      have hBn := hB_eq n hn1
      have hBn1 := hB_eq (n + 1) hn2
      have hdiff : B (n + 1) r - B n r = A ((n + 1 : ℕ) * r) := by
        rw [hB, hB]
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
      have hA_nonneg : 0 ≤ A ((n + 1 : ℕ) * r) := by rw [hA]; exact Int.fract_nonneg _
      have hA_lt : A ((n + 1 : ℕ) * r) < 1 := by rw [hA]; exact Int.fract_lt_one _
      have hf_nonneg : 0 ≤ Int.fract ((n + 1 : ℝ) * r) := Int.fract_nonneg _
      have hf_lt : Int.fract ((n + 1 : ℝ) * r) < 1 := Int.fract_lt_one _
      set d := Int.fract ((n + 2 : ℝ) * r) - Int.fract ((n + 1 : ℝ) * r)
      have hd_eq : ((n + 1 : ℝ)) * d = A ((n + 1 : ℕ) * r) - Int.fract ((n + 1 : ℝ) * r) := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        have hcast2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
        rw [hcast, hcast2] at hBn1
        linarith
      have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hd_abs : |d| < 1 / ((n : ℝ) + 1) := by
        have h1 : -(1 / ((n : ℝ) + 1)) = (-1) / ((n : ℝ) + 1) := by ring
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · rw [h1, div_lt_iff₀ hnp1_pos]; nlinarith [hd_eq, hA_nonneg, hf_lt]
        · rw [lt_div_iff₀ hnp1_pos]; nlinarith [hd_eq, hA_lt, hf_nonneg]
      set z : ℤ := ⌊r⌋ + ⌊(n + 1 : ℝ) * r⌋ - ⌊(n + 2 : ℝ) * r⌋
      have hdz : d = Int.fract r + (z : ℝ) := by
        simp only [d, z, Int.fract, Int.cast_sub, Int.cast_add]
        ring
      have hc_le : c ≤ |d| := by
        rw [hdz]
        by_cases hz : 0 ≤ z
        · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
          have : c ≤ Int.fract r := min_le_left _ _
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hz' : (z : ℝ) ≤ -1 := by
            have : z ≤ -1 := by omega
            exact_mod_cast this
          have : c ≤ 1 - Int.fract r := min_le_right _ _
          rw [abs_of_nonpos (by linarith)]
          linarith
      have h1 : 1 / ((n : ℝ) + 1) < c := by
        rw [div_lt_iff₀ hnp1_pos]
        have hN' : 1 / c < (N : ℝ) := hN
        have h1c : 1 < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN'
        have hn_cast : (n : ℝ) = (N : ℝ) + 1 := by push_cast [n]; ring
        nlinarith
      linarith
    have hr_int : r = (⌊r⌋ : ℝ) := by
      have := Int.fract_add_floor r
      linarith
    have hfl_pos : 0 < ⌊r⌋ := by
      have : (0 : ℝ) < (⌊r⌋ : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨⌊r⌋.toNat, ?_, ?_⟩
    · omega
    · have htoNat : (⌊r⌋.toNat : ℤ) = ⌊r⌋ := Int.toNat_of_nonneg (le_of_lt hfl_pos)
      calc ((⌊r⌋.toNat : ℕ) : ℝ) = ((⌊r⌋.toNat : ℤ) : ℝ) := by norm_cast
        _ = (⌊r⌋ : ℝ) := by rw [htoNat]
        _ = r := hr_int.symm
  · rintro ⟨N, hN, rfl⟩
    refine ⟨Nat.cast_pos.mpr hN, ?_⟩
    intro n hn
    have hB0 : B n N = 0 := by
      rw [hB]
      apply Finset.sum_eq_zero
      intro k _
      rw [hA]
      have : (2 : ℝ) * ((k : ℝ) * (N : ℝ)) = ((2 * k * N : ℤ) : ℝ) := by push_cast; ring
      rw [this]
      exact Int.fract_intCast _
    refine ⟨((n + 1) * N : ℕ), ?_⟩
    rw [hB0, sub_zero]
    push_cast
    ring
