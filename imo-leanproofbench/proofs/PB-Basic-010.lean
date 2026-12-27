import Mathlib

private lemma sum_Icc_one_2022 : ∑ x ∈ Finset.Icc 1 2022, x = 1011 * 2023 := by
  have hIcc : Finset.Icc 1 2022 = Finset.Ico 1 2023 := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  rw [Finset.sum_add_distrib, Finset.sum_range_id]
  simp

theorem PBBasic010 (A B : Finset ℕ) (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc 1 2022)
    (ha : A.card = 1011) (hb : B.card = 1011) :
    -- we don't need to do the restriction to S_AB / S_BA, it corresponds to
    -- natural number subtraction in Lean, because if a > b, then b - a = 0
    ∑ a ∈ A, ∑ b ∈ B, (b - a : ℕ) ≠
    ∑ a ∈ A, ∑ b ∈ B, (a - b : ℕ) := by
  intro h
  have hcast : ((∑ a ∈ A, ∑ b ∈ B, (b - a : ℕ) : ℕ) : ℤ) =
      ((∑ a ∈ A, ∑ b ∈ B, (a - b : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast h
  have hinner : (∑ a ∈ A, ∑ b ∈ B, ((b : ℤ) - (a : ℤ))) = 0 := by
    have hdiff : (∑ a ∈ A, ∑ b ∈ B, ((b : ℤ) - (a : ℤ))) =
        (∑ a ∈ A, ∑ b ∈ B, ((b - a : ℕ) : ℤ)) -
        (∑ a ∈ A, ∑ b ∈ B, ((a - b : ℕ) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha'
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b hb'
      omega
    have hcast' := hcast
    push_cast at hcast'
    rw [hdiff, hcast', sub_self]
  let SA : ℤ := ∑ a ∈ A, (a : ℤ)
  let SB : ℤ := ∑ b ∈ B, (b : ℤ)
  have heval : (∑ a ∈ A, ∑ b ∈ B, ((b : ℤ) - (a : ℤ))) =
      (A.card : ℤ) * SB - (B.card : ℤ) * SA := by
    calc
      (∑ a ∈ A, ∑ b ∈ B, ((b : ℤ) - (a : ℤ)))
          = ∑ a ∈ A, (SB - (B.card : ℤ) * (a : ℤ)) := by
            apply Finset.sum_congr rfl
            intro a ha'
            rw [Finset.sum_sub_distrib]
            congr 1
            simp [SB, Finset.sum_const, nsmul_eq_mul]
      _ = (A.card : ℤ) * SB - (B.card : ℤ) * SA := by
            rw [Finset.sum_sub_distrib]
            have h1 : ∑ x ∈ A, SB = (A.card : ℤ) * SB := by
              simp [Finset.sum_const, nsmul_eq_mul]
            have h2 : ∑ x ∈ A, (B.card : ℤ) * (x : ℤ) = (B.card : ℤ) * SA := by
              rw [Finset.mul_sum]
            rw [h1, h2]
  have h0 : (A.card : ℤ) * SB - (B.card : ℤ) * SA = 0 := by
    rw [← heval, hinner]
  rw [ha, hb] at h0
  norm_num at h0
  have hSAeqSB : SA = SB := by linarith
  have hsumI : ∑ x ∈ Finset.Icc 1 2022, x = 1011 * 2023 := sum_Icc_one_2022
  have hsum_union : (∑ a ∈ A, a) + (∑ b ∈ B, b) = 1011 * 2023 := by
    rw [← Finset.sum_union hdisj, hunion, hsumI]
  have htot : SA + SB = (1011 * 2023 : ℤ) := by
    have hc : ((∑ a ∈ A, a) + (∑ b ∈ B, b) : ℕ) = (1011 * 2023 : ℕ) := hsum_union
    have hc' := congrArg (fun n : ℕ => (n : ℤ)) hc
    push_cast at hc'
    simpa [SA, SB] using hc'
  rw [← hSAeqSB] at htot
  omega
