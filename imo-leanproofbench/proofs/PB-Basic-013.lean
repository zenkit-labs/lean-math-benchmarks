import Mathlib

-- Each of 8 boxes contains 6 balls. Each ball has been colored with one of 22 colors. If no two balls in the same box are the same color, prove that there are two colors that occur together in more than one box.

private lemma indicator_sum_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) : (∑ x : α, (if x ∈ s then (1:ℚ) else 0)) = (s.card : ℚ) := by
  rw [show (∑ x : α, (if x ∈ s then (1:ℚ) else 0))
        = ∑ x ∈ Finset.univ, (if x ∈ s then (1:ℚ) else 0) by simp]
  rw [← Finset.sum_filter]
  simp

private lemma double_count (Box Color : Type) [Fintype Box] [Fintype Color] [DecidableEq Box]
    (m : Box → Color → ℚ) :
    (∑ c : Color, (∑ b, m b c) * (∑ b, m b c))
      = ∑ b1 : Box, ∑ b2 : Box, ∑ c : Color, (m b1 c * m b2 c) := by
  calc (∑ c : Color, (∑ b, m b c) * (∑ b, m b c))
      = ∑ c : Color, ∑ b1 : Box, ∑ b2 : Box, (m b1 c * m b2 c) := by
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.sum_mul_sum]
    _ = ∑ b1 : Box, ∑ b2 : Box, ∑ c : Color, (m b1 c * m b2 c) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b1 _
          rw [Finset.sum_comm]

private lemma inter_eq_sum (Box Color : Type) [Fintype Box] [Fintype Color] [DecidableEq Color]
    (balls : Box → Finset Color) (b1 b2 : Box) :
    (∑ c : Color, ((if c ∈ balls b1 then (1:ℚ) else 0) * (if c ∈ balls b2 then (1:ℚ) else 0)))
      = ((balls b1 ∩ balls b2).card : ℚ) := by
  rw [← indicator_sum_eq_card (balls b1 ∩ balls b2)]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Finset.mem_inter]
  by_cases h1 : c ∈ balls b1 <;> by_cases h2 : c ∈ balls b2 <;> simp [h1, h2]

theorem PBBasic013 (Box Color : Type)
    (num_boxes : Box ≃ Fin 8) (num_colors : Color ≃ Fin 22)
    (balls : Box → (Finset Color)) (num_balls : ∀ box : Box, (balls box).card = 6) :
    ∃ (color1 color2 : Color) (box1 box2 : Box), color1 ≠ color2 ∧ box1 ≠ box2 ∧
    color1 ∈ balls box1 ∧ color2 ∈ balls box1 ∧ color1 ∈ balls box2 ∧ color2 ∈ balls box2 := by
  classical
  letI : Fintype Box := Fintype.ofEquiv (Fin 8) num_boxes.symm
  letI : Fintype Color := Fintype.ofEquiv (Fin 22) num_colors.symm
  have hB : Fintype.card Box = 8 := by
    rw [Fintype.card_congr num_boxes]; simp
  have hC : Fintype.card Color = 22 := by
    rw [Fintype.card_congr num_colors]; simp
  let m : Box → Color → ℚ := fun b c => if c ∈ balls b then (1:ℚ) else 0
  let d : Color → ℚ := fun c => ∑ b : Box, m b c
  -- Total incidence = 48
  have htot : ∑ c : Color, d c = 48 := by
    unfold d m
    rw [Finset.sum_comm]
    have hsec : ∀ b : Box, ∑ c : Color, (if c ∈ balls b then (1:ℚ) else 0) = 6 := by
      intro b
      rw [indicator_sum_eq_card (balls b), num_balls b]
      simp
    simp only [hsec]
    rw [Finset.sum_const, Finset.card_univ, hB, nsmul_eq_mul]
    norm_num
  -- Sum of squares as double sum of intersections
  have hsq : ∑ c : Color, (d c) ^ 2
      = ∑ b1 : Box, ∑ b2 : Box, ((balls b1 ∩ balls b2).card : ℚ) := by
    have h1 : ∑ c : Color, (d c) ^ 2 = ∑ c : Color, (∑ b, m b c) * (∑ b, m b c) := by
      apply Finset.sum_congr rfl; intro c _; ring
    rw [h1, double_count Box Color m]
    apply Finset.sum_congr rfl; intro b1 _
    apply Finset.sum_congr rfl; intro b2 _
    exact inter_eq_sum Box Color balls b1 b2
  -- Cauchy-Schwarz bound
  have hCS : (48:ℚ)^2 ≤ 22 * ∑ c : Color, (d c)^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)
    rw [htot] at h
    have hu : ((Finset.univ : Finset Color).card : ℚ) = 22 := by
      rw [Finset.card_univ, hC]; simp
    rw [hu] at h
    exact h
  -- diagonal sum equals 48
  have hdiag : ∑ b : Box, ((balls b ∩ balls b).card : ℚ) = 48 := by
    have h1 : ∀ b : Box, (balls b ∩ balls b) = balls b := by
      intro b; ext c; simp
    simp only [h1, num_balls]
    rw [Finset.sum_const, Finset.card_univ, hB, nsmul_eq_mul]
    norm_num
  -- off-diagonal sum
  have hoff_identity : ∀ b1 : Box,
      (∑ b2 : Box, ((balls b1 ∩ balls b2).card : ℚ))
        = ((balls b1 ∩ balls b1).card : ℚ)
          + ∑ b2 : Box, (if b1 = b2 then (0:ℚ) else ((balls b1 ∩ balls b2).card : ℚ)) := by
    intro b1
    have hsplit : (∑ b2 : Box, (if b1 = b2 then (0:ℚ) else ((balls b1 ∩ balls b2).card : ℚ)))
        = (∑ b2 : Box, ((balls b1 ∩ balls b2).card : ℚ))
          - (∑ b2 : Box, (if b1 = b2 then ((balls b1 ∩ balls b2).card : ℚ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b2 _
      by_cases h : b1 = b2 <;> simp [h]
    have hdiagterm : (∑ b2 : Box, (if b1 = b2 then ((balls b1 ∩ balls b2).card : ℚ) else 0))
        = ((balls b1 ∩ balls b1).card : ℚ) := by
      rw [Finset.sum_eq_single b1]
      · simp
      · intro b2 _ hb2; rw [if_neg (fun h => hb2 h.symm)]
      · intro h; exact absurd (Finset.mem_univ b1) h
    rw [hsplit, hdiagterm]; ring
  have hoff : ∑ b1 : Box, ∑ b2 : Box, ((balls b1 ∩ balls b2).card : ℚ)
      = (∑ b : Box, ((balls b ∩ balls b).card : ℚ))
        + ∑ b1 : Box, ∑ b2 : Box, (if b1 = b2 then (0:ℚ) else ((balls b1 ∩ balls b2).card : ℚ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b1 _
    exact hoff_identity b1
  -- conclude
  by_contra hcon
  push_neg at hcon
  have hinter : ∀ b1 b2 : Box, b1 ≠ b2 → ((balls b1 ∩ balls b2).card : ℚ) ≤ 1 := by
    intro b1 b2 hne
    by_contra hgt
    push_neg at hgt
    have h2 : 1 < (balls b1 ∩ balls b2).card := by exact_mod_cast hgt
    obtain ⟨c1, hc1, c2, hc2, hcne⟩ := Finset.one_lt_card.mp h2
    have hc1b1 : c1 ∈ balls b1 := (Finset.mem_inter.mp hc1).1
    have hc1b2 : c1 ∈ balls b2 := (Finset.mem_inter.mp hc1).2
    have hc2b1 : c2 ∈ balls b1 := (Finset.mem_inter.mp hc2).1
    have hc2b2 : c2 ∈ balls b2 := (Finset.mem_inter.mp hc2).2
    exact hcon c1 c2 b1 b2 hcne hne hc1b1 hc2b1 hc1b2 hc2b2
  -- bound off-diagonal ≤ 56
  have hoffb : ∑ b1 : Box, ∑ b2 : Box,
      (if b1 = b2 then (0:ℚ) else ((balls b1 ∩ balls b2).card : ℚ)) ≤ 56 := by
    have h1 : ∀ b1 b2 : Box,
        (if b1 = b2 then (0:ℚ) else ((balls b1 ∩ balls b2).card : ℚ))
          ≤ (if b1 = b2 then (0:ℚ) else 1) := by
      intro b1 b2
      by_cases h : b1 = b2
      · simp only [if_pos h, le_refl]
      · simp only [if_neg h]; exact hinter b1 b2 h
    calc ∑ b1 : Box, ∑ b2 : Box,
          (if b1 = b2 then (0:ℚ) else ((balls b1 ∩ balls b2).card : ℚ))
        ≤ ∑ b1 : Box, ∑ b2 : Box, (if b1 = b2 then (0:ℚ) else 1) := by
            apply Finset.sum_le_sum; intro b1 _
            apply Finset.sum_le_sum; intro b2 _
            exact h1 b1 b2
      _ = 56 := by
            have hinner : ∀ b1 : Box, (∑ b2 : Box, (if b1 = b2 then (0:ℚ) else 1)) = 7 := by
              intro b1
              have hsplit : (∑ b2 : Box, (if b1 = b2 then (0:ℚ) else 1))
                  = (∑ b2 : Box, (1:ℚ)) - (∑ b2 : Box, (if b1 = b2 then (1:ℚ) else 0)) := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro b2 _
                by_cases h : b1 = b2 <;> simp [h]
              have hone : (∑ b2 : Box, (if b1 = b2 then (1:ℚ) else 0)) = 1 := by
                rw [Finset.sum_eq_single b1]
                · simp
                · intro b2 _ hb2; rw [if_neg (fun h => hb2 h.symm)]
                · intro h; exact absurd (Finset.mem_univ b1) h
              rw [hsplit, hone]
              rw [Finset.sum_const, Finset.card_univ, hB, nsmul_eq_mul]
              norm_num
            simp only [hinner]
            rw [Finset.sum_const, Finset.card_univ, hB, nsmul_eq_mul]
            norm_num
  -- sum d^2 = 48 + offdiag ≤ 104
  have hsq_le : ∑ c : Color, (d c)^2 ≤ 104 := by
    rw [hsq, hoff, hdiag]
    linarith [hoffb]
  -- contradiction with CS
  have : (48:ℚ)^2 ≤ 22 * 104 := by linarith [hCS, hsq_le]
  norm_num at this
