import Mathlib

def move (k : Fin 2021) (order : Fin 2021 ≃ Fin 2021) : Fin 2021 ≃ Fin 2021 :=
  -- order.symm k is the number of the hole of the k-th walnut
  order.trans (Equiv.swap (order (finRotate _ (order.symm k))) (order ((finRotate _).symm (order.symm k))))

def performMoves (originalOrder : Fin 2021 ≃ Fin 2021) : (Fin 2021) → (Fin 2021 ≃ Fin 2021)
  | 0 => originalOrder
  | ⟨n + 1, lt⟩ => move ⟨n, by omega⟩ (performMoves originalOrder ⟨n, lt_trans (by omega) lt⟩)

private lemma performMoves_zero (orig : Fin 2021 ≃ Fin 2021) :
    performMoves orig ⟨0, by omega⟩ = orig := by
  change performMoves orig 0 = orig
  rw [performMoves]

private lemma performMoves_succ (orig : Fin 2021 ≃ Fin 2021) (n : ℕ) (lt : n + 1 < 2021) :
    performMoves orig ⟨n + 1, lt⟩ = move ⟨n, by omega⟩ (performMoves orig ⟨n, by omega⟩) := by
  rw [performMoves]

private lemma rot_val (i : Fin 2021) :
    (finRotate 2021 i : ℕ) = if i.1 < 2020 then i.1 + 1 else 0 := by
  by_cases h : i.1 < 2020
  · have hne : i ≠ Fin.last 2020 := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    rw [if_pos h, coe_finRotate_of_ne_last hne]
  · have heq : i = Fin.last 2020 := Fin.ext (by simp; omega)
    rw [if_neg h, heq, finRotate_last]
    rfl

private lemma rot_symm_val (i : Fin 2021) :
    ((finRotate 2021).symm i : ℕ) = if i.1 = 0 then 2020 else i.1 - 1 := by
  have h : finRotate 2021 ((finRotate 2021).symm i) = i := Equiv.apply_symm_apply _ _
  have hv := congrArg Fin.val h
  rw [rot_val] at hv
  have hlt := ((finRotate 2021).symm i).2
  split_ifs at hv ⊢ <;> omega

private lemma move_apply (k : Fin 2021) (order : Fin 2021 ≃ Fin 2021) (x : Fin 2021) :
    move k order x =
      if x = finRotate 2021 (order.symm k) then order ((finRotate 2021).symm (order.symm k))
      else if x = (finRotate 2021).symm (order.symm k) then order (finRotate 2021 (order.symm k))
      else order x := by
  unfold move
  simp only [Equiv.trans_apply]
  by_cases h1 : x = finRotate 2021 (order.symm k)
  · rw [if_pos h1, h1, Equiv.swap_apply_left]
  · rw [if_neg h1]
    by_cases h2 : x = (finRotate 2021).symm (order.symm k)
    · rw [if_pos h2, h2, Equiv.swap_apply_right]
    · rw [if_neg h2]
      exact Equiv.swap_apply_of_ne_of_ne (order.injective.ne h1) (order.injective.ne h2)

private lemma symm_eq_of_apply {e : Fin 2021 ≃ Fin 2021} {a b : Fin 2021} (h : e a = b) :
    e.symm b = a :=
  (e.symm_apply_eq).mpr h.symm

private lemma move_val (k : Fin 2021) (order : Fin 2021 ≃ Fin 2021) (h : Fin 2021)
    (hh : order h = k) (x : Fin 2021) :
    (move k order x : ℕ) =
      if x.1 = (finRotate 2021 h : ℕ) then (order ((finRotate 2021).symm h) : ℕ)
      else if x.1 = ((finRotate 2021).symm h : ℕ) then (order (finRotate 2021 h) : ℕ)
      else (order x : ℕ) := by
  have hsymm : order.symm k = h := symm_eq_of_apply hh
  rw [move_apply, hsymm]
  by_cases h1 : x = finRotate 2021 h
  · have h1v : x.1 = (finRotate 2021 h : ℕ) := congrArg Fin.val h1
    rw [if_pos h1, if_pos h1v]
  · have h1v : x.1 ≠ (finRotate 2021 h : ℕ) := fun hv => h1 (Fin.ext hv)
    rw [if_neg h1, if_neg h1v]
    by_cases h2 : x = (finRotate 2021).symm h
    · have h2v : x.1 = ((finRotate 2021).symm h : ℕ) := congrArg Fin.val h2
      rw [if_pos h2, if_pos h2v]
    · have h2v : x.1 ≠ ((finRotate 2021).symm h : ℕ) := fun hv => h2 (Fin.ext hv)
      rw [if_neg h2, if_neg h2v]

private def origOrder : Fin 2021 ≃ Fin 2021 := (finRotate 2021).symm

private def stateEvenVal (m x : ℕ) : ℕ :=
  if x < 2 * m - 1 then x + 1
  else if x = 2 * m - 1 then 2019
  else if x = 2 * m then 2020
  else if x < 2020 then x - 1
  else 0

private def stateOddVal (m x : ℕ) : ℕ :=
  if x < 2 * m - 1 then x + 1
  else if x = 2 * m - 1 then 2019
  else if x = 2 * m then 2 * m + 1
  else if x = 2 * m + 1 then 2 * m
  else if x = 2 * m + 2 then 2020
  else if x < 2020 then x - 1
  else 0

private lemma state_0 (x : Fin 2021) :
    (performMoves origOrder ⟨0, by omega⟩ x : ℕ) = if x.1 = 0 then 2020 else x.1 - 1 := by
  rw [performMoves_zero]
  exact rot_symm_val x

private lemma pos_0 : performMoves origOrder ⟨0, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext; rw [state_0]; norm_num

private lemma state_1 (x : Fin 2021) :
    (performMoves origOrder ⟨1, by omega⟩ x : ℕ) =
      if x.1 = 0 then 1 else if x.1 = 2 then 2020 else x.1 - 1 := by
  rw [performMoves_succ origOrder 0 (by omega), move_val _ _ ⟨1, by omega⟩ pos_0 x]
  have hr1 : (finRotate 2021 ⟨1, by omega⟩ : ℕ) = 2 := by rw [rot_val]; norm_num
  have hr2 : ((finRotate 2021).symm ⟨1, by omega⟩ : ℕ) = 0 := by rw [rot_symm_val]; norm_num
  have hv1 : (performMoves origOrder ⟨0, by omega⟩ (finRotate 2021 ⟨1, by omega⟩) : ℕ) = 1 := by
    rw [state_0, hr1]; norm_num
  have hv2 : (performMoves origOrder ⟨0, by omega⟩ ((finRotate 2021).symm ⟨1, by omega⟩) : ℕ) = 2020 := by
    rw [state_0, hr2]; norm_num
  rw [hr1, hr2, hv1, hv2, state_0]
  split_ifs <;> omega

private lemma pos_1 : performMoves origOrder ⟨1, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  apply Fin.ext; rw [state_1]; norm_num

private lemma state_2 (x : Fin 2021) :
    (performMoves origOrder ⟨2, by omega⟩ x : ℕ) = stateEvenVal 1 x.1 := by
  rw [performMoves_succ origOrder 1 (by omega), move_val _ _ ⟨0, by omega⟩ pos_1 x]
  have hr1 : (finRotate 2021 ⟨0, by omega⟩ : ℕ) = 1 := by rw [rot_val]; norm_num
  have hr2 : ((finRotate 2021).symm ⟨0, by omega⟩ : ℕ) = 2020 := by rw [rot_symm_val]; norm_num
  have hv1 : (performMoves origOrder ⟨1, by omega⟩ (finRotate 2021 ⟨0, by omega⟩) : ℕ) = 0 := by
    rw [state_1, hr1]; norm_num
  have hv2 : (performMoves origOrder ⟨1, by omega⟩ ((finRotate 2021).symm ⟨0, by omega⟩) : ℕ) = 2019 := by
    rw [state_1, hr2]; norm_num
  rw [hr1, hr2, hv1, hv2, state_1]
  have hx := x.2
  simp only [stateEvenVal]
  split_ifs <;> omega

private lemma step_even_to_odd (m : ℕ) (hm : 1 ≤ m) (hm2 : m ≤ 1008)
    (hcur : ∀ x : Fin 2021, (performMoves origOrder ⟨2 * m, by omega⟩ x : ℕ) = stateEvenVal m x.1)
    (x : Fin 2021) :
    (performMoves origOrder ⟨2 * m + 1, by omega⟩ x : ℕ) = stateOddVal m x.1 := by
  have hh : performMoves origOrder ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩ = ⟨2 * m, by omega⟩ := by
    apply Fin.ext
    rw [hcur]
    simp only [stateEvenVal]
    split_ifs <;> omega
  rw [performMoves_succ origOrder (2 * m) (by omega), move_val _ _ ⟨2 * m + 1, by omega⟩ hh x]
  have hr1 : (finRotate 2021 ⟨2 * m + 1, by omega⟩ : ℕ) = 2 * m + 2 := by
    rw [rot_val]
    rw [if_pos (show (⟨2 * m + 1, by omega⟩ : Fin 2021).1 < 2020 by dsimp; omega)]
  have hr2 : ((finRotate 2021).symm ⟨2 * m + 1, by omega⟩ : ℕ) = 2 * m := by
    rw [rot_symm_val]
    rw [if_neg (show (⟨2 * m + 1, by omega⟩ : Fin 2021).1 ≠ 0 by dsimp; omega)]
    exact Nat.add_sub_cancel (2 * m) 1
  have hv1 : (performMoves origOrder ⟨2 * m, by omega⟩ (finRotate 2021 ⟨2 * m + 1, by omega⟩) : ℕ) = 2 * m + 1 := by
    rw [hcur, hr1]; simp only [stateEvenVal]; split_ifs <;> omega
  have hv2 : (performMoves origOrder ⟨2 * m, by omega⟩ ((finRotate 2021).symm ⟨2 * m + 1, by omega⟩) : ℕ) = 2020 := by
    rw [hcur, hr2]; simp only [stateEvenVal]; split_ifs <;> omega
  rw [hr1, hr2, hv1, hv2, hcur]
  have hx := x.2
  simp only [stateEvenVal, stateOddVal]
  by_cases c1 : x.1 = 2 * m + 2
  · rw [if_pos c1]; split_ifs <;> omega
  · rw [if_neg c1]
    by_cases c2 : x.1 = 2 * m
    · rw [if_pos c2]; split_ifs <;> omega
    · rw [if_neg c2]; split_ifs <;> omega

private lemma step_odd_to_even (m : ℕ) (hm : 1 ≤ m) (hm2 : m ≤ 1008)
    (hcur : ∀ x : Fin 2021, (performMoves origOrder ⟨2 * m + 1, by omega⟩ x : ℕ) = stateOddVal m x.1)
    (x : Fin 2021) :
    (performMoves origOrder ⟨2 * (m + 1), by omega⟩ x : ℕ) = stateEvenVal (m + 1) x.1 := by
  have hh : performMoves origOrder ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩ = ⟨2 * m + 1, by omega⟩ := by
    apply Fin.ext
    rw [hcur]
    simp only [stateOddVal]
    split_ifs <;> omega
  have hidx : (⟨2 * (m + 1), by omega⟩ : Fin 2021) = ⟨(2 * m + 1) + 1, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  rw [hidx, performMoves_succ origOrder (2 * m + 1) (by omega), move_val _ _ ⟨2 * m, by omega⟩ hh x]
  have hr1 : (finRotate 2021 ⟨2 * m, by omega⟩ : ℕ) = 2 * m + 1 := by
    rw [rot_val]
    rw [if_pos (show (⟨2 * m, by omega⟩ : Fin 2021).1 < 2020 by dsimp; omega)]
  have hr2 : ((finRotate 2021).symm ⟨2 * m, by omega⟩ : ℕ) = 2 * m - 1 := by
    rw [rot_symm_val]
    rw [if_neg (show (⟨2 * m, by omega⟩ : Fin 2021).1 ≠ 0 by dsimp; omega)]
  have hv1 : (performMoves origOrder ⟨2 * m + 1, by omega⟩ (finRotate 2021 ⟨2 * m, by omega⟩) : ℕ) = 2 * m := by
    rw [hcur, hr1]; simp only [stateOddVal]; split_ifs <;> omega
  have hv2 : (performMoves origOrder ⟨2 * m + 1, by omega⟩ ((finRotate 2021).symm ⟨2 * m, by omega⟩) : ℕ) = 2019 := by
    rw [hcur, hr2]; simp only [stateOddVal]; split_ifs <;> omega
  rw [hr1, hr2, hv1, hv2, hcur]
  have hx := x.2
  simp only [stateEvenVal, stateOddVal]
  by_cases c1 : x.1 = 2 * m + 1
  · rw [if_pos c1]; split_ifs <;> omega
  · rw [if_neg c1]
    by_cases c2 : x.1 = 2 * m - 1
    · rw [if_pos c2]; split_ifs <;> omega
    · rw [if_neg c2]; split_ifs <;> omega

private lemma state_even (m : ℕ) (hm : 1 ≤ m) (hm2 : m ≤ 1009) (x : Fin 2021) :
    (performMoves origOrder ⟨2 * m, by omega⟩ x : ℕ) = stateEvenVal m x.1 := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; exact state_2 x
    · exact step_odd_to_even m (by omega) (by omega)
        (step_even_to_odd m (by omega) (by omega) (ih (by omega) (by omega))) x

private lemma state_odd (m : ℕ) (hm : 1 ≤ m) (hm2 : m ≤ 1008) (x : Fin 2021) :
    (performMoves origOrder ⟨2 * m + 1, by omega⟩ x : ℕ) = stateOddVal m x.1 :=
  step_even_to_odd m hm hm2 (state_even m hm (by omega)) x

private lemma pos_even (m : ℕ) (hm : 1 ≤ m) (hm2 : m ≤ 1009) :
    performMoves origOrder ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩ = ⟨2 * m, by omega⟩ := by
  apply Fin.ext
  rw [state_even m hm hm2]
  simp only [stateEvenVal]
  split_ifs <;> omega

private lemma pos_odd (m : ℕ) (hm : 1 ≤ m) (hm2 : m ≤ 1008) :
    performMoves origOrder ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩ = ⟨2 * m + 1, by omega⟩ := by
  apply Fin.ext
  rw [state_odd m hm hm2]
  simp only [stateOddVal]
  split_ifs <;> omega

private lemma state_2019 (x : Fin 2021) :
    (performMoves origOrder ⟨2019, by omega⟩ x : ℕ) =
      if x.1 = 2020 then 2020 else if x.1 = 2018 then 0 else stateEvenVal 1009 x.1 := by
  have h2018 : ∀ y : Fin 2021, (performMoves origOrder ⟨2018, by omega⟩ y : ℕ) = stateEvenVal 1009 y.1 :=
    state_even 1009 (by omega) (by omega)
  have hh2018 : performMoves origOrder ⟨2018, by omega⟩ ⟨2019, by omega⟩ = ⟨2018, by omega⟩ :=
    pos_even 1009 (by omega) (by omega)
  rw [performMoves_succ origOrder 2018 (by omega), move_val _ _ ⟨2019, by omega⟩ hh2018 x]
  have hr1 : (finRotate 2021 ⟨2019, by omega⟩ : ℕ) = 2020 := by rw [rot_val]; norm_num
  have hr2 : ((finRotate 2021).symm ⟨2019, by omega⟩ : ℕ) = 2018 := by rw [rot_symm_val]; norm_num
  have hv1 : (performMoves origOrder ⟨2018, by omega⟩ (finRotate 2021 ⟨2019, by omega⟩) : ℕ) = 0 := by
    rw [h2018, hr1]; simp only [stateEvenVal]; norm_num
  have hv2 : (performMoves origOrder ⟨2018, by omega⟩ ((finRotate 2021).symm ⟨2019, by omega⟩) : ℕ) = 2020 := by
    rw [h2018, hr2]; simp only [stateEvenVal]; norm_num
  rw [hr1, hr2, hv1, hv2, h2018]

private lemma pos_2019 : performMoves origOrder ⟨2019, by omega⟩ ⟨2017, by omega⟩ = ⟨2019, by omega⟩ := by
  apply Fin.ext
  rw [state_2019]
  simp only [stateEvenVal]
  norm_num

private lemma pos_2020 : performMoves origOrder ⟨2020, by omega⟩ ⟨2020, by omega⟩ = ⟨2020, by omega⟩ := by
  apply Fin.ext
  rw [performMoves_succ origOrder 2019 (by omega), move_val _ _ ⟨2017, by omega⟩ pos_2019 ⟨2020, by omega⟩]
  have hr1 : (finRotate 2021 ⟨2017, by omega⟩ : ℕ) = 2018 := by rw [rot_val]; norm_num
  have hr2 : ((finRotate 2021).symm ⟨2017, by omega⟩ : ℕ) = 2016 := by rw [rot_symm_val]; norm_num
  simp only [hr1, hr2, state_2019]
  norm_num

private lemma no_straddle (k h : Fin 2021) (hk : performMoves origOrder k h = k)
    (hnot : ¬ (min (finRotate 2021 h : ℕ) ((finRotate 2021).symm h : ℕ) < (k : ℕ) ∧
               (k : ℕ) < max (finRotate 2021 h : ℕ) ((finRotate 2021).symm h : ℕ))) :
    ¬ (min (finRotate 2021 ((performMoves origOrder k).symm k) : ℕ)
          ((finRotate 2021).symm ((performMoves origOrder k).symm k) : ℕ) < (k : ℕ) ∧
       (k : ℕ) < max (finRotate 2021 ((performMoves origOrder k).symm k) : ℕ)
          ((finRotate 2021).symm ((performMoves origOrder k).symm k) : ℕ)) := by
  rw [symm_eq_of_apply hk]
  exact hnot

/--
Clean Lean disproof showing that the CombiBench formalization of `imo_2021_p5` is false:
The formalized conclusion omits applying `performMoves originalOrder k` to the two adjacent
hole indices `finRotate _ h` and `(finRotate _).symm h`, so it compares the adjacent HOLE
numbers to `k` instead of the WALNUT numbers in those holes.
With `originalOrder = (finRotate 2021).symm`, no `k : Fin 2021` satisfies the formalized inequality.
-/
theorem imo_2021_p5_disproof :
    ¬ (∀ originalOrder : Fin 2021 ≃ Fin 2021,
      ∃ k, min (finRotate _ ((performMoves originalOrder k).symm k) : ℕ)
          ((finRotate _).symm ((performMoves originalOrder k).symm k) : ℕ) < (k : ℕ) ∧
        (k : ℕ) < max (finRotate _ ((performMoves originalOrder k).symm k) : ℕ)
          ((finRotate _).symm ((performMoves originalOrder k).symm k) : ℕ)) := by
  intro hall
  rcases hall origOrder with ⟨k, hk⟩
  by_cases hk0 : k.1 = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0] at hk
    refine no_straddle _ _ pos_0 ?_ hk
    rw [rot_val, rot_symm_val]; norm_num
  · by_cases hk1 : k.1 = 1
    · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1] at hk
      refine no_straddle _ _ pos_1 ?_ hk
      rw [rot_val, rot_symm_val]; norm_num
    · by_cases hk2019 : k.1 = 2019
      · rw [show k = ⟨2019, by omega⟩ from Fin.ext hk2019] at hk
        refine no_straddle _ _ pos_2019 ?_ hk
        rw [rot_val, rot_symm_val]; norm_num
      · by_cases hk2020 : k.1 = 2020
        · rw [show k = ⟨2020, by omega⟩ from Fin.ext hk2020] at hk
          refine no_straddle _ _ pos_2020 ?_ hk
          rw [rot_val, rot_symm_val]; norm_num
        · rcases Nat.even_or_odd k.1 with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hkEq : k = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hkEq] at hk
            refine no_straddle _ _ (pos_even m (by omega) (by omega)) ?_ hk
            rw [rot_val, rot_symm_val]
            dsimp only
            split_ifs <;> omega
          · have hkEq : k = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hkEq] at hk
            refine no_straddle _ _ (pos_odd m (by omega) (by omega)) ?_ hk
            rw [rot_val, rot_symm_val]
            dsimp only
            split_ifs <;> omega

#print axioms imo_2021_p5_disproof
