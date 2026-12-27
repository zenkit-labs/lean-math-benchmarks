import Mathlib

private lemma pow_four_fifths_bound (m : ℕ) : (4 / 5 : ℝ) ^ m * (1 + (m : ℝ) / 4) ≤ 1 := by
  have h1 : (1 + (m : ℝ) / 4) ≤ (5 / 4 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ n ih =>
      push_cast
      have hnonneg : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
      have hstep : 1 + ((n : ℝ) + 1) / 4 ≤ (1 + (n : ℝ) / 4) * (5 / 4) := by linarith
      have hmul : (1 + (n : ℝ) / 4) * (5 / 4) ≤ (5 / 4 : ℝ) ^ n * (5 / 4) :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      have hpow : (5 / 4 : ℝ) ^ n * (5 / 4) = (5 / 4 : ℝ) ^ (n + 1) := by ring
      linarith
  have hpos : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ m := by positivity
  calc
    (4 / 5 : ℝ) ^ m * (1 + (m : ℝ) / 4) ≤ (4 / 5 : ℝ) ^ m * (5 / 4 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left h1 hpos
    _ = ((4 / 5 : ℝ) * (5 / 4 : ℝ)) ^ m := by rw [← mul_pow]
    _ = 1 := by norm_num

private lemma four_fifths_small (α β : ℝ) (hβne : β ≠ 0) :
    ∃ k : ℕ, |(4 / 5 : ℝ) * α * (4 / 5 : ℝ) ^ (2 * k)| < (5 / 4 : ℝ) * |β| ∧
      |(4 / 5 : ℝ) * α * (4 / 5 : ℝ) ^ (2 * k + 1)| < (5 / 4 : ℝ) * |β| := by
  have hβpos : 0 < |β| := abs_pos.mpr hβne
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |α| / |β|)
  have hk_bound : ∀ m : ℕ, 2 * k ≤ m → |(4 / 5 : ℝ) * α * (4 / 5 : ℝ) ^ m| < (5 / 4 : ℝ) * |β| := by
    intro m hm
    have hm_real : (2 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos1 : (0 : ℝ) < 1 + (m : ℝ) / 4 := by positivity
    have hpb := pow_four_fifths_bound m
    have h45le : (4 / 5 : ℝ) ^ m ≤ 1 / (1 + (m : ℝ) / 4) := by
      rw [le_div_iff₀ hpos1]
      exact hpb
    have h45nonneg : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ m := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5), abs_of_nonneg h45nonneg]
    have h1 : (4 / 5 : ℝ) * |α| * (4 / 5 : ℝ) ^ m ≤ (4 / 5 : ℝ) * |α| / (1 + (m : ℝ) / 4) := by
      calc
        (4 / 5 : ℝ) * |α| * (4 / 5 : ℝ) ^ m
          ≤ (4 / 5 : ℝ) * |α| * (1 / (1 + (m : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left h45le (by positivity)
        _ = (4 / 5 : ℝ) * |α| / (1 + (m : ℝ) / 4) := by ring
    have hk2 : 2 * |α| < |β| * (k : ℝ) := by
      rw [div_lt_iff₀ hβpos] at hk
      linarith
    have h3 : |β| * (2 * (k : ℝ)) ≤ |β| * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_real hβpos.le
    have h2 : (4 / 5 : ℝ) * |α| < (5 / 4 : ℝ) * |β| * (1 + (m : ℝ) / 4) := by
      have ha : 0 ≤ |α| := abs_nonneg α
      linarith
    have h4 : (4 / 5 : ℝ) * |α| / (1 + (m : ℝ) / 4) < (5 / 4 : ℝ) * |β| := by
      rwa [div_lt_iff₀ hpos1]
    linarith
  exact ⟨k, hk_bound (2 * k) (le_refl _), hk_bound (2 * k + 1) (Nat.le_succ _)⟩

private lemma alternating_contradiction (u : ℕ → ℝ) (α β : ℝ) (hβne : β ≠ 0)
    (hu_diff : ∀ m, (4 : ℝ) ^ m * (u m - u (m + 1)) =
      (4 / 5 : ℝ) * α * (4 / 5 : ℝ) ^ m + (5 / 4 : ℝ) * β * (-1 : ℝ) ^ m)
    (hmono_u : (∀ m, u m ≤ u (m + 1)) ∨ (∀ m, u (m + 1) ≤ u m)) : False := by
  obtain ⟨k, hbe, hbo⟩ := four_fifths_small α β hβne
  have heven := hu_diff (2 * k)
  have hodd := hu_diff (2 * k + 1)
  have hpowe : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
  have hpowo : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
  rw [hpowe, mul_one] at heven
  rw [hpowo] at hodd
  have h4e : (0 : ℝ) < (4 : ℝ) ^ (2 * k) := by positivity
  have h4o : (0 : ℝ) < (4 : ℝ) ^ (2 * k + 1) := by positivity
  have hsigns :
      (0 < u (2 * k) - u (2 * k + 1) ∧ u (2 * k + 1) - u (2 * k + 2) < 0) ∨
      (u (2 * k) - u (2 * k + 1) < 0 ∧ 0 < u (2 * k + 1) - u (2 * k + 2)) := by
    rcases lt_or_gt_of_ne hβne with hneg | hpos
    · right
      have habs : |β| = -β := abs_of_neg hneg
      rw [habs] at hbe hbo
      have h1 : (4 : ℝ) ^ (2 * k) * (u (2 * k) - u (2 * k + 1)) < 0 := by
        rw [heven]; linarith [(abs_lt.mp hbe).2]
      have h2 : 0 < (4 : ℝ) ^ (2 * k + 1) * (u (2 * k + 1) - u (2 * k + 2)) := by
        rw [hodd]; linarith [(abs_lt.mp hbo).1]
      exact ⟨(mul_neg_iff.mp h1).resolve_right (fun h => by linarith) |>.2,
             (mul_pos_iff.mp h2).resolve_right (fun h => by linarith) |>.2⟩
    · left
      have habs : |β| = β := abs_of_pos hpos
      rw [habs] at hbe hbo
      have h1 : 0 < (4 : ℝ) ^ (2 * k) * (u (2 * k) - u (2 * k + 1)) := by
        rw [heven]; linarith [(abs_lt.mp hbe).1]
      have h2 : (4 : ℝ) ^ (2 * k + 1) * (u (2 * k + 1) - u (2 * k + 2)) < 0 := by
        rw [hodd]; linarith [(abs_lt.mp hbo).2]
      exact ⟨(mul_pos_iff.mp h1).resolve_right (fun h => by linarith) |>.2,
             (mul_neg_iff.mp h2).resolve_right (fun h => by linarith) |>.2⟩
  rcases hmono_u with hinc | hdec
  · have h1 := hinc (2 * k)
    have h2 := hinc (2 * k + 1)
    rcases hsigns with ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith
  · have h1 := hdec (2 * k)
    have h2 := hdec (2 * k + 1)
    rcases hsigns with ⟨_, hb⟩ | ⟨ha, _⟩ <;> linarith

private lemma key_eq (g : ℝ → ℝ) (hg : StrictMono g) (hsurj : g.Surjective)
    (heq : ∀ x, g (g x) = g x + 20 * x) (x : ℝ) : g x = 5 * x := by
  let e : ℝ ≃ ℝ := Equiv.ofBijective g ⟨hg.injective, hsurj⟩
  let h : ℝ → ℝ := e.symm
  have hgh : ∀ y, g (h y) = y := fun y => e.apply_symm_apply y
  have hhg : ∀ y, h (g y) = y := fun y => e.symm_apply_apply y
  have hmono : Monotone h := by
    intro a b hab
    by_contra hlt
    push_neg at hlt
    have : g (h b) < g (h a) := hg hlt
    rw [hgh, hgh] at this
    linarith
  let u : ℕ → ℝ := fun m => h^[m] (g x)
  have hu0 : u 0 = g x := rfl
  have hu1 : u 1 = x := by simp [u, hhg]
  have hurec : ∀ m, u m = u (m + 1) + 20 * u (m + 2) := by
    intro m
    have h1 : g (u (m + 1)) = u m := by
      simp only [u, Function.iterate_succ_apply', hgh]
    have h2 : g (u (m + 2)) = u (m + 1) := by
      simp only [u, Function.iterate_succ_apply', hgh]
    have h3 := heq (u (m + 2))
    rw [h2, h1] at h3
    exact h3
  let α : ℝ := (5 * g x + 20 * x) / 9
  let β : ℝ := (4 * g x - 20 * x) / 9
  have hu_closed : ∀ m, u m = α * (1 / 5 : ℝ) ^ m + β * (-1 / 4 : ℝ) ^ m ∧
      u (m + 1) = α * (1 / 5 : ℝ) ^ (m + 1) + β * (-1 / 4 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [hu0]; simp only [pow_zero, mul_one, α, β]; ring
      · rw [hu1]; simp only [α, β]; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr := hurec k
      rw [ih.1, ih.2] at hr
      have : 20 * u (k + 2) = 20 * (α * (1 / 5 : ℝ) ^ (k + 2) + β * (-1 / 4 : ℝ) ^ (k + 2)) := by
        calc
          20 * u (k + 2) = α * (1 / 5 : ℝ) ^ k + β * (-1 / 4 : ℝ) ^ k -
              (α * (1 / 5 : ℝ) ^ (k + 1) + β * (-1 / 4 : ℝ) ^ (k + 1)) := by linarith
          _ = 20 * (α * (1 / 5 : ℝ) ^ (k + 2) + β * (-1 / 4 : ℝ) ^ (k + 2)) := by ring
      linarith
  have hu_diff : ∀ m, (4 : ℝ) ^ m * (u m - u (m + 1)) =
      (4 / 5 : ℝ) * α * (4 / 5 : ℝ) ^ m + (5 / 4 : ℝ) * β * (-1 : ℝ) ^ m := by
    intro m
    have hm1 := (hu_closed m).1
    have hm2 := (hu_closed m).2
    rw [hm1, hm2]
    have hpow1 : (4 : ℝ) ^ m * (1 / 5 : ℝ) ^ m = (4 / 5 : ℝ) ^ m := by
      rw [← mul_pow]; ring
    have hpow2 : (4 : ℝ) ^ m * (-1 / 4 : ℝ) ^ m = (-1 : ℝ) ^ m := by
      rw [← mul_pow]; ring
    calc
      (4 : ℝ) ^ m * (α * (1 / 5 : ℝ) ^ m + β * (-1 / 4 : ℝ) ^ m -
          (α * (1 / 5 : ℝ) ^ (m + 1) + β * (-1 / 4 : ℝ) ^ (m + 1)))
        = (4 / 5 : ℝ) * α * ((4 : ℝ) ^ m * (1 / 5 : ℝ) ^ m) +
            (5 / 4 : ℝ) * β * ((4 : ℝ) ^ m * (-1 / 4 : ℝ) ^ m) := by ring
      _ = (4 / 5 : ℝ) * α * (4 / 5 : ℝ) ^ m + (5 / 4 : ℝ) * β * (-1 : ℝ) ^ m := by
            rw [hpow1, hpow2]
  have hmono_u : (∀ m, u m ≤ u (m + 1)) ∨ (∀ m, u (m + 1) ≤ u m) := by
    rcases le_total (u 0) (u 1) with hle | hle
    · left
      intro m
      induction m with
      | zero => exact hle
      | succ k ih =>
        simpa only [u, Function.iterate_succ_apply'] using hmono ih
    · right
      intro m
      induction m with
      | zero => exact hle
      | succ k ih =>
        simpa only [u, Function.iterate_succ_apply'] using hmono ih
  have hβ : β = 0 := by
    by_contra hβne
    exact alternating_contradiction u α β hβne hu_diff hmono_u
  have hβdef : (4 * g x - 20 * x) / 9 = 0 := hβ
  linarith

/-
Find all strictly increasing functions $g:\mathbb{R} \to \mathbb{R}$ such that:
(a) $g$ is surjective
(b) $g(g(x))=g(x)+20x.$

-/
theorem PBBasic004 :
    {g : ℝ → ℝ | StrictMono g ∧ g.Surjective ∧ ∀ x, g (g x) = g x + 20 * x}
      = {(fun x ↦ 5 * x)} := by
  ext g
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hs, he⟩
    funext x
    exact key_eq g hm hs he x
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x y h
      linarith
    · intro y
      refine ⟨y / 5, ?_⟩
      ring
    · intro x
      ring
