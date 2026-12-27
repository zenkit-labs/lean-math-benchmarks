import Mathlib

/-
Find all functions $f: \mathbb{R}^+ \to \mathbb{R}^+$ such that $$yf(yf(x)+1) = f(\frac{1}{x} + f(y))$$ for all $x, y \in \mathbb{R}^+$
-/
open Classical

private lemma pos_coe_div (x y : {x : ℝ // 0 < x}) :
    ((x / y : {x : ℝ // 0 < x}) : ℝ) = (x : ℝ) / (y : ℝ) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  simp [Positive.coe_inv]

private lemma pos_surjective (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
    (hf : ∀ x y, y * f (y * f x + 1) = f (1 / x + f y)) :
    Function.Surjective f := by
  intro t
  let x : {x : ℝ // 0 < x} := t + 1
  let y : {x : ℝ // 0 < x} := t / f x
  refine ⟨1 / x + f y, ?_⟩
  have harg : y * f x + 1 = x := by
    apply Subtype.ext
    have hfx : (f x : ℝ) ≠ 0 := ne_of_gt (f x).2
    simp only [x, y, Positive.coe_add]
    change (t : ℝ) / (f x : ℝ) * (f x : ℝ) + 1 = (t : ℝ) + 1
    field_simp [hfx]
  have hyfx : y * f x = t := by
    apply Subtype.ext
    have hfx : (f x : ℝ) ≠ 0 := ne_of_gt (f x).2
    change (t : ℝ) / (f x : ℝ) * (f x : ℝ) = (t : ℝ)
    field_simp [hfx]
  have h := hf x y
  rw [harg, hyfx] at h
  exact h.symm

private lemma pos_injective (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
    (hf : ∀ x y, y * f (y * f x + 1) = f (1 / x + f y)) :
    Function.Injective f := by
  have hsurj := pos_surjective f hf
  intro a b hab
  obtain ⟨y, hy⟩ := hsurj 1
  have h1 : f (1 / a + 1) = f (1 / b + 1) := by
    calc
      f (1 / a + 1) = f (1 / a + f y) := by rw [hy]
      _ = y * f (y * f a + 1) := (hf a y).symm
      _ = y * f (y * f b + 1) := by rw [hab]
      _ = f (1 / b + f y) := hf b y
      _ = f (1 / b + 1) := by rw [hy]
  obtain ⟨x, hx⟩ := hsurj (1 / (a * b))
  have ha_arg : a * f x + 1 = 1 / b + 1 := by
    apply Subtype.ext
    have ha : (a : ℝ) ≠ 0 := ne_of_gt a.2
    have hb : (b : ℝ) ≠ 0 := ne_of_gt b.2
    rw [hx]
    simp only [Positive.coe_add, pos_coe_div]
    change (a : ℝ) * ((1 : ℝ) / ((a : ℝ) * (b : ℝ))) + 1 = 1 / (b : ℝ) + 1
    field_simp [ha, hb]
  have hb_arg : b * f x + 1 = 1 / a + 1 := by
    apply Subtype.ext
    have ha : (a : ℝ) ≠ 0 := ne_of_gt a.2
    have hb : (b : ℝ) ≠ 0 := ne_of_gt b.2
    rw [hx]
    simp only [Positive.coe_add, pos_coe_div]
    change (b : ℝ) * ((1 : ℝ) / ((a : ℝ) * (b : ℝ))) + 1 = 1 / (a : ℝ) + 1
    field_simp [ha, hb]
  have h2 : a * f (1 / b + 1) = b * f (1 / a + 1) := by
    calc
      a * f (1 / b + 1) = a * f (a * f x + 1) := by rw [ha_arg]
      _ = f (1 / x + f a) := hf x a
      _ = f (1 / x + f b) := by rw [hab]
      _ = b * f (b * f x + 1) := (hf x b).symm
      _ = b * f (1 / a + 1) := by rw [hb_arg]
  rw [← h1] at h2
  have h2val := congrArg Subtype.val h2
  have hpos : (f (1 / a + 1) : ℝ) ≠ 0 := ne_of_gt (f (1 / a + 1)).2
  apply Subtype.ext
  exact mul_right_cancel₀ hpos h2val

private lemma aux_solve (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
    (hf : ∀ x y, y * f (y * f x + 1) = f (1 / x + f y)) :
    f = fun x ↦ 1 / x := by
  have hinj := pos_injective f hf
  let c : ℝ := (f 1 : ℝ) - 1
  have hform : ∀ x : {x : ℝ // 0 < x}, (f x : ℝ) = 1 / (x : ℝ) + c := by
    intro x
    have h := hf x 1
    simp only [one_mul] at h
    have heq : f x + 1 = 1 / x + f 1 := hinj h
    have hval := congrArg Subtype.val heq
    simp only [Positive.coe_add, pos_coe_div] at hval
    have h1 : (f x : ℝ) + 1 = 1 / (x : ℝ) + (f 1 : ℝ) := hval
    dsimp [c]
    linarith
  have hc : c = 0 := by
    let two : {x : ℝ // 0 < x} := 1 + 1
    have htwo : (two : ℝ) = 2 := by
      simp [two, Positive.coe_add]
      norm_num
    have h12 := congrArg Subtype.val (hf 1 two)
    have hval_lhs : ((two * f (two * f 1 + 1) : {x : ℝ // 0 < x}) : ℝ) =
        2 * (1 / (2 * (1 + c) + 1) + c) := by
      have harg : ((two * f 1 + 1 : {x : ℝ // 0 < x}) : ℝ) = 2 * (1 + c) + 1 := by
        simp only [Positive.coe_add]
        have hf1 : (f 1 : ℝ) = 1 + c := by dsimp [c]; ring
        change (two : ℝ) * (f 1 : ℝ) + 1 = 2 * (1 + c) + 1
        rw [htwo, hf1]
      change (two : ℝ) * (f (two * f 1 + 1) : ℝ) = 2 * (1 / (2 * (1 + c) + 1) + c)
      rw [htwo, hform, harg]
    have hval_rhs : ((f (1 / 1 + f two) : {x : ℝ // 0 < x}) : ℝ) =
        1 / (1 + (1 / 2 + c)) + c := by
      have harg : ((1 / 1 + f two : {x : ℝ // 0 < x}) : ℝ) = 1 + (1 / 2 + c) := by
        simp only [Positive.coe_add, pos_coe_div]
        rw [hform two, htwo]
        norm_num
      rw [hform, harg]
    rw [hval_lhs, hval_rhs] at h12
    have hc_gt : 0 < 1 + c := by
      have := (f 1).2
      dsimp [c]
      linarith
    have hfrac : 2 * (1 / (2 * (1 + c) + 1)) = 1 / (1 + (1 / 2 + c)) := by
      have hd : 2 * c + 3 ≠ 0 := by linarith
      have h1 : 2 * (1 + c) + 1 = 2 * c + 3 := by ring
      have h2 : 1 + (1 / 2 + c) = (2 * c + 3) / 2 := by ring
      rw [h1, h2]
      field_simp [hd]
    linarith
  funext x
  apply Subtype.ext
  rw [hform x, hc, add_zero, pos_coe_div]
  rfl

private lemma candidate_works :
    ∀ x y : {x : ℝ // 0 < x},
      y * (fun x : {x : ℝ // 0 < x} ↦ (1 / x : {x : ℝ // 0 < x}))
        (y * (fun x ↦ (1 / x : {x : ℝ // 0 < x})) x + 1)
        = (fun x : {x : ℝ // 0 < x} ↦ (1 / x : {x : ℝ // 0 < x}))
        (1 / x + (fun x ↦ (1 / x : {x : ℝ // 0 < x})) y) := by
  intro x y
  apply Subtype.ext
  have hx : 0 < (x : ℝ) := x.2
  have hy : 0 < (y : ℝ) := y.2
  simp only [Positive.coe_add, pos_coe_div]
  change (y : ℝ) * (1 / ((y : ℝ) * (1 / (x : ℝ)) + 1)) = 1 / (1 / (x : ℝ) + 1 / (y : ℝ))
  field_simp [hx.ne', hy.ne']

theorem PBAdvanced011 :
    {f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} | ∀ x y, y * f (y * f x + 1) = f (1 / x + f y)}
      = {fun x ↦ 1 / x} := by
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · exact aux_solve f
  · rintro rfl
    exact candidate_works
