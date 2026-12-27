import Mathlib

/-
Determine all functions $f: \mathbb{Z} \rightarrow \mathbb{Z}$ such that, for all $x, y \in \mathbb{Z}$, we have \[ f(2x)+2f(y)=f(f(x+y)).\]

-/
theorem PBBasic001 :
    {f : ℤ → ℤ | ∀ x y, f (2 * x) + 2 * f y = f (f (x + y))}
      = {0} ∪ {(fun x ↦ 2 * x + c)| (c : ℤ)} := by
  ext f
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · intro h
    have hf : ∀ y : ℤ, f (f y) = 2 * f y + f 0 := by
      intro y
      have h0 := h 0 y
      simp only [mul_zero, zero_add] at h0
      linarith
    have h2 : ∀ x : ℤ, f (2 * x) = 2 * f x - f 0 := by
      intro x
      have hx := h x 0
      simp only [add_zero] at hx
      linarith [hx, hf x]
    have hadd : ∀ x y : ℤ, f (x + y) = f x + f y - f 0 := by
      intro x y
      linarith [h x y, h2 x, hf (x + y)]
    set c : ℤ := f 0
    set d : ℤ := f 1 - c
    have hlin : ∀ z : ℤ, f z = c + d * z := by
      intro z
      induction z using Int.induction_on with
      | zero => simp [c]
      | succ n ih =>
          have hstep := hadd (n : ℤ) 1
          have h1 : f 1 = c + d := by simp [d]
          rw [hstep, ih, h1]
          ring
      | pred n ih =>
          have hstep := hadd (-(n : ℤ) - 1) 1
          have hsum : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by ring
          rw [hsum] at hstep
          have h1 : f 1 = c + d := by simp [d]
          have hval : f (-(n : ℤ) - 1) = f (-(n : ℤ)) - f 1 + c := by linarith
          rw [hval, ih, h1]
          ring
    have hpoly : ∀ y : ℤ,
        c + d * (c + d * y) = 2 * (c + d * y) + c := by
      intro y
      calc
        c + d * (c + d * y) = c + d * (f y) := by rw [hlin y]
        _ = f (f y) := (hlin (f y)).symm
        _ = 2 * f y + c := by simpa [c] using hf y
        _ = 2 * (c + d * y) + c := by rw [hlin y]
    have hc : c * (d - 2) = 0 := by
      have h0 := hpoly 0
      nlinarith [h0]
    have hd : d * (d - 2) = 0 := by
      have h0 := hpoly 0
      have h1 := hpoly 1
      nlinarith
    rcases mul_eq_zero.mp hd with hd0 | hd2
    · have hc0 : c = 0 := by
        rw [hd0] at hc
        nlinarith
      left
      funext z
      rw [hlin z, hd0, hc0]
      simp
    · have hd2' : d = 2 := by linarith
      right
      refine ⟨c, ?_⟩
      funext z
      rw [hlin z, hd2']
      ring
  · intro hf
    rcases hf with hf0 | ⟨c, rfl⟩
    · subst f
      intro x y
      simp
    · intro x y
      simp only
      ring
