import Mathlib

private lemma pbbasic_class (f : ℝ → ℝ)
    (h : ∀ a b, (b - a) * f (f a) = a * f (a + f b)) :
    f = 0 ∨ ∃ k : ℝ, f = fun x ↦ -x + k := by
  have hf0 : f (f 0) = 0 := by
    have := h 0 1
    simpa using this
  by_cases h0 : f 0 = 0
  · by_cases hzero : f = 0
    · exact Or.inl hzero
    · right
      have hex : ∃ a, f a ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hzero (funext hcon)
      obtain ⟨a₀, ha₀⟩ := hex
      have hformula : ∀ a b, a ≠ 0 → a * f (a + f b) = (a - b) * f a := by
        intro a b ha
        have hff : f (f a) = -f a := by
          have hb0 := h a 0
          have : (-a) * f (f a) = a * f a := by
            simpa [h0] using hb0
          have : f (f a) = -f a := by
            field_simp [ha] at this ⊢
            linarith
          exact this
        have hab := h a b
        rw [hff] at hab
        linarith
      have hinj : Function.Injective f := by
        intro u v huv
        have ha0ne : a₀ ≠ 0 := by
          intro ha; subst ha; exact ha₀ h0
        have h1 := hformula a₀ u ha0ne
        have h2 := hformula a₀ v ha0ne
        rw [huv] at h1
        have : (a₀ - u) * f a₀ = (a₀ - v) * f a₀ := by linarith
        have := congrArg (fun z => z / f a₀) this
        field_simp [ha₀] at this
        linarith
      apply Exists.intro 0
      funext x
      by_cases hx : x = 0
      · subst hx; simp [h0]
      · have hxx := h x x
        have : x * f (x + f x) = 0 := by simpa using hxx.symm
        have hz : f (x + f x) = 0 := by
          have := (mul_eq_zero.mp this); cases this with
          | inl hxzero => exact absurd hxzero hx
          | inr hz => exact hz
        have hz' : f (x + f x) = f 0 := by rw [hz, h0]
        have := hinj hz'
        linarith
  · right
    have hfc : f (f 0) = 0 := hf0
    -- E(f(0), b): (b - f 0) * f (f (f 0)) = f 0 * f (f 0 + f b)
    have hC : ∀ b, f (f 0 + f b) = b - f 0 := by
      intro b
      have hcb := h (f 0) b
      rw [hf0] at hcb
      have hne : f 0 ≠ 0 := h0
      have hcb' : f 0 * f (f 0 + f b) = f 0 * (b - f 0) := by
        linarith
      exact mul_left_cancel₀ hne hcb'
    have hinj : Function.Injective f := by
      intro u v huv
      have hu := hC u
      have hv := hC v
      rw [huv] at hu
      linarith
    have hzero_iff : ∀ x, f x = 0 ↔ x = f 0 := by
      intro x
      constructor
      · intro hx
        exact hinj (by simpa [hfc] using hx)
      · intro hx; subst hx; exact hfc
    apply Exists.intro (f 0)
    funext x
    by_cases hx : x = 0
    · subst hx; ring
    · have hxx := h x x
      have : x * f (x + f x) = 0 := by simpa using hxx.symm
      have hz : f (x + f x) = 0 := by
        have hm := mul_eq_zero.mp this
        rcases hm with hm | hm
        · exact absurd hm hx
        · exact hm
      have hxeq := (hzero_iff (x + f x)).mp hz
      linarith

theorem PBBasic003 :
    {f : ℝ → ℝ | ∀ a b, (b - a) * f (f a) = a * f (a + f b)}
      = {0} ∪ {(fun x ↦ - x + k) | (k : ℝ)} := by
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_setOf_eq]
  constructor
  · intro h
    rcases pbbasic_class f h with hf | ⟨k, hk⟩
    · exact Or.inl hf
    · exact Or.inr ⟨k, hk.symm⟩
  · intro h a b
    rcases h with hf | ⟨k, hk⟩
    · subst hf; simp
    · rw [← hk]
      simp only
      ring
