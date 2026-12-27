import Mathlib

open RingTheory
/--Let \((R, \mathfrak{m})\) be a Noetherian local ring. Let \(x, y \in \mathfrak{m}\) be a regular
sequence of length \(2\). For any \(n \geq 2\) show that there do not exist \(a, b \in R\) with
\[
x^{n-1}y^{n-1} = a x^{n} + b y^{n}
\]-/
theorem not_exists_pow_sub_one_mul_pow_sub_one_eq {R : Type} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {n : ℕ} {x y : R} (hn : n ≥ 2) (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hy : y ∈ IsLocalRing.maximalIdeal R) (h : Sequence.IsRegular R [x, y]) :
    ¬ ∃ a b : R, x ^ (n - 1) * y ^ (n - 1) = a * x ^ n + b * y ^ n := by
  have h1 := (Sequence.isRegular_cons_iff R x [y]).mp h
  have hx_reg : IsSMulRegular R x := h1.1
  have hy_reg : IsSMulRegular (QuotSMulTop x R) y :=
    ((Sequence.isRegular_cons_iff (QuotSMulTop x R) y []).mp h1.2).1
  have hy_mod_x : ∀ r : R, (∃ t : R, y * r = x * t) → ∃ s : R, r = x * s := by
    rintro r ⟨t, ht⟩
    have h0 : y • (Submodule.Quotient.mk r : QuotSMulTop x R) = y • (0 : QuotSMulTop x R) := by
      rw [smul_zero]
      change Submodule.Quotient.mk (y * r) = (0 : QuotSMulTop x R)
      rw [ht, Submodule.Quotient.mk_eq_zero]
      exact ⟨t, Submodule.mem_top, rfl⟩
    have hmk0 : (Submodule.Quotient.mk r : QuotSMulTop x R) = 0 := hy_reg h0
    rw [Submodule.Quotient.mk_eq_zero] at hmk0
    rcases hmk0 with ⟨s, -, hs⟩
    exact ⟨s, hs.symm⟩
  have h_y_mod_xpow : ∀ k : ℕ, ∀ r : R, (∃ t : R, y * r = x ^ k * t) → ∃ s : R, r = x ^ k * s := by
    intro k
    induction k with
    | zero =>
      intro r _
      exact ⟨r, by simp⟩
    | succ k ih =>
      rintro r ⟨t, ht⟩
      obtain ⟨s, hs⟩ := ih r ⟨x * t, by rw [ht, pow_succ]; ring⟩
      have hmul : x ^ k • (y * s) = x ^ k • (x * t) := by
        simp only [smul_eq_mul]
        calc
          x ^ k * (y * s) = y * (x ^ k * s) := by ring
          _ = y * r := by rw [← hs]
          _ = x ^ (k + 1) * t := ht
          _ = x ^ k * (x * t) := by rw [pow_succ]; ring
      have hys : y * s = x * t := (hx_reg.pow k) hmul
      obtain ⟨u, hu⟩ := hy_mod_x s ⟨t, hys⟩
      refine ⟨u, ?_⟩
      rw [hs, hu, pow_succ]
      ring
  have h_ypow_mod_xpow : ∀ m k : ℕ, ∀ r : R,
      (∃ t : R, y ^ m * r = x ^ k * t) → ∃ s : R, r = x ^ k * s := by
    intro m
    induction m with
    | zero =>
      rintro k r ⟨t, ht⟩
      exact ⟨t, by simpa using ht⟩
    | succ m ih =>
      rintro k r ⟨t, ht⟩
      obtain ⟨s, hs⟩ := h_y_mod_xpow k (y ^ m * r) ⟨t, by rw [← ht, pow_succ]; ring⟩
      exact ih k r ⟨s, hs⟩
  have isUnit_one_sub_mem : ∀ z ∈ IsLocalRing.maximalIdeal R, IsUnit (1 - z) := by
    intro z hz
    rw [← IsLocalRing.not_mem_maximalIdeal]
    intro h1z
    have h1mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have := (IsLocalRing.maximalIdeal R).add_mem h1z hz
      simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  rintro ⟨a, b, hab⟩
  have hn1 : n = (n - 1) + 1 := by omega
  have hxn : x ^ n = x ^ (n - 1) * x := by conv_lhs => rw [hn1, pow_succ]
  have hyn : y ^ n = y ^ (n - 1) * y := by conv_lhs => rw [hn1, pow_succ]
  obtain ⟨c, hc⟩ := h_ypow_mod_xpow (n - 1) n (x ^ (n - 1) - b * y) ⟨a, by
    rw [mul_sub, ← mul_assoc, mul_comm (y ^ (n - 1)), hab, hyn]
    ring⟩
  have h1cx_unit : IsUnit (1 - c * x) :=
    isUnit_one_sub_mem (c * x) ((IsLocalRing.maximalIdeal R).mul_mem_left c hx)
  obtain ⟨u, hu⟩ := h1cx_unit
  have hux : x ^ (n - 1) * (u : R) = b * y := by
    rw [hu]
    have hc' : x ^ (n - 1) - b * y = x ^ (n - 1) * (c * x) := by
      rw [hc, hxn]; ring
    linear_combination hc'
  have hxpow_eq : x ^ (n - 1) = y * ((↑u⁻¹ : R) * b) := by
    calc
      x ^ (n - 1) = x ^ (n - 1) * (u : R) * (↑u⁻¹ : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = b * y * (↑u⁻¹ : R) := by rw [hux]
      _ = y * ((↑u⁻¹ : R) * b) := by ring
  obtain ⟨e, he⟩ := h_y_mod_xpow (n - 1) ((↑u⁻¹ : R) * b) ⟨1, by rw [← hxpow_eq, mul_one]⟩
  have h1ey_unit : IsUnit (1 - e * y) :=
    isUnit_one_sub_mem (e * y) ((IsLocalRing.maximalIdeal R).mul_mem_left e hy)
  obtain ⟨v, hv⟩ := h1ey_unit
  have hxpow_v : x ^ (n - 1) * (v : R) = 0 := by
    rw [hv]
    calc
      x ^ (n - 1) * (1 - e * y) = x ^ (n - 1) - y * (x ^ (n - 1) * e) := by ring
      _ = x ^ (n - 1) - y * ((↑u⁻¹ : R) * b) := by rw [← he]
      _ = 0 := sub_eq_zero.mpr hxpow_eq
  have hxpow_zero : x ^ (n - 1) = 0 := by
    calc
      x ^ (n - 1) = x ^ (n - 1) * (v : R) * (↑v⁻¹ : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 * (↑v⁻¹ : R) := by rw [hxpow_v]
      _ = 0 := zero_mul _
  have h10 : (1 : R) = 0 := (hx_reg.pow (n - 1)) (by simp [hxpow_zero])
  exact one_ne_zero h10
