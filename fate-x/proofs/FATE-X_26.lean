import Mathlib

private lemma algEquiv_pow_apply {K C : Type*} [CommSemiring K] [Semiring C] [Algebra K C]
    (σ : C ≃ₐ[K] C) (n : ℕ) (x : C) : (σ ^ (n + 1)) x = σ ((σ ^ n) x) := by
  rw [pow_succ']
  rfl

private lemma algEquiv_pow_fix {K C : Type*} [CommSemiring K] [Semiring C] [Algebra K C]
    (σ : C ≃ₐ[K] C) {x : C} (hx : σ x = x) (n : ℕ) : (σ ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [algEquiv_pow_apply, ih, hx]

private lemma exists_pow_eq_of_pow_eq_one {C : Type*} [Field C]
    {p : ℕ} (hp : p.Prime) {η : C} (hη_pow : η ^ p = 1) (hη_ne : η ≠ 1)
    {w : C} (hw : w ^ p = 1) : ∃ r < p, w = η ^ r := by
  classical
  have hord : orderOf η = p := by
    have hdvd : orderOf η ∣ p := orderOf_dvd_of_pow_eq_one hη_pow
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hη_ne
    · exact hp'
  have hinj : Set.InjOn (fun r : ℕ => η ^ r) (Finset.range p : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp only at hab
    have hη0 : η ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero] at hη_pow
      exact zero_ne_one hη_pow
    have haux : ∀ x y : ℕ, x < p → y < p → x ≤ y → η ^ x = η ^ y → x = y := by
      intro x y hx hy hle hxy
      have hpow : η ^ (y - x) = 1 := by
        have h1 : η ^ x * η ^ (y - x) = η ^ x * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hxy]
        exact mul_left_cancel₀ (pow_ne_zero x hη0) h1
      have hdvd : p ∣ (y - x) := hord ▸ orderOf_dvd_of_pow_eq_one hpow
      have hlt : y - x < p := by omega
      have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    rcases le_total a b with hle | hle
    · exact haux a b ha hb hle hab
    · exact (haux b a hb ha hle hab.symm).symm
  let S : Finset C := (Finset.range p).image (fun r => η ^ r)
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  let P : Polynomial C := Polynomial.X ^ p - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun q => Polynomial.coeff q p) h0
    simp [P, Polynomial.coeff_one, hp.ne_zero] at h1
  have hP_deg : P.natDegree ≤ p := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp [Polynomial.natDegree_X_pow]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm r p, pow_mul, hη_pow, one_pow, sub_self]
  by_contra hnot
  have hw_not : w ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨r, hr, hrw⟩
    exact hnot ⟨r, Finset.mem_range.mp hr, hrw.symm⟩
  have hsub : insert w S ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, hw]
    · exact hS_sub hxS
  have hcard1 : p + 1 ≤ P.roots.toFinset.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_not_mem hw_not, hScard] at this
  have hcard2 : P.roots.toFinset.card ≤ p :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hP_deg)
  omega

private lemma odd_prime_order_absurd {K C : Type*} [Field K] [Field C] [Algebra K C]
    [IsAlgClosed C] [CharZero C]
    (σ : C ≃ₐ[K] C) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ_ne : σ ≠ 1) (hσ_pow : σ ^ p = 1) : False := by
  have hp_pos : 0 < p := hp.pos
  have hp_ge2 : 2 ≤ p := hp.two_le
  -- Step 1: Existence of primitive p-th root of unity ζ in C
  let q : Polynomial C := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hq_deg : q.degree ≠ 0 := by
    have hcoeff : q.coeff (p - 1) = 1 := by
      simp only [q, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single (p - 1)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hne : q ≠ 0 := fun h0 => by rw [h0] at hcoeff; simp at hcoeff
    have hle : p - 1 ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    rw [Polynomial.degree_eq_natDegree hne]
    intro h0
    have : q.natDegree = 0 := WithBot.coe_eq_coe.mp h0
    omega
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root q hq_deg
  have hζ_sum : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
    simpa [q, Polynomial.IsRoot.def, Polynomial.eval_finset_sum] using hζ_root
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hζ_sum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hζ_sum
    exact Nat.cast_ne_zero.mpr hp.ne_zero hζ_sum
  have hζ_pow : ζ ^ p = 1 := by
    have h1 := geom_sum_mul ζ p
    rw [hζ_sum, zero_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have hζ_ne0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hζ_pow
    exact zero_ne_one hζ_pow
  -- Step 2: σ ζ = ζ
  have hσζ : σ ζ = ζ := by
    have h1 : (σ ζ) ^ p = 1 := by rw [← map_pow, hζ_pow, map_one]
    have hne : σ ζ ≠ 1 := fun h => hζ_ne1 (σ.injective (h.trans (map_one σ).symm))
    obtain ⟨r, hr_lt, hσζ_eq⟩ := exists_pow_eq_of_pow_eq_one hp hζ_pow hζ_ne1 h1
    have hr_ne0 : r ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hσζ_eq; exact hne hσζ_eq
    have hpow_σ : ∀ n : ℕ, (σ ^ n) ζ = ζ ^ (r ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [algEquiv_pow_apply, ih, map_pow, hσζ_eq, ← pow_mul, ← pow_succ']
    have hflt : (r : ZMod p) ^ (p - 1) = 1 := by
      haveI : Fact p.Prime := ⟨hp⟩
      apply ZMod.pow_card_sub_one_eq_one
      intro h0
      have hdvd : p ∣ r := (ZMod.natCast_zmod_eq_zero_iff_dvd r p).mp h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne0) hdvd) (not_le_of_lt hr_lt)
    have hmod : r ^ (p - 1) % p = 1 := by
      have hcast : ((r ^ (p - 1) : ℕ) : ZMod p) = (1 : ZMod p) := by simpa using hflt
      have h1 : ((r ^ (p - 1) : ℕ) : ZMod p).val = (1 : ZMod p).val := congr_arg ZMod.val hcast
      haveI : Fact p.Prime := ⟨hp⟩
      rw [ZMod.val_natCast, ZMod.val_one] at h1
      exact h1
    have hζ_rpow : ζ ^ (r ^ (p - 1)) = ζ := by
      have hdiv := Nat.div_add_mod (r ^ (p - 1)) p
      rw [hmod] at hdiv
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hζ_pow, one_pow, one_mul, pow_one]
    have hpm1 : (σ ^ (p - 1)) ζ = ζ := by rw [hpow_σ, hζ_rpow]
    have hstep : σ ((σ ^ (p - 1)) ζ) = (σ ^ p) ζ := by
      rw [← algEquiv_pow_apply, Nat.sub_add_cancel hp.one_le]
    rw [hpm1, hσ_pow] at hstep
    exact hstep
  -- Step 3: Lagrange resolvent gives α ≠ 0 and η with η^p = 1, η ≠ 1, σ η = η, σ α = η * α
  have hres : ∃ α η : C, α ≠ 0 ∧ η ^ p = 1 ∧ η ≠ 1 ∧ σ η = η ∧ σ α = η * α := by
    have hx_ex : ∃ x : C, σ x ≠ x := by
      by_contra hall
      push_neg at hall
      exact hσ_ne (AlgEquiv.ext hall)
    obtain ⟨x, hx⟩ := hx_ex
    let R : ℕ → C := fun k => ∑ j ∈ Finset.range p, (ζ⁻¹ ^ k) ^ j * (σ ^ j) x
    have hσR : ∀ k : ℕ, σ (R k) = ζ ^ k * R k := by
      intro k
      have hσζinv : σ ζ⁻¹ = ζ⁻¹ := by rw [map_inv₀, hσζ]
      have hmul : (ζ⁻¹ ^ k) * σ (R k) = R k := by
        simp only [R, map_sum, map_mul, map_pow, hσζinv, Finset.mul_sum]
        have hrew : ∀ j : ℕ, ζ⁻¹ ^ k * ((ζ⁻¹ ^ k) ^ j * σ ((σ ^ j) x)) =
            (ζ⁻¹ ^ k) ^ (j + 1) * (σ ^ (j + 1)) x := by
          intro j
          rw [← mul_assoc, ← pow_succ', algEquiv_pow_apply]
        simp_rw [hrew]
        have h1 := Finset.sum_range_succ (fun j => (ζ⁻¹ ^ k) ^ j * (σ ^ j) x) p
        have h2 := Finset.sum_range_succ' (fun j => (ζ⁻¹ ^ k) ^ j * (σ ^ j) x) p
        have hlast : (ζ⁻¹ ^ k) ^ p * (σ ^ p) x = x := by
          rw [← pow_mul, mul_comm k p, pow_mul, inv_pow, hζ_pow, inv_one, one_pow, one_mul, hσ_pow]
          rfl
        have hfirst : (ζ⁻¹ ^ k) ^ 0 * (σ ^ 0) x = x := by simp
        rw [hlast] at h1
        rw [hfirst] at h2
        exact add_right_cancel (h2.symm.trans h1)
      calc σ (R k) = (ζ ^ k * ζ⁻¹ ^ k) * σ (R k) := by
            rw [← mul_pow, mul_inv_cancel₀ hζ_ne0, one_pow, one_mul]
        _ = ζ ^ k * (ζ⁻¹ ^ k * σ (R k)) := by ring
        _ = ζ ^ k * R k := by rw [hmul]
    have hsumR : ∑ k ∈ Finset.range p, R k = (p : C) * x := by
      simp only [R]
      rw [Finset.sum_comm]
      have hterm : ∀ j ∈ Finset.range p,
          (∑ k ∈ Finset.range p, (ζ⁻¹ ^ k) ^ j * (σ ^ j) x) = if j = 0 then (p : C) * x else 0 := by
        intro j hj
        rw [← Finset.sum_mul]
        have hrew : ∀ k : ℕ, (ζ⁻¹ ^ k) ^ j = (ζ⁻¹ ^ j) ^ k := fun k => by
          rw [← pow_mul, mul_comm k j, pow_mul]
        simp_rw [hrew]
        by_cases hj0 : j = 0
        · subst hj0
          simp
        · simp only [hj0, ↓reduceIte]
          have hord : orderOf ζ = p := by
            rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hζ_pow) with h1 | hp'
            · exact absurd (orderOf_eq_one_iff.mp h1) hζ_ne1
            · exact hp'
          have hne1 : ζ⁻¹ ^ j ≠ 1 := by
            intro h1
            have h2 : ζ ^ j = 1 := by
              rw [inv_pow] at h1
              exact inv_eq_one.mp h1
            have hdvd : p ∣ j := hord ▸ orderOf_dvd_of_pow_eq_one h2
            exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd)
              (not_le_of_lt (Finset.mem_range.mp hj))
          have hpow1 : (ζ⁻¹ ^ j) ^ p = 1 := by
            rw [← pow_mul, mul_comm j p, pow_mul, inv_pow, hζ_pow, inv_one, one_pow]
          have hg := geom_sum_mul (ζ⁻¹ ^ j) p
          rw [hpow1, sub_self] at hg
          have hgs : ∑ k ∈ Finset.range p, (ζ⁻¹ ^ j) ^ k = 0 :=
            (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne1)
          rw [hgs, zero_mul]
      rw [Finset.sum_congr rfl hterm]
      simp [hp_pos]
    have hexk : ∃ k ∈ Finset.range p, k ≠ 0 ∧ R k ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hsum0 : ∑ k ∈ Finset.range p, R k = R 0 := by
        rw [Finset.sum_eq_single 0]
        · intro b hb hb0; exact hall b hb hb0
        · intro h0; exact absurd (Finset.mem_range.mpr hp_pos) h0
      rw [hsum0] at hsumR
      have hfix : σ ((p : C) * x) = (p : C) * x := by
        rw [← hsumR, hσR 0, pow_zero, one_mul]
      rw [map_mul, map_natCast] at hfix
      exact hx (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hfix)
    obtain ⟨k, hk_lt, hk_ne0, hRk_ne0⟩ := hexk
    have hord : orderOf ζ = p := by
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hζ_pow) with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hζ_ne1
      · exact hp'
    refine ⟨R k, ζ ^ k, hRk_ne0, ?_, ?_, ?_, hσR k⟩
    · rw [← pow_mul, mul_comm k p, pow_mul, hζ_pow, one_pow]
    · intro h1
      have hdvd : p ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one h1
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk_ne0) hdvd)
        (not_le_of_lt (Finset.mem_range.mp hk_lt))
    · rw [map_pow, hσζ]
  obtain ⟨α, η, hα_ne0, hη_pow, hη_ne1, hση, hσα⟩ := hres
  -- Step 4: Take β with β^p = α and compute norm b = ∏_{j<p} σ^j(β)
  have hpoly_deg : (Polynomial.X ^ p - Polynomial.C α : Polynomial C).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hp_pos]
    intro h0
    have : p = 0 := WithBot.coe_eq_coe.mp h0
    exact hp.ne_zero this
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root _ hpoly_deg
  have hβ_pow : β ^ p = α := by
    have h1 : β ^ p - α = 0 := by simpa [Polynomial.IsRoot.def] using hβ_root
    exact sub_eq_zero.mp h1
  let b : C := ∏ j ∈ Finset.range p, (σ ^ j) β
  have hσb : σ b = b := by
    simp only [b, map_prod]
    have hrew : ∀ j : ℕ, σ ((σ ^ j) β) = (σ ^ (j + 1)) β := fun j => (algEquiv_pow_apply σ j β).symm
    simp_rw [hrew]
    have h1 := Finset.prod_range_succ (fun j => (σ ^ j) β) p
    have h2 := Finset.prod_range_succ' (fun j => (σ ^ j) β) p
    have hlast : (σ ^ p) β = β := by rw [hσ_pow]; rfl
    have hfirst : (σ ^ 0) β = β := by simp
    rw [hlast] at h1
    rw [hfirst] at h2
    have hβ_ne0 : β ≠ 0 := fun h0 => by
      rw [h0, zero_pow hp.ne_zero] at hβ_pow
      exact hα_ne0 hβ_pow.symm
    exact mul_right_cancel₀ hβ_ne0 (h2.symm.trans h1)
  have hσpow_α : ∀ j : ℕ, (σ ^ j) α = η ^ j * α := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [algEquiv_pow_apply, ih, map_mul, map_pow, hση, hσα]
      ring
  have hb_pow : b ^ p = α ^ p := by
    have h1 : b ^ p = ∏ j ∈ Finset.range p, (η ^ j * α) := by
      simp only [b]
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro j _
      rw [← map_pow, hβ_pow, hσpow_α]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hprod_η : ∏ j ∈ Finset.range p, η ^ j = η ^ (∑ j ∈ Finset.range p, j) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod_η]
    have hodd : Odd p := hp.odd_of_ne_two hp2
    obtain ⟨m, rfl⟩ := hodd
    have hsum_id : ∑ j ∈ Finset.range (2 * m + 1), j = (2 * m + 1) * m := by
      have h2 := Finset.sum_range_id_mul_two (2 * m + 1)
      have h3 : (2 * m + 1) * (2 * m + 1 - 1) = (2 * m + 1) * m * 2 := by
        rw [Nat.add_sub_cancel]
        ring
      exact Nat.mul_right_cancel (by norm_num : 0 < 2) (h2.trans h3)
    rw [hsum_id, pow_mul, hη_pow, one_pow, one_mul]
  have hb_ne0 : b ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hb_pow
    exact hα_ne0 (pow_eq_zero hb_pow.symm)
  have hdiv_pow : (α / b) ^ p = 1 := by
    rw [div_pow, hb_pow, div_self (pow_ne_zero p hα_ne0)]
  obtain ⟨m, _, hm⟩ := exists_pow_eq_of_pow_eq_one hp hη_pow hη_ne1 hdiv_pow
  have hfix_div : σ (α / b) = α / b := by
    rw [hm, map_pow, hση]
  have hact_div : σ (α / b) = η * (α / b) := by
    rw [map_div₀, hσα, hσb, mul_div_assoc]
  have heq : η * (α / b) = 1 * (α / b) := by
    rw [one_mul, ← hact_div, hfix_div]
  exact hη_ne1 (mul_right_cancel₀ (div_ne_zero hα_ne0 hb_ne0) heq)

private lemma order_two_fixes_i_absurd {K C : Type*} [Field K] [Field C] [Algebra K C]
    [IsAlgClosed C] [CharZero C]
    (σ : C ≃ₐ[K] C) (hσ_ne : σ ≠ 1) (hσ_sq : σ ^ 2 = 1)
    {i : C} (hi : i ^ 2 = -1) (hσi : σ i = i) : False := by
  have hx_ex : ∃ x : C, σ x ≠ x := by
    by_contra hall
    push_neg at hall
    exact hσ_ne (AlgEquiv.ext hall)
  obtain ⟨x, hx⟩ := hx_ex
  let α : C := x - σ x
  have hα_ne0 : α ≠ 0 := sub_ne_zero.mpr hx.symm
  have hσ2x : σ (σ x) = x := by
    have : (σ ^ 2) x = x := by rw [hσ_sq]; rfl
    simpa [pow_two] using this
  have hσα : σ α = -α := by
    simp only [α, map_sub, hσ2x]
    ring
  have hpoly_deg : (Polynomial.X ^ 2 - Polynomial.C α : Polynomial C).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
    decide
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root _ hpoly_deg
  have hβ_sq : β ^ 2 = α := sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using hβ_root)
  let b : C := β * σ β
  have hσ2β : σ (σ β) = β := by
    have : (σ ^ 2) β = β := by rw [hσ_sq]; rfl
    simpa [pow_two] using this
  have hσb : σ b = b := by
    simp only [b, map_mul, hσ2β]
    ring
  have hb_sq : b ^ 2 = (i * α) ^ 2 := by
    calc b ^ 2 = β ^ 2 * (σ β) ^ 2 := by ring
      _ = β ^ 2 * σ (β ^ 2) := by rw [← map_pow]
      _ = α * σ α := by rw [hβ_sq]
      _ = α * (-α) := by rw [hσα]
      _ = (-1) * α ^ 2 := by ring
      _ = i ^ 2 * α ^ 2 := by rw [hi]
      _ = (i * α) ^ 2 := by ring
  have hi_ne0 : i ≠ 0 := by
    intro h0; rw [h0] at hi; norm_num at hi
  have hcases : b = i * α ∨ b = -(i * α) := sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq
  rcases hcases with h1 | h1
  · have h2 : σ (i * α) = i * α := by rw [← h1, hσb]
    rw [map_mul, hσi, hσα] at h2
    have h3 : (2 : C) * (i * α) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h3 with h20 | hia0
    · norm_num at h20
    · exact mul_ne_zero hi_ne0 hα_ne0 hia0
  · have h2 : σ (-(i * α)) = -(i * α) := by rw [← h1, hσb]
    rw [map_neg, map_mul, hσi, hσα] at h2
    have h3 : (2 : C) * (i * α) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h20 | hia0
    · norm_num at h20
    · exact mul_ne_zero hi_ne0 hα_ne0 hia0

/--
Let $K/\mathbb{Q}$ be a finite extension.
Let $H$ be a closed subgroup of the absolute Galois group $G(K)$ of $K$.
If $H$ is finite, then the cardinality of $H$ is either one or two.
-/
theorem card_one_or_two_of_finite_closed_subgroup_of_absoluteGaloisGroup
    (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (H : Subgroup (Field.absoluteGaloisGroup K))
    (h_closed : IsClosed (H : Set (Field.absoluteGaloisGroup K)))
    (h_fin : Finite H) : Nat.card H = 1 ∨ Nat.card H = 2 := by
  classical
  let C := AlgebraicClosure K
  let toAut : Field.absoluteGaloisGroup K → (C ≃ₐ[K] C) := id
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
  have hpoly_deg : (Polynomial.X ^ 2 + 1 : Polynomial C).degree ≠ 0 := by
    have h : (Polynomial.X ^ 2 + 1 : Polynomial C) = Polynomial.X ^ 2 - Polynomial.C (-1 : C) := by
      simp [sub_neg_eq_add]
    rw [h, Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
    decide
  obtain ⟨i, hi_root⟩ := IsAlgClosed.exists_root _ hpoly_deg
  have hi : i ^ 2 = -1 := by
    have h1 : i ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot.def] using hi_root
    exact eq_neg_of_add_eq_zero_left h1
  have hi_ne_neg : i ≠ -i := by
    intro h0
    have h2i : (2 : C) * i = 0 := by linear_combination h0
    have hi0 : i = 0 := (mul_eq_zero.mp h2i).resolve_left (by norm_num)
    rw [hi0] at hi
    norm_num at hi
  let f : H → Bool := fun h => decide (toAut h.1 i = i)
  have hf_inj : Function.Injective f := by
    intro g h hgh
    have hiff : toAut g.1 i = i ↔ toAut h.1 i = i := by
      simpa [f] using hgh
    have hg_cases : toAut g.1 i = i ∨ toAut g.1 i = -i := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow, hi, map_neg, map_one]
    have hh_cases : toAut h.1 i = i ∨ toAut h.1 i = -i := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow, hi, map_neg, map_one]
    have heq_i : toAut g.1 i = toAut h.1 i := by
      rcases hg_cases with hg1 | hg2 <;> rcases hh_cases with hh1 | hh2
      · rw [hg1, hh1]
      · exact absurd (hiff.mp hg1) (by rw [hh2]; exact hi_ne_neg.symm)
      · exact absurd (hiff.mpr hh1) (by rw [hg2]; exact hi_ne_neg.symm)
      · rw [hg2, hh2]
    let u : H := g⁻¹ * h
    have hu_fix : toAut u.1 i = i := by
      change (toAut g.1).symm (toAut h.1 i) = i
      rw [← heq_i]
      exact (toAut g.1).symm_apply_apply i
    have hu_one : u = 1 := by
      by_contra hu_ne
      have hfin_u : IsOfFinOrder u := isOfFinOrder_of_finite u
      have hord_pos : 0 < orderOf u := hfin_u.orderOf_pos
      have hord_ne1 : orderOf u ≠ 1 := by
        intro h1; exact hu_ne (orderOf_eq_one_iff.mp h1)
      let p : ℕ := (orderOf u).minFac
      have hp : p.Prime := Nat.minFac_prime hord_ne1
      have hp_dvd : p ∣ orderOf u := Nat.minFac_dvd (orderOf u)
      let σH : H := u ^ (orderOf u / p)
      have hσH_ord : orderOf σH = p := by
        rw [orderOf_pow' u (Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd hord_pos hp_dvd⟩)]
        have hgcd : (orderOf u).gcd (orderOf u / p) = orderOf u / p :=
          Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp_dvd)
        rw [hgcd]
        exact Nat.div_div_self hp_dvd hord_pos.ne'
      have hσ_ne : toAut σH.1 ≠ 1 := by
        intro h1
        have hσ1 : σH = 1 := Subtype.ext h1
        rw [hσ1, orderOf_one] at hσH_ord
        exact hp.ne_one hσH_ord.symm
      have hσ_pow : toAut σH.1 ^ p = 1 := by
        have h1 : σH ^ p = 1 := by rw [← hσH_ord]; exact pow_orderOf_eq_one σH
        exact congr_arg Subtype.val h1
      have hσ_fix : toAut σH.1 i = i := by
        have hval : toAut σH.1 = (toAut u.1) ^ (orderOf u / p) := rfl
        rw [hval]
        exact algEquiv_pow_fix (toAut u.1) hu_fix (orderOf u / p)
      by_cases hp2 : p = 2
      · rw [hp2] at hσ_pow
        exact order_two_fixes_i_absurd (toAut σH.1) hσ_ne hσ_pow hi hσ_fix
      · exact odd_prime_order_absurd (toAut σH.1) hp hp2 hσ_ne hσ_pow
    have : g⁻¹ * h = 1 := hu_one
    exact inv_mul_eq_one.mp this
  have hle : Nat.card H ≤ 2 := by
    have h1 := Nat.card_le_card_of_injective f hf_inj
    simpa using h1
  have hpos : 0 < Nat.card H := Nat.card_pos
  omega
