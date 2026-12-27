import Mathlib

/-- Show that a prime $p$ can be written as $p = a^2+ab+b^2$ with $a,b \in \mathbb{Z}$ if and only
if $p=3$ or $p \equiv 1 \pmod 3$. -/
theorem exists_sum_two_squares_iff_mod_three_eq_one (p : ℕ) (hp : p.Prime) :
    (∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = p) ↔ p = 3 ∨ p % 3 = 1 := by
  constructor
  · rintro ⟨a, b, h⟩
    have h4 : (4 : ℤ) * p = (2 * a + b) ^ 2 + 3 * b ^ 2 := by linarith
    have hmod : (4 * (p : ℤ)) % 3 = (2 * a + b) ^ 2 % 3 := by
      rw [h4, Int.add_mul_emod_self_left]
    have hsq : ∀ z : ℤ, z ^ 2 % 3 ≠ 2 := by
      intro z
      have h1 : z ^ 2 % 3 = (z % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
      rw [h1]
      have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hz with hz | hz | hz <;> rw [hz] <;> norm_num
    have hp2 : p % 3 ≠ 2 := by
      intro h2
      have h4p : (4 * (p : ℤ)) % 3 = 2 := by omega
      exact hsq (2 * a + b) (hmod.symm.trans h4p)
    by_cases h0 : p % 3 = 0
    · left
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact ((hp.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by norm_num)).symm
    · right; omega
  · rintro (rfl | hmod)
    · exact ⟨1, 1, by norm_num⟩
    · -- Fermat descent lemma in a clean minimal context
      have hdescent : ∀ m : ℕ, 1 ≤ m → m < p →
          (∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = (m : ℤ) * p) →
          ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = p := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          rintro hm1 hmp ⟨a, b, hab⟩
          by_cases hm_eq : m = 1
          · subst hm_eq
            exact ⟨a, b, by simpa using hab⟩
          · have hm2 : 2 ≤ m := by omega
            have choose_rep : ∀ z : ℤ, ∃ w : ℤ, (m : ℤ) ∣ w - z ∧ 2 * |w| ≤ (m : ℤ) := by
              intro z
              let r := z % (m : ℤ)
              have hr0 : 0 ≤ r := Int.emod_nonneg z (by omega)
              have hrm : r < (m : ℤ) := Int.emod_lt_of_pos z (by omega)
              by_cases hle : 2 * r ≤ (m : ℤ)
              · refine ⟨r, ?_, ?_⟩
                · refine ⟨-(z / (m : ℤ)), ?_⟩
                  have := Int.ediv_add_emod z (m : ℤ)
                  dsimp only [r]; linarith
                · rw [abs_of_nonneg (by omega)]; omega
              · refine ⟨r - m, ?_, ?_⟩
                · refine ⟨-(z / (m : ℤ)) - 1, ?_⟩
                  have := Int.ediv_add_emod z (m : ℤ)
                  dsimp only [r]; linarith
                · rw [abs_of_nonpos (by omega)]; omega
            obtain ⟨x, ⟨qx, hqx⟩, hx_le⟩ := choose_rep a
            obtain ⟨y, ⟨qy, hqy⟩, hy_le⟩ := choose_rep b
            have hx_eq : x = a + (m : ℤ) * qx := by linarith
            have hy_eq : y = b + (m : ℤ) * qy := by linarith
            have hm_dvd_xy : (m : ℤ) ∣ x ^ 2 + x * y + y ^ 2 := by
              refine ⟨(p : ℤ) + 2 * a * qx + (m : ℤ) * qx ^ 2 + a * qy + b * qx +
                (m : ℤ) * qx * qy + 2 * b * qy + (m : ℤ) * qy ^ 2, ?_⟩
              rw [hx_eq, hy_eq]
              linear_combination hab
            obtain ⟨r_int, hr_int⟩ := hm_dvd_xy
            have hxy_pos : 0 < x ^ 2 + x * y + y ^ 2 := by
              have h4xy : 4 * (x ^ 2 + x * y + y ^ 2) = (2 * x + y) ^ 2 + 3 * y ^ 2 := by ring
              have hnonneg : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
                linarith [sq_nonneg (2 * x + y), sq_nonneg y]
              by_contra hle0
              have hzero : x ^ 2 + x * y + y ^ 2 = 0 := by linarith
              have hy2 : y ^ 2 = 0 := by linarith [sq_nonneg (2 * x + y), sq_nonneg y]
              have hy0 : y = 0 := sq_eq_zero_iff.mp hy2
              have h2xy2 : (2 * x + y) ^ 2 = 0 := by linarith [sq_nonneg (2 * x + y), sq_nonneg y]
              have h2xy0 : 2 * x + y = 0 := sq_eq_zero_iff.mp h2xy2
              have hx0 : x = 0 := by omega
              have ha_eq : a = -((m : ℤ) * qx) := by linarith
              have hb_eq : b = -((m : ℤ) * qy) := by linarith
              have hm_dvd_p : (m : ℤ) ∣ (p : ℤ) := by
                refine ⟨qx ^ 2 + qx * qy + qy ^ 2, ?_⟩
                have hmul : (m : ℤ) * (p : ℤ) =
                    (m : ℤ) * ((m : ℤ) * (qx ^ 2 + qx * qy + qy ^ 2)) := by
                  rw [← hab, ha_eq, hb_eq]; ring
                exact mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0) hmul
              have hm_dvd_p_nat : m ∣ p := Int.natCast_dvd_natCast.mp hm_dvd_p
              rcases hp.eq_one_or_self_of_dvd m hm_dvd_p_nat with h1 | hself <;> omega
            have hr_pos : 0 < r_int := by
              by_contra hle
              have hmp0 : (m : ℤ) * r_int ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
              linarith
            have hr_lt : r_int < (m : ℤ) := by
              have hx2 : 4 * x ^ 2 ≤ (m : ℤ) ^ 2 := by
                have h1 := mul_self_le_mul_self (by positivity : (0 : ℤ) ≤ 2 * |x|) hx_le
                have h2 : (2 * |x|) * (2 * |x|) = 4 * x ^ 2 := by
                  calc (2 * |x|) * (2 * |x|) = (2 * |x|) ^ 2 := (sq _).symm
                    _ = 4 * |x| ^ 2 := by ring
                    _ = 4 * x ^ 2 := by rw [sq_abs]
                rw [h2, ← sq] at h1
                exact h1
              have hy2 : 4 * y ^ 2 ≤ (m : ℤ) ^ 2 := by
                have h1 := mul_self_le_mul_self (by positivity : (0 : ℤ) ≤ 2 * |y|) hy_le
                have h2 : (2 * |y|) * (2 * |y|) = 4 * y ^ 2 := by
                  calc (2 * |y|) * (2 * |y|) = (2 * |y|) ^ 2 := (sq _).symm
                    _ = 4 * |y| ^ 2 := by ring
                    _ = 4 * y ^ 2 := by rw [sq_abs]
                rw [h2, ← sq] at h1
                exact h1
              have hxy_bound : 4 * (x * y) ≤ (m : ℤ) ^ 2 := by
                have h1 : (2 * |x|) * (2 * |y|) ≤ (m : ℤ) * (m : ℤ) :=
                  mul_le_mul hx_le hy_le (by positivity) (by omega)
                have h2 : x * y ≤ |x| * |y| := by
                  rw [← abs_mul]; exact le_abs_self (x * y)
                rw [← sq] at h1
                linarith
              have h4mr : 4 * ((m : ℤ) * r_int) ≤ 3 * (m : ℤ) ^ 2 := by linarith
              have hm2_pos : 0 < (m : ℤ) ^ 2 := pow_pos (by omega) 2
              by_contra hge
              have hge' : (m : ℤ) ^ 2 ≤ (m : ℤ) * r_int := by
                rw [sq]
                exact mul_le_mul_of_nonneg_left (by omega) (by omega)
              linarith
            let U : ℤ := a * x + a * y + b * y
            let V : ℤ := b * x - a * y
            have hU_dvd : (m : ℤ) ∣ U := by
              refine ⟨(p : ℤ) + a * qx + a * qy + b * qy, ?_⟩
              dsimp only [U]
              rw [hx_eq, hy_eq]
              linear_combination hab
            have hV_dvd : (m : ℤ) ∣ V := by
              refine ⟨b * qx - a * qy, ?_⟩
              dsimp only [V]
              rw [hx_eq, hy_eq]
              ring
            obtain ⟨A, hA⟩ := hU_dvd
            obtain ⟨B, hB⟩ := hV_dvd
            have hnorm : U ^ 2 + U * V + V ^ 2 =
                (a ^ 2 + a * b + b ^ 2) * (x ^ 2 + x * y + y ^ 2) := by
              dsimp only [U, V]; ring
            have hAB : A ^ 2 + A * B + B ^ 2 = r_int * (p : ℤ) := by
              have hsq : (m : ℤ) ^ 2 * (A ^ 2 + A * B + B ^ 2) =
                  (m : ℤ) ^ 2 * (r_int * (p : ℤ)) := by
                calc (m : ℤ) ^ 2 * (A ^ 2 + A * B + B ^ 2)
                    = ((m : ℤ) * A) ^ 2 + ((m : ℤ) * A) * ((m : ℤ) * B) + ((m : ℤ) * B) ^ 2 := by
                        ring
                  _ = U ^ 2 + U * V + V ^ 2 := by rw [← hA, ← hB]
                  _ = (a ^ 2 + a * b + b ^ 2) * (x ^ 2 + x * y + y ^ 2) := hnorm
                  _ = ((m : ℤ) * p) * ((m : ℤ) * r_int) := by rw [hab, hr_int]
                  _ = (m : ℤ) ^ 2 * (r_int * (p : ℤ)) := by ring
              exact mul_left_cancel₀ (pow_ne_zero 2 (by omega : (m : ℤ) ≠ 0)) hsq
            refine ih r_int.toNat (by omega) (by omega) (by omega) ⟨A, B, ?_⟩
            have hto : (r_int.toNat : ℤ) = r_int := Int.toNat_of_nonneg (by omega)
            rw [hto]
            exact hAB
      -- Find initial witness k^2 + k + 1 = m0 * p with 1 ≤ m0 < p
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hp2 : 2 ≤ p := hp.two_le
      have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
      have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [hcard]; omega
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
      have hu3 : (u : ZMod p) ^ 3 = 1 := by
        have h1 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
        rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
      have hu1 : (u : ZMod p) ≠ 1 := by
        intro h
        have h1 : u = 1 := Units.ext h
        rw [h1, orderOf_one] at hu
        omega
      have hu_poly : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
        have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
          linear_combination hu3
        rcases mul_eq_zero.mp hfac with hsub | hpoly
        · exact absurd (sub_eq_zero.mp hsub) hu1
        · exact hpoly
      let k0 : ℕ := (u : ZMod p).val
      have hk0_lt : k0 < p := ZMod.val_lt (u : ZMod p)
      let k : ℤ := if 2 * k0 ≤ p then (k0 : ℤ) else (k0 : ℤ) - p
      have hk_cast : (k : ZMod p) = (u : ZMod p) := by
        dsimp only [k]
        split_ifs
        · push_cast
          exact ZMod.natCast_zmod_val (u : ZMod p)
        · push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]
      have hk_dvd : (p : ℤ) ∣ k ^ 2 + k + 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hk_cast]
        exact hu_poly
      have hk_bound : 2 * |k| ≤ (p : ℤ) := by
        dsimp only [k]
        split_ifs with hle
        · rw [abs_of_nonneg (by omega)]; omega
        · rw [abs_of_nonpos (by omega)]; omega
      obtain ⟨m0_int, hm0_int⟩ := hk_dvd
      have hpos_val : 0 < k ^ 2 + k + 1 := by
        have h4 : 4 * (k ^ 2 + k + 1) = (2 * k + 1) ^ 2 + 3 := by ring
        linarith [sq_nonneg (2 * k + 1)]
      have hm0_pos : 0 < m0_int := by
        by_contra hle
        have hpm0 : (p : ℤ) * m0_int ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        linarith
      have hm0_lt : m0_int < p := by
        have hk_sq : 4 * k ^ 2 ≤ (p : ℤ) ^ 2 := by
          have h1 := mul_self_le_mul_self (by positivity : (0 : ℤ) ≤ 2 * |k|) hk_bound
          have h2 : (2 * |k|) * (2 * |k|) = 4 * k ^ 2 := by
            calc (2 * |k|) * (2 * |k|) = (2 * |k|) ^ 2 := (sq _).symm
              _ = 4 * |k| ^ 2 := by ring
              _ = 4 * k ^ 2 := by rw [sq_abs]
          rw [h2, ← sq] at h1
          exact h1
        have hk_le : 2 * k ≤ (p : ℤ) := by linarith [le_abs_self k]
        have h4k : 4 * (k ^ 2 + k + 1) ≤ (p : ℤ) ^ 2 + 2 * p + 4 := by linarith
        have hp_quad : (p : ℤ) ^ 2 + 2 * p + 4 < 4 * (p : ℤ) ^ 2 := by
          have hnonneg : 0 ≤ ((p : ℤ) - 2) * (3 * (p : ℤ) + 4) :=
            mul_nonneg (by omega) (by omega)
          have hid : 4 * (p : ℤ) ^ 2 - ((p : ℤ) ^ 2 + 2 * p + 4) =
              ((p : ℤ) - 2) * (3 * (p : ℤ) + 4) + 4 := by ring
          linarith
        by_contra hge
        have hge' : (p : ℤ) ^ 2 ≤ (p : ℤ) * m0_int := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
      refine hdescent m0_int.toNat (by omega) (by omega) ⟨k, 1, ?_⟩
      have hto : (m0_int.toNat : ℤ) = m0_int := Int.toNat_of_nonneg (by omega)
      rw [hto]
      linarith
