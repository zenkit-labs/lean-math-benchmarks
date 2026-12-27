import Mathlib

/-!
Counterexample proving that `FATE-X_77` (`infinite_intermediate_primes`) is mathematically FALSE
as formalized in `FATE-X_77_statement.lean`, because the `[IsNoetherianRing R]` hypothesis from
the informal statement was omitted.

We construct the rank-2 valuation domain `R = { f ∈ ℚ⟦X⟧ | f(0) ∈ ℤ_{(2)} }`, which has
exactly three prime ideals `⊥ < P₁ < Q`. Taking `P = ⊥`, `h = 0`, `d = 2`:
- `⊥.height = 0`
- `(Q.map (Ideal.Quotient.mk ⊥)).height = 2`
- Yet the set of all prime ideals of `R` has cardinality 3, hence is finite.
-/

namespace FateX77Counterexample

/-- Local ring `ℤ_{(2)}` as a subring of `ℚ`: rationals with odd denominator. -/
def Z2 : Subring ℚ where
  carrier := { q : ℚ | Odd q.den }
  mul_mem' {a b} ha hb := Odd.of_dvd_nat (ha.mul hb) (Rat.mul_den_dvd a b)
  one_mem' := by simp
  add_mem' {a b} ha hb := Odd.of_dvd_nat (ha.mul hb) (Rat.add_den_dvd a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma odd_den_of_rat_eq_div (z : ℤ) (d : ℕ) (hd : Odd d) :
    Odd ((z : ℚ) / (d : ℚ)).den := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have hq : (z : ℚ) / (d : ℚ) = Rat.divInt z d := by
    rw [Rat.divInt_eq_div]
    norm_cast
  rw [hq]
  have hdvd : (Rat.divInt z d).den ∣ d := by
    have h1 : (Rat.divInt z d).num * (d : ℤ) = z * (Rat.divInt z d).den := by
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
      have h3 : (Rat.divInt z d) * ((Rat.divInt z d).den : ℚ) = (Rat.divInt z d).num :=
        Rat.mul_den_eq_num _
      have h4 : ((Rat.divInt z d).num : ℚ) * (d : ℚ) = (z : ℚ) * ((Rat.divInt z d).den : ℚ) := by
        calc ((Rat.divInt z d).num : ℚ) * (d : ℚ)
            = (Rat.divInt z d) * ((Rat.divInt z d).den : ℚ) * (d : ℚ) := by rw [h3]
          _ = ((z : ℚ) / (d : ℚ)) * (d : ℚ) * ((Rat.divInt z d).den : ℚ) := by rw [← hq]; ring
          _ = (z : ℚ) * ((Rat.divInt z d).den : ℚ) := by rw [div_mul_cancel₀ _ hd0]
      exact_mod_cast h4
    have hcop : Nat.Coprime (Rat.divInt z d).num.natAbs (Rat.divInt z d).den := Rat.reduced _
    have hdvd_int : ((Rat.divInt z d).den : ℤ) ∣ (Rat.divInt z d).num * (d : ℤ) := by
      rw [h1]; exact dvd_mul_left _ _
    have hdvd_nat : (Rat.divInt z d).den ∣ (Rat.divInt z d).num.natAbs * d := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_int
      simpa [Int.natAbs_mul] using this
    exact hcop.symm.dvd_of_dvd_mul_left hdvd_nat
  exact Odd.of_dvd_nat hd hdvd

lemma Z2_isUnit_or_two_dvd (q : Z2) : IsUnit q ∨ ∃ r : Z2, q = 2 * r := by
  by_cases h2 : (2 : ℤ) ∣ q.1.num
  · right
    obtain ⟨k, hk⟩ := h2
    have hq_eq : q.1 = 2 * ((k : ℚ) / (q.1.den : ℚ)) := by
      calc q.1 = (q.1.num : ℚ) / (q.1.den : ℚ) := (Rat.num_div_den q.1).symm
        _ = ((2 * k : ℤ) : ℚ) / (q.1.den : ℚ) := by rw [hk]
        _ = 2 * ((k : ℚ) / (q.1.den : ℚ)) := by push_cast; ring
    have hr_mem : (k : ℚ) / (q.1.den : ℚ) ∈ Z2 := odd_den_of_rat_eq_div k q.1.den q.2
    refine ⟨⟨(k : ℚ) / (q.1.den : ℚ), hr_mem⟩, ?_⟩
    apply Subtype.ext
    simpa using hq_eq
  · left
    have hodd_num : Odd q.1.num.natAbs := by
      rw [Nat.odd_iff]
      by_contra h
      have h0 : q.1.num.natAbs % 2 = 0 := by omega
      have hdvd_nat : 2 ∣ q.1.num.natAbs := Nat.dvd_of_mod_eq_zero h0
      apply h2
      exact Int.ofNat_dvd_left.mpr hdvd_nat
    have hq_ne : q.1 ≠ 0 := by
      intro h0
      apply h2
      rw [h0]; simp
    let numZ : ℤ := if q.1.num < 0 then -(q.1.den : ℤ) else (q.1.den : ℤ)
    have hinv_eq : q.1⁻¹ = (numZ : ℚ) / (q.1.num.natAbs : ℚ) := by
      calc q.1⁻¹ = ((q.1.num : ℚ) / (q.1.den : ℚ))⁻¹ := by rw [Rat.num_div_den]
        _ = (q.1.den : ℚ) / (q.1.num : ℚ) := inv_div _ _
        _ = (numZ : ℚ) / (q.1.num.natAbs : ℚ) := by
          dsimp only [numZ]
          split_ifs with hneg
          · have habs : (q.1.num.natAbs : ℤ) = -q.1.num := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
            have habsQ : (q.1.num.natAbs : ℚ) = -(q.1.num : ℚ) := by
              rw [← Int.cast_natCast, habs]; push_cast; rfl
            rw [habsQ]
            push_cast
            ring
          · have habs : (q.1.num.natAbs : ℤ) = q.1.num := Int.natAbs_of_nonneg (not_lt.mp hneg)
            have habsQ : (q.1.num.natAbs : ℚ) = (q.1.num : ℚ) := by
              rw [← Int.cast_natCast, habs]
            rw [habsQ]
            push_cast
            rfl
    have hinv_mem : q.1⁻¹ ∈ Z2 := by
      change Odd (q.1⁻¹).den
      rw [hinv_eq]
      exact odd_den_of_rat_eq_div numZ q.1.num.natAbs hodd_num
    exact isUnit_iff_exists_inv.mpr ⟨⟨q.1⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hq_ne)⟩

lemma Z2_factor_two : ∀ (n : ℕ) (q : Z2), q.1.num.natAbs = n → q ≠ 0 →
    ∃ (k : ℕ) (u : Z2ˣ), q = (2 : Z2) ^ k * (u : Z2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hqn hq0
    rcases Z2_isUnit_or_two_dvd q with hu | ⟨r, hr⟩
    · refine ⟨0, hu.unit, ?_⟩
      simp
    · have hr0 : r ≠ 0 := by
        intro h0
        apply hq0
        rw [hr, h0, mul_zero]
      have hr_num_lt : r.1.num.natAbs < n := by
        have hq_eq : (q.1 : ℚ) = 2 * r.1 := congrArg Subtype.val hr
        have h1 : (q.1.num : ℚ) / (q.1.den : ℚ) = 2 * ((r.1.num : ℚ) / (r.1.den : ℚ)) := by
          rw [Rat.num_div_den, Rat.num_div_den]
          exact hq_eq
        have h2 : q.1.num * (r.1.den : ℤ) = 2 * r.1.num * (q.1.den : ℤ) := by
          have hqd : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
          have hrd : (r.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
          have h3 : (q.1.num : ℚ) * (r.1.den : ℚ) = 2 * (r.1.num : ℚ) * (q.1.den : ℚ) := by
            field_simp at h1
            linarith
          exact_mod_cast h3
        have hcop_q : Nat.Coprime q.1.num.natAbs q.1.den := Rat.reduced _
        have hcop_r : Nat.Coprime r.1.num.natAbs r.1.den := Rat.reduced _
        have h3 : q.1.num.natAbs * r.1.den = 2 * r.1.num.natAbs * q.1.den := by
          have h := congrArg Int.natAbs h2
          simpa only [Int.natAbs_mul, Int.natAbs_ofNat] using h
        have hden_eq : q.1.den = r.1.den := by
          have hqd_dvd : q.1.den ∣ r.1.den := by
            have hd1 : q.1.den ∣ q.1.num.natAbs * r.1.den := by
              rw [h3]; exact dvd_mul_left _ _
            exact hcop_q.symm.dvd_of_dvd_mul_left hd1
          have hrd_dvd : r.1.den ∣ q.1.den := by
            have hd2 : r.1.den ∣ 2 * r.1.num.natAbs * q.1.den := by
              rw [← h3]; exact dvd_mul_left _ _
            have hcop_2 : Nat.Coprime 2 r.1.den :=
              Nat.prime_two.coprime_iff_not_dvd.mpr (by
                intro h2d
                obtain ⟨m, hm⟩ := r.2
                omega)
            have hcop_2r : Nat.Coprime (2 * r.1.num.natAbs) r.1.den :=
              Nat.coprime_mul_iff_left.mpr ⟨hcop_2, hcop_r⟩
            exact hcop_2r.symm.dvd_of_dvd_mul_left hd2
          exact Nat.dvd_antisymm hqd_dvd hrd_dvd
        rw [hden_eq] at h3
        have hrd_pos : 0 < r.1.den := Rat.den_pos _
        have hnum_eq : q.1.num.natAbs = 2 * r.1.num.natAbs :=
          Nat.eq_of_mul_eq_mul_right hrd_pos h3
        have hr_num_pos : 0 < r.1.num.natAbs := by
          by_contra hle
          have h0 : r.1.num = 0 := by omega
          apply hr0
          apply Subtype.ext
          rw [← Rat.num_div_den r.1, h0]
          simp
        omega
      obtain ⟨k, u, hru⟩ := ih r.1.num.natAbs hr_num_lt r rfl hr0
      refine ⟨k + 1, u, ?_⟩
      rw [hr, hru, pow_succ']
      ring

/-- Reduction modulo 2 from `Z2` to `ZMod 2`. -/
def Z2ToZMod2 : Z2 →+* ZMod 2 where
  toFun q := (q.1.num : ZMod 2)
  map_one' := by simp
  map_zero' := by simp
  map_mul' a b := by
    have h1 : (a.1 * b.1).num * ((a.1.den : ℤ) * (b.1.den : ℤ)) =
        (a.1.num * b.1.num) * ((a.1 * b.1).den : ℤ) := by
      have ha : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
      have hb : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
      have hab : ((a.1 * b.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
      have hq : ((a.1 * b.1).num : ℚ) / ((a.1 * b.1).den : ℚ) =
          ((a.1.num : ℚ) / (a.1.den : ℚ)) * ((b.1.num : ℚ) / (b.1.den : ℚ)) := by
        rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
      have hq2 : ((a.1 * b.1).num : ℚ) * ((a.1.den : ℚ) * (b.1.den : ℚ)) =
          ((a.1.num : ℚ) * (b.1.num : ℚ)) * ((a.1 * b.1).den : ℚ) := by
        field_simp at hq
        linarith
      exact_mod_cast hq2
    have h2 := congrArg (Int.castRingHom (ZMod 2)) h1
    have hodd_zmod : ∀ {m : ℕ}, Odd m → (m : ZMod 2) = 1 := by
      intro m ⟨k, hk⟩
      rw [hk]
      push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      simp [h20]
    have ha1 : (a.1.den : ZMod 2) = 1 := hodd_zmod a.2
    have hb1 : (b.1.den : ZMod 2) = 1 := hodd_zmod b.2
    have hab1 : ((a.1 * b.1).den : ZMod 2) = 1 := hodd_zmod (a * b).2
    simpa [ha1, hb1, hab1] using h2
  map_add' a b := by
    have h1 : (a.1 + b.1).num * ((a.1.den : ℤ) * (b.1.den : ℤ)) =
        (a.1.num * (b.1.den : ℤ) + b.1.num * (a.1.den : ℤ)) * ((a.1 + b.1).den : ℤ) := by
      have ha : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
      have hb : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
      have hab : ((a.1 + b.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
      have hq : ((a.1 + b.1).num : ℚ) / ((a.1 + b.1).den : ℚ) =
          ((a.1.num : ℚ) / (a.1.den : ℚ)) + ((b.1.num : ℚ) / (b.1.den : ℚ)) := by
        rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
      have hq2 : ((a.1 + b.1).num : ℚ) * ((a.1.den : ℚ) * (b.1.den : ℚ)) =
          ((a.1.num : ℚ) * (b.1.den : ℚ) + (b.1.num : ℚ) * (a.1.den : ℚ)) * ((a.1 + b.1).den : ℚ) := by
        field_simp at hq
        linarith
      exact_mod_cast hq2
    have h2 := congrArg (Int.castRingHom (ZMod 2)) h1
    have hodd_zmod : ∀ {m : ℕ}, Odd m → (m : ZMod 2) = 1 := by
      intro m ⟨k, hk⟩
      rw [hk]
      push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      simp [h20]
    have ha1 : (a.1.den : ZMod 2) = 1 := hodd_zmod a.2
    have hb1 : (b.1.den : ZMod 2) = 1 := hodd_zmod b.2
    have hab1 : ((a.1 + b.1).den : ZMod 2) = 1 := hodd_zmod (a + b).2
    simpa [ha1, hb1, hab1] using h2

/-- The rank-2 valuation domain `R = { f ∈ ℚ⟦X⟧ | f(0) ∈ ℤ_{(2)} }`. -/
noncomputable def R : Subring (PowerSeries ℚ) where
  carrier := { f : PowerSeries ℚ | PowerSeries.constantCoeff ℚ f ∈ Z2 }
  mul_mem' {a b} ha hb := by
    change PowerSeries.constantCoeff ℚ (a * b) ∈ Z2
    rw [map_mul]
    exact Z2.mul_mem ha hb
  one_mem' := by
    change PowerSeries.constantCoeff ℚ 1 ∈ Z2
    rw [map_one]
    exact Z2.one_mem
  add_mem' {a b} ha hb := by
    change PowerSeries.constantCoeff ℚ (a + b) ∈ Z2
    rw [map_add]
    exact Z2.add_mem ha hb
  zero_mem' := by
    change PowerSeries.constantCoeff ℚ 0 ∈ Z2
    rw [map_zero]
    exact Z2.zero_mem
  neg_mem' {a} ha := by
    change PowerSeries.constantCoeff ℚ (-a) ∈ Z2
    rw [map_neg]
    exact Z2.neg_mem ha

noncomputable def constZ2 : R →+* Z2 where
  toFun f := ⟨PowerSeries.constantCoeff ℚ f.1, f.2⟩
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_mul' a b := by ext; simp
  map_add' a b := by ext; simp

noncomputable def P1 : Ideal R := RingHom.ker constZ2
noncomputable def Q : Ideal R := RingHom.ker (Z2ToZMod2.comp constZ2)

instance : (⊥ : Ideal R).IsPrime := Ideal.bot_prime
instance : P1.IsPrime := RingHom.ker_isPrime constZ2
instance : Q.IsPrime := RingHom.ker_isPrime (Z2ToZMod2.comp constZ2)

lemma R_isUnit_of_const_isUnit {f : R} (hf : IsUnit (constZ2 f)) : IsUnit f := by
  have hc_ne : PowerSeries.constantCoeff ℚ f.1 ≠ 0 := by
    intro h0
    have : constZ2 f = 0 := Subtype.ext h0
    rw [this] at hf
    exact not_isUnit_zero hf
  have huf : IsUnit f.1 := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc_ne)
  obtain ⟨u, hu⟩ := huf
  have hinv_const : PowerSeries.constantCoeff ℚ (u⁻¹ : (PowerSeries ℚ)ˣ).1 = (constZ2 f).1⁻¹ := by
    have h1 : f.1 * (u⁻¹ : (PowerSeries ℚ)ˣ).1 = 1 := by rw [← hu]; exact u.mul_inv
    have h2 := congrArg (PowerSeries.constantCoeff ℚ) h1
    rw [map_mul, map_one] at h2
    exact eq_inv_of_mul_eq_one_right h2
  obtain ⟨v, hv⟩ := hf
  have hv_val : (v⁻¹ : Z2ˣ).1.1 = (constZ2 f).1⁻¹ := by
    have h1 : (constZ2 f).1 * (v⁻¹ : Z2ˣ).1.1 = 1 := by
      rw [← hv]
      exact congrArg Subtype.val v.mul_inv
    exact eq_inv_of_mul_eq_one_right h1
  have hmem : (u⁻¹ : (PowerSeries ℚ)ˣ).1 ∈ R := by
    change PowerSeries.constantCoeff ℚ (u⁻¹ : (PowerSeries ℚ)ˣ).1 ∈ Z2
    rw [hinv_const, ← hv_val]
    exact (v⁻¹ : Z2ˣ).1.2
  refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : (PowerSeries ℚ)ˣ).1, hmem⟩, ?_⟩
  apply Subtype.ext
  change f.1 * (u⁻¹ : (PowerSeries ℚ)ˣ).1 = 1
  rw [← hu]
  exact u.mul_inv

lemma eq_bot_or_P1_or_Q (I : Ideal R) [I.IsPrime] : I = ⊥ ∨ I = P1 ∨ I = Q := by
  have hI_le_Q : I ≤ Q := by
    intro f hfI
    change Z2ToZMod2 (constZ2 f) = 0
    rcases Z2_isUnit_or_two_dvd (constZ2 f) with hu | ⟨r, hr⟩
    · exfalso
      exact Ideal.IsPrime.ne_top ‹I.IsPrime› (Ideal.eq_top_of_isUnit_mem I hfI (R_isUnit_of_const_isUnit hu))
    · rw [hr, map_mul]
      have h20 : Z2ToZMod2 2 = 0 := by
        change ((2 : ℚ).num : ZMod 2) = 0
        decide
      simp [h20]
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · by_cases hle : I ≤ P1
    · right; left
      apply le_antisymm hle
      have hex : ∃ f ∈ I, f ≠ 0 := by
        by_contra hno
        push_neg at hno
        apply hbot
        rw [eq_bot_iff]
        intro f hf
        exact Ideal.mem_bot.mpr (hno f hf)
      obtain ⟨f, hfI, hf0⟩ := hex
      have hf10 : f.1 ≠ 0 := fun h => hf0 (Subtype.ext h)
      have hord_lt : f.1.order < ⊤ := PowerSeries.order_finite_iff_ne_zero.mpr hf10
      let m : ℕ := f.1.order.lift hord_lt
      have hm_eq : (m : ℕ∞) = f.1.order :=
        (fun (x : ℕ∞) (hx : x < ⊤) => show (x.lift hx : ℕ∞) = x from by
          cases x with | top => exact absurd hx (lt_irrefl _) | coe n => rfl)
          f.1.order hord_lt
      obtain ⟨g, hfg⟩ := PowerSeries.X_pow_order_dvd hord_lt
      have hg_const_ne : PowerSeries.constantCoeff ℚ g ≠ 0 := by
        intro hg0
        have hXdvd : PowerSeries.X ∣ g := PowerSeries.X_dvd_iff.mpr hg0
        obtain ⟨g', rfl⟩ := hXdvd
        have hle_ord : ((m + 1 : ℕ) : ℕ∞) ≤ f.1.order := by
          rw [hfg]
          have h1 : PowerSeries.X ^ m * (PowerSeries.X * g') = PowerSeries.X ^ (m + 1) * g' := by
            rw [pow_succ]; ring
          rw [h1]
          exact PowerSeries.le_order _ _ (fun k hk => by
            rw [PowerSeries.coeff_X_pow_mul']
            have hlt : k < m + 1 := by exact_mod_cast hk
            rw [if_neg (not_le.mpr hlt)])
        rw [← hm_eq] at hle_ord
        norm_cast at hle_ord
        omega
      have hg_unit : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hg_const_ne)
      obtain ⟨ug, hug⟩ := hg_unit
      intro h hhP1
      have hh0 : PowerSeries.constantCoeff ℚ h.1 = 0 := congrArg Subtype.val hhP1
      obtain ⟨h1, hh1⟩ := PowerSeries.X_dvd_iff.mpr hh0
      have hfactor_mem : PowerSeries.X * (ug⁻¹ : (PowerSeries ℚ)ˣ).1 * h1 ^ (m + 1) ∈ R := by
        change PowerSeries.constantCoeff ℚ _ ∈ Z2
        simp only [map_mul, PowerSeries.constantCoeff_X, zero_mul]
        exact Z2.zero_mem
      let w : R := ⟨PowerSeries.X * (ug⁻¹ : (PowerSeries ℚ)ˣ).1 * h1 ^ (m + 1), hfactor_mem⟩
      have hpow_eq : h ^ (m + 1) = f * w := by
        apply Subtype.ext
        change h.1 ^ (m + 1) = f.1 * (PowerSeries.X * (ug⁻¹ : (PowerSeries ℚ)ˣ).1 * h1 ^ (m + 1))
        rw [hh1, hfg, mul_pow, ← hug]
        calc PowerSeries.X ^ (m + 1) * h1 ^ (m + 1)
            = PowerSeries.X ^ m * (1 * (PowerSeries.X * h1 ^ (m + 1))) := by rw [pow_succ]; ring
          _ = PowerSeries.X ^ m * ((ug.1 * (ug⁻¹ : (PowerSeries ℚ)ˣ).1) * (PowerSeries.X * h1 ^ (m + 1))) := by
              rw [ug.mul_inv]
          _ = PowerSeries.X ^ m * ug.1 * (PowerSeries.X * (ug⁻¹ : (PowerSeries ℚ)ˣ).1 * h1 ^ (m + 1)) := by
              ring
      have hpow_mem : h ^ (m + 1) ∈ I := by
        rw [hpow_eq]
        exact I.mul_mem_right w hfI
      exact Ideal.IsPrime.mem_of_pow_mem ‹I.IsPrime› (m + 1) hpow_mem
    · right; right
      apply le_antisymm hI_le_Q
      have hex : ∃ f ∈ I, f ∉ P1 := by
        by_contra hno
        push_neg at hno
        exact hle hno
      obtain ⟨f, hfI, hfP1⟩ := hex
      have hcf0 : constZ2 f ≠ 0 := hfP1
      obtain ⟨k, u, hcu⟩ := Z2_factor_two (constZ2 f).1.num.natAbs (constZ2 f) rfl hcf0
      have h2_mem : (2 : R) ∈ I := by
        have h2k_ne : ((2 : ℚ) ^ k : ℚ) ≠ 0 := by positivity
        let w1 : PowerSeries ℚ := PowerSeries.C ℚ ((2 : ℚ) ^ k)⁻¹ * f.1
        have hw1_const : PowerSeries.constantCoeff ℚ w1 = (u : Z2).1 := by
          simp only [w1, map_mul, PowerSeries.constantCoeff_C]
          have hcf_val : PowerSeries.constantCoeff ℚ f.1 = (2 : ℚ) ^ k * (u : Z2).1 := by
            have := congrArg Subtype.val hcu
            simpa [constZ2] using this
          rw [hcf_val]
          field_simp [h2k_ne]
        have hw1_mem : w1 ∈ R := by
          change PowerSeries.constantCoeff ℚ w1 ∈ Z2
          rw [hw1_const]
          exact (u : Z2).2
        let w : R := ⟨w1, hw1_mem⟩
        have hw_unit : IsUnit w := R_isUnit_of_const_isUnit (by
          have : constZ2 w = (u : Z2) := Subtype.ext hw1_const
          rw [this]
          exact u.isUnit)
        have hf_eq : f = (2 : R) ^ k * w := by
          apply Subtype.ext
          change f.1 = (2 : PowerSeries ℚ) ^ k * (PowerSeries.C ℚ ((2 : ℚ) ^ k)⁻¹ * f.1)
          have h2C : (2 : PowerSeries ℚ) ^ k = PowerSeries.C ℚ ((2 : ℚ) ^ k) := by
            rw [map_pow, map_ofNat]
          rw [h2C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h2k_ne, map_one, one_mul]
        have h2k_mem : (2 : R) ^ k ∈ I := by
          obtain ⟨uw, huw⟩ := hw_unit
          have h1 : (2 : R) ^ k = f * (uw⁻¹ : Rˣ).1 := by
            rw [hf_eq, ← huw, mul_assoc, uw.mul_inv, mul_one]
          rw [h1]
          exact I.mul_mem_right _ hfI
        exact Ideal.IsPrime.mem_of_pow_mem ‹I.IsPrime› k h2k_mem
      intro h hhQ
      have hch_dvd : ∃ r : Z2, constZ2 h = 2 * r := by
        rcases Z2_isUnit_or_two_dvd (constZ2 h) with hu | hr
        · exfalso
          have h1 : Z2ToZMod2 (constZ2 h) = 0 := hhQ
          obtain ⟨v, hv⟩ := hu
          have h2 : Z2ToZMod2 (constZ2 h) * Z2ToZMod2 (v⁻¹ : Z2ˣ).1 = 1 := by
            rw [← map_mul, ← hv, v.mul_inv, map_one]
          rw [h1, zero_mul] at h2
          exact zero_ne_one h2
        · exact hr
      obtain ⟨r, hr⟩ := hch_dvd
      have hdiv_mem : PowerSeries.C ℚ (2 : ℚ)⁻¹ * h.1 ∈ R := by
        change PowerSeries.constantCoeff ℚ _ ∈ Z2
        rw [map_mul, PowerSeries.constantCoeff_C]
        have hch_val : PowerSeries.constantCoeff ℚ h.1 = 2 * r.1 := by
          have := congrArg Subtype.val hr
          simpa [constZ2] using this
        rw [hch_val]
        have : (2 : ℚ)⁻¹ * (2 * r.1) = r.1 := by ring
        rw [this]
        exact r.2
      have hh_eq : h = (2 : R) * ⟨PowerSeries.C ℚ (2 : ℚ)⁻¹ * h.1, hdiv_mem⟩ := by
        apply Subtype.ext
        change h.1 = (2 : PowerSeries ℚ) * (PowerSeries.C ℚ (2 : ℚ)⁻¹ * h.1)
        have h2C : (2 : PowerSeries ℚ) = PowerSeries.C ℚ (2 : ℚ) := (map_ofNat (PowerSeries.C ℚ) 2).symm
        rw [h2C, ← mul_assoc, ← map_mul]
        norm_num
      rw [hh_eq]
      exact I.mul_mem_right _ h2_mem

lemma bot_lt_P1 : (⊥ : Ideal R) < P1 := by
  refine lt_of_le_of_ne bot_le ?_
  intro heq
  have hX_mem : (PowerSeries.X : PowerSeries ℚ) ∈ R := by
    change PowerSeries.constantCoeff ℚ PowerSeries.X ∈ Z2
    rw [PowerSeries.constantCoeff_X]
    exact Z2.zero_mem
  let xR : R := ⟨PowerSeries.X, hX_mem⟩
  have hx_P1 : xR ∈ P1 := by
    change constZ2 xR = 0
    ext
    simp [constZ2, xR, PowerSeries.constantCoeff_X]
  rw [← heq, Ideal.mem_bot] at hx_P1
  have hX0 : (PowerSeries.X : PowerSeries ℚ) = 0 := congrArg Subtype.val hx_P1
  exact PowerSeries.X_ne_zero hX0

lemma P1_lt_Q : P1 < Q := by
  refine lt_of_le_of_ne ?_ ?_
  · intro f hf
    change Z2ToZMod2 (constZ2 f) = 0
    have : constZ2 f = 0 := hf
    rw [this, map_zero]
  · intro heq
    have h2Q : (2 : R) ∈ Q := by
      change Z2ToZMod2 (constZ2 (2 : R)) = 0
      change ((2 : ℚ).num : ZMod 2) = 0
      decide
    rw [← heq] at h2Q
    have h20 : (2 : ℚ) = 0 := congrArg Subtype.val h2Q
    norm_num at h20

lemma height_bot_eq_zero : (⊥ : Ideal R).height = 0 := by
  rw [Ideal.height_eq_primeHeight]
  apply le_antisymm _ (zero_le _)
  apply Order.height_le
  intro p hp
  by_contra hne
  have hpos : 0 < p.length := by
    cases h : p.length with
    | zero => exfalso; apply hne; rw [h]; rfl
    | succ m => exact Nat.succ_pos m
  have hlt : p 0 < p (Fin.last p.length) := p.strictMono (Fin.mk_lt_mk.mpr hpos)
  change (p 0).asIdeal < (p.last).asIdeal at hlt
  rw [hp] at hlt
  exact not_lt_bot hlt

lemma height_Q_quot_bot_eq_two : (Q.map (Ideal.Quotient.mk (⊥ : Ideal R))).height = 2 := by
  letI : DecidableEq (Ideal (R ⧸ (⊥ : Ideal R))) := Classical.decEq _
  let e : R ⧸ (⊥ : Ideal R) ≃+* R := RingEquiv.quotientBot R
  let mk : R →+* R ⧸ (⊥ : Ideal R) := Ideal.Quotient.mk (⊥ : Ideal R)
  have hmap_eq_comap : ∀ I : Ideal R, I.map mk = I.comap e.toRingHom := by
    intro I
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp hy
      exact hx
    · intro hy
      exact (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mpr
        ⟨e y, hy, e.symm_apply_apply y⟩
  have hQ_prime : (Q.map mk).IsPrime := by
    rw [hmap_eq_comap]; exact Ideal.IsPrime.comap e.toRingHom
  have hP1_prime : (P1.map mk).IsPrime := by
    rw [hmap_eq_comap]; exact Ideal.IsPrime.comap e.toRingHom
  have hbot_prime : ((⊥ : Ideal R).map mk).IsPrime := by
    rw [hmap_eq_comap]; exact Ideal.IsPrime.comap e.toRingHom
  have h_all_primes : ∀ I : Ideal (R ⧸ (⊥ : Ideal R)), I.IsPrime →
      I = (⊥ : Ideal R).map mk ∨ I = P1.map mk ∨ I = Q.map mk := by
    intro I hI
    let J : Ideal R := I.comap mk
    haveI : J.IsPrime := Ideal.IsPrime.comap mk
    have hJ_map : J.map mk = I := Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective I
    rcases eq_bot_or_P1_or_Q J with h | h | h
    · left; rw [← hJ_map, h]
    · right; left; rw [← hJ_map, h]
    · right; right; rw [← hJ_map, h]
  have hmap_inj : ∀ {I J : Ideal R}, I.map mk = J.map mk → I = J := by
    intro I J hij
    rw [hmap_eq_comap, hmap_eq_comap] at hij
    ext x
    have hx := SetLike.ext_iff.mp hij (mk x)
    exact hx
  have hlt1 : (⊥ : Ideal R).map mk < P1.map mk :=
    lt_of_le_of_ne (Ideal.map_mono (le_of_lt bot_lt_P1)) (fun h => ne_of_lt bot_lt_P1 (hmap_inj h))
  have hlt2 : P1.map mk < Q.map mk :=
    lt_of_le_of_ne (Ideal.map_mono (le_of_lt P1_lt_Q)) (fun h => ne_of_lt P1_lt_Q (hmap_inj h))
  have hne1 : (⊥ : Ideal R).map mk ≠ P1.map mk := ne_of_lt hlt1
  have hne2 : P1.map mk ≠ Q.map mk := ne_of_lt hlt2
  have hne3 : (⊥ : Ideal R).map mk ≠ Q.map mk := ne_of_lt (lt_trans hlt1 hlt2)
  rw [Ideal.height_eq_primeHeight]
  apply le_antisymm
  · apply Order.height_le
    intro p _
    let f : PrimeSpectrum (R ⧸ (⊥ : Ideal R)) → Fin 3 := fun x =>
      if x.asIdeal = (⊥ : Ideal R).map mk then 0
      else if x.asIdeal = P1.map mk then 1
      else 2
    have hf_val0 : ∀ x : PrimeSpectrum (R ⧸ (⊥ : Ideal R)),
        x.asIdeal = (⊥ : Ideal R).map mk → f x = 0 := fun x hx => if_pos hx
    have hf_val1 : ∀ x : PrimeSpectrum (R ⧸ (⊥ : Ideal R)),
        x.asIdeal = P1.map mk → f x = 1 := fun x hx => by
      dsimp only [f]; rw [if_neg (by rw [hx]; exact hne1.symm), if_pos hx]
    have hf_val2 : ∀ x : PrimeSpectrum (R ⧸ (⊥ : Ideal R)),
        x.asIdeal = Q.map mk → f x = 2 := fun x hx => by
      dsimp only [f]; rw [if_neg (by rw [hx]; exact hne3.symm), if_neg (by rw [hx]; exact hne2.symm)]
    have hf_inj : Function.Injective f := by
      intro a b hab
      apply PrimeSpectrum.ext
      rcases h_all_primes a.asIdeal a.isPrime with ha | ha | ha <;>
        rcases h_all_primes b.asIdeal b.isPrime with hb | hb | hb
      · rw [ha, hb]
      · rw [hf_val0 a ha, hf_val1 b hb] at hab; exact absurd hab (by decide)
      · rw [hf_val0 a ha, hf_val2 b hb] at hab; exact absurd hab (by decide)
      · rw [hf_val1 a ha, hf_val0 b hb] at hab; exact absurd hab (by decide)
      · rw [ha, hb]
      · rw [hf_val1 a ha, hf_val2 b hb] at hab; exact absurd hab (by decide)
      · rw [hf_val2 a ha, hf_val0 b hb] at hab; exact absurd hab (by decide)
      · rw [hf_val2 a ha, hf_val1 b hb] at hab; exact absurd hab (by decide)
      · rw [ha, hb]
    have hcomp_inj : Function.Injective (f ∘ p.toFun) := hf_inj.comp p.strictMono.injective
    have hcard := Fintype.card_le_of_injective _ hcomp_inj
    simp only [Fintype.card_fin] at hcard
    exact_mod_cast (show p.length ≤ 2 by omega)
  · let c : LTSeries (PrimeSpectrum (R ⧸ (⊥ : Ideal R))) :=
      { length := 2
        toFun := ![⟨(⊥ : Ideal R).map mk, hbot_prime⟩, ⟨P1.map mk, hP1_prime⟩, ⟨Q.map mk, hQ_prime⟩]
        step := by
          intro i
          fin_cases i
          · exact hlt1
          · exact hlt2 }
    have hlast : c.last = ⟨Q.map mk, hQ_prime⟩ := rfl
    have hle := Order.length_le_height_last (p := c)
    rw [hlast] at hle
    exact hle

/-- Disproof of the exact Lean statement in `FATE-X_77_statement.lean`. -/
theorem not_infinite_intermediate_primes :
    ¬ (∀ (R : Type) [CommRing R] (P Q : Ideal R) (_le : P ≤ Q)
      [P.IsPrime] [Q.IsPrime] (h d : ℕ) (_lt : 1 < d) (_ht1 : P.height = h)
      (_ht2 : (Q.map (Ideal.Quotient.mk P)).height = d),
      {P' : Ideal R | P ≤ P' ∧ P' ≤ Q ∧ P'.IsPrime ∧ P'.height = h + 1 ∧
        (Q.map (Ideal.Quotient.mk P')).height = d - 1}.Infinite) := by
  intro H
  have hinf := H R (⊥ : Ideal R) Q bot_le 0 2 (by norm_num)
    height_bot_eq_zero height_Q_quot_bot_eq_two
  have hfin : ({P' : Ideal R | (⊥ : Ideal R) ≤ P' ∧ P' ≤ Q ∧ P'.IsPrime ∧ P'.height = 0 + 1 ∧
      (Q.map (Ideal.Quotient.mk P')).height = 2 - 1}).Finite := by
    refine Set.Finite.subset (s := ({⊥, P1, Q} : Set (Ideal R))) (by simp) ?_
    intro P' hP'
    haveI : P'.IsPrime := hP'.2.2.1
    rcases eq_bot_or_P1_or_Q P' with h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
  exact hinf hfin

end FateX77Counterexample

#print axioms FateX77Counterexample.not_infinite_intermediate_primes
