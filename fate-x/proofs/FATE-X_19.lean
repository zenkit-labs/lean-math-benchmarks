import Mathlib

/--
Let $E$ denote the algebra $\mathbb{Q}(\sqrt{(2+\sqrt 2)(3+\sqrt 3)})
-/
abbrev E : Type := (Algebra.adjoin ℚ {Real.sqrt ((2 + Real.sqrt 2) * (3 + Real.sqrt 3))})

namespace FATE_X_19_Aux

private noncomputable abbrev α : ℝ := Real.sqrt ((2 + Real.sqrt 2) * (3 + Real.sqrt 3))

private lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sq_α : α ^ 2 = (2 + Real.sqrt 2) * (3 + Real.sqrt 3) := Real.sq_sqrt (by positivity)

private lemma rat_sq_ne_of_prime {n p : ℕ} (hp : Nat.Prime p) (h1 : p ∣ n) (h2 : ¬ p ^ 2 ∣ n)
    (r : ℚ) : r ^ 2 ≠ (n : ℚ) := by
  intro h
  have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = (n : ℚ) := by
    simpa [Rat.num_div_den] using h
  have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp r.pos)
  have hz : (r.num : ℚ) ^ 2 = (n : ℚ) * (r.den : ℚ) ^ 2 := by
    field_simp at hq
    linarith
  have hz' : r.num ^ 2 = (n : ℤ) * (r.den : ℤ) ^ 2 := by exact_mod_cast hz
  have hnum : r.num.natAbs ^ 2 = n * r.den ^ 2 := by
    have h0 := congrArg Int.natAbs hz'
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h0
  have hp_num : p ∣ r.num.natAbs :=
    hp.dvd_of_dvd_pow (hnum ▸ dvd_mul_of_dvd_left h1 _)
  rcases hp_num with ⟨k, hk⟩
  have hden_dvd : p ^ 2 ∣ n * r.den ^ 2 := by
    rw [← hnum, hk, mul_pow]
    exact dvd_mul_right _ _
  have hcop : Nat.Coprime p r.den := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have hdvd : Nat.gcd p r.den ∣ Nat.gcd (p * k) r.den :=
      Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p r.den) k) (Nat.gcd_dvd_right p r.den)
    rwa [← hk, r.reduced.gcd_eq_one] at hdvd
  have hcop2 : Nat.Coprime (p ^ 2) (r.den ^ 2) := (hcop.pow_left 2).pow_right 2
  exact h2 (hcop2.dvd_of_dvd_mul_right hden_dvd)

private lemma rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 :=
  rat_sq_ne_of_prime Nat.prime_two (by decide) (by decide) r

private lemma rat_sq_ne_three (r : ℚ) : r ^ 2 ≠ 3 :=
  rat_sq_ne_of_prime Nat.prime_three (by decide) (by decide) r

private lemma rat_sq_ne_six (r : ℚ) : r ^ 2 ≠ 6 :=
  rat_sq_ne_of_prime Nat.prime_two (by decide) (by decide) r

private lemma lin_indep_sqrt2 (p q : ℚ) (h : (p : ℝ) + (q : ℝ) * Real.sqrt 2 = 0) :
    p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq0
    have hqr : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    have hsq : Real.sqrt 2 = -(p : ℝ) / (q : ℝ) := by
      field_simp
      linarith
    have h2 : ((-p / q : ℚ) : ℝ) ^ 2 = (2 : ℝ) := by
      push_cast
      have hsq2 : Real.sqrt 2 ^ 2 = (-(p : ℝ) / (q : ℝ)) ^ 2 := congrArg (· ^ 2) hsq
      rw [sq_sqrt2] at hsq2
      linarith
    have h2q : (-p / q) ^ 2 = (2 : ℚ) := by exact_mod_cast h2
    exact rat_sq_ne_two (-p / q) h2q
  subst hq
  simp only [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨by exact_mod_cast h, rfl⟩

private structure K4 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

private lemma K4.ext {x y : K4} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c)
    (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

private instance : Zero K4 := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One K4 := ⟨⟨1, 0, 0, 0⟩⟩
private instance : Add K4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
private instance : Neg K4 := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
private instance : Sub K4 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
private instance : Mul K4 :=
  ⟨fun x y =>
    ⟨x.a * y.a + 2 * x.b * y.b + 3 * x.c * y.c + 6 * x.d * y.d,
     x.a * y.b + x.b * y.a + 3 * x.c * y.d + 3 * x.d * y.c,
     x.a * y.c + x.c * y.a + 2 * x.b * y.d + 2 * x.d * y.b,
     x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩⟩
private instance : SMul ℕ K4 := ⟨fun n x => ⟨n * x.a, n * x.b, n * x.c, n * x.d⟩⟩
private instance : SMul ℤ K4 := ⟨fun n x => ⟨n * x.a, n * x.b, n * x.c, n * x.d⟩⟩
private instance : SMul ℚ K4 := ⟨fun r x => ⟨r * x.a, r * x.b, r * x.c, r * x.d⟩⟩
private instance : Pow K4 ℕ := ⟨fun x n => npowRec n x⟩
private instance : NatCast K4 := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
private instance : IntCast K4 := ⟨fun n => ⟨n, 0, 0, 0⟩⟩

private lemma K4.zero_a : (0 : K4).a = 0 := rfl
private lemma K4.zero_b : (0 : K4).b = 0 := rfl
private lemma K4.zero_c : (0 : K4).c = 0 := rfl
private lemma K4.zero_d : (0 : K4).d = 0 := rfl
private lemma K4.one_a : (1 : K4).a = 1 := rfl
private lemma K4.one_b : (1 : K4).b = 0 := rfl
private lemma K4.one_c : (1 : K4).c = 0 := rfl
private lemma K4.one_d : (1 : K4).d = 0 := rfl
private lemma K4.add_a (x y : K4) : (x + y).a = x.a + y.a := rfl
private lemma K4.add_b (x y : K4) : (x + y).b = x.b + y.b := rfl
private lemma K4.add_c (x y : K4) : (x + y).c = x.c + y.c := rfl
private lemma K4.add_d (x y : K4) : (x + y).d = x.d + y.d := rfl
private lemma K4.neg_a (x : K4) : (-x).a = -x.a := rfl
private lemma K4.neg_b (x : K4) : (-x).b = -x.b := rfl
private lemma K4.neg_c (x : K4) : (-x).c = -x.c := rfl
private lemma K4.neg_d (x : K4) : (-x).d = -x.d := rfl
private lemma K4.sub_a (x y : K4) : (x - y).a = x.a - y.a := rfl
private lemma K4.sub_b (x y : K4) : (x - y).b = x.b - y.b := rfl
private lemma K4.sub_c (x y : K4) : (x - y).c = x.c - y.c := rfl
private lemma K4.sub_d (x y : K4) : (x - y).d = x.d - y.d := rfl
private lemma K4.mul_a (x y : K4) :
    (x * y).a = x.a * y.a + 2 * x.b * y.b + 3 * x.c * y.c + 6 * x.d * y.d := rfl
private lemma K4.mul_b (x y : K4) :
    (x * y).b = x.a * y.b + x.b * y.a + 3 * x.c * y.d + 3 * x.d * y.c := rfl
private lemma K4.mul_c (x y : K4) :
    (x * y).c = x.a * y.c + x.c * y.a + 2 * x.b * y.d + 2 * x.d * y.b := rfl
private lemma K4.mul_d (x y : K4) :
    (x * y).d = x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b := rfl
private lemma K4.smul_a (r : ℚ) (x : K4) : (r • x).a = r * x.a := rfl
private lemma K4.smul_b (r : ℚ) (x : K4) : (r • x).b = r * x.b := rfl
private lemma K4.smul_c (r : ℚ) (x : K4) : (r • x).c = r * x.c := rfl
private lemma K4.smul_d (r : ℚ) (x : K4) : (r • x).d = r * x.d := rfl

private noncomputable def toRealK4Fun (x : K4) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2 + (x.c : ℝ) * Real.sqrt 3 +
    (x.d : ℝ) * (Real.sqrt 2 * Real.sqrt 3)

private lemma toRealK4Fun_zero : toRealK4Fun 0 = 0 := by
  simp only [toRealK4Fun, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d, Rat.cast_zero, zero_mul, add_zero]

private lemma toRealK4Fun_one : toRealK4Fun 1 = 1 := by
  simp only [toRealK4Fun, K4.one_a, K4.one_b, K4.one_c, K4.one_d, Rat.cast_one, Rat.cast_zero,
    zero_mul, add_zero]

private lemma toRealK4Fun_add (x y : K4) : toRealK4Fun (x + y) = toRealK4Fun x + toRealK4Fun y := by
  simp only [toRealK4Fun, K4.add_a, K4.add_b, K4.add_c, K4.add_d, Rat.cast_add]
  ring

private lemma toRealK4Fun_neg (x : K4) : toRealK4Fun (-x) = -toRealK4Fun x := by
  simp only [toRealK4Fun, K4.neg_a, K4.neg_b, K4.neg_c, K4.neg_d, Rat.cast_neg]
  ring

private lemma toRealK4Fun_sub (x y : K4) : toRealK4Fun (x - y) = toRealK4Fun x - toRealK4Fun y := by
  simp only [toRealK4Fun, K4.sub_a, K4.sub_b, K4.sub_c, K4.sub_d, Rat.cast_sub]
  ring

private lemma toRealK4Fun_mul (x y : K4) : toRealK4Fun (x * y) = toRealK4Fun x * toRealK4Fun y := by
  simp only [toRealK4Fun, K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d]
  push_cast
  linear_combination
    -((x.b : ℝ) * y.b + x.d * y.d * Real.sqrt 3 ^ 2 +
      (x.b * y.d + x.d * y.b) * Real.sqrt 3) * sq_sqrt2 -
    ((x.c : ℝ) * y.c + 2 * x.d * y.d +
      (x.c * y.d + x.d * y.c) * Real.sqrt 2) * sq_sqrt3

private lemma toRealK4Fun_nsmul (n : ℕ) (x : K4) : toRealK4Fun (n • x) = n • toRealK4Fun x := by
  rw [nsmul_eq_mul]
  change ((n * x.a : ℚ) : ℝ) + ((n * x.b : ℚ) : ℝ) * Real.sqrt 2 +
      ((n * x.c : ℚ) : ℝ) * Real.sqrt 3 + ((n * x.d : ℚ) : ℝ) * (Real.sqrt 2 * Real.sqrt 3) =
    (n : ℝ) * toRealK4Fun x
  simp only [toRealK4Fun]
  push_cast
  ring

private lemma toRealK4Fun_zsmul (n : ℤ) (x : K4) : toRealK4Fun (n • x) = n • toRealK4Fun x := by
  rw [zsmul_eq_mul]
  change ((n * x.a : ℚ) : ℝ) + ((n * x.b : ℚ) : ℝ) * Real.sqrt 2 +
      ((n * x.c : ℚ) : ℝ) * Real.sqrt 3 + ((n * x.d : ℚ) : ℝ) * (Real.sqrt 2 * Real.sqrt 3) =
    (n : ℝ) * toRealK4Fun x
  simp only [toRealK4Fun]
  push_cast
  ring

private lemma toRealK4Fun_pow (x : K4) (n : ℕ) : toRealK4Fun (x ^ n) = toRealK4Fun x ^ n := by
  induction n with
  | zero => exact toRealK4Fun_one
  | succ n ih =>
    change toRealK4Fun (x ^ n * x) = toRealK4Fun x ^ (n + 1)
    rw [toRealK4Fun_mul, ih, pow_succ]

private lemma toRealK4Fun_natCast (n : ℕ) : toRealK4Fun (n : K4) = (n : ℝ) := by
  change ((n : ℚ) : ℝ) + (0 : ℚ) * Real.sqrt 2 + (0 : ℚ) * Real.sqrt 3 +
    (0 : ℚ) * (Real.sqrt 2 * Real.sqrt 3) = (n : ℝ)
  simp

private lemma toRealK4Fun_intCast (n : ℤ) : toRealK4Fun (n : K4) = (n : ℝ) := by
  change ((n : ℚ) : ℝ) + (0 : ℚ) * Real.sqrt 2 + (0 : ℚ) * Real.sqrt 3 +
    (0 : ℚ) * (Real.sqrt 2 * Real.sqrt 3) = (n : ℝ)
  simp

private lemma toRealK4Fun_eq_zero {x : K4} (hx : toRealK4Fun x = 0) : x = 0 := by
  have hcd : x.c = 0 ∧ x.d = 0 := by
    by_contra hne
    have hdenom : x.c ^ 2 - 2 * x.d ^ 2 ≠ 0 := by
      intro h0
      by_cases hd0 : x.d = 0
      · rw [hd0] at h0
        have hc0 : x.c = 0 := by nlinarith
        exact hne ⟨hc0, hd0⟩
      · have h2 : (x.c / x.d) ^ 2 = 2 := by field_simp; linarith
        exact rat_sq_ne_two (x.c / x.d) h2
    let den : ℚ := x.c ^ 2 - 2 * x.d ^ 2
    let p : ℚ := -(x.a * x.c - 2 * x.b * x.d) / den
    let q : ℚ := -(x.b * x.c - x.a * x.d) / den
    have hmul : ((x.c : ℝ) - (x.d : ℝ) * Real.sqrt 2) * toRealK4Fun x = 0 := by rw [hx, mul_zero]
    have hlin : (den : ℝ) * Real.sqrt 3 =
        -((x.a * x.c - 2 * x.b * x.d : ℚ) : ℝ) -
        ((x.b * x.c - x.a * x.d : ℚ) : ℝ) * Real.sqrt 2 := by
      dsimp only [toRealK4Fun, den] at hmul ⊢
      push_cast at hmul ⊢
      linear_combination hmul + (x.b * x.d + x.d ^ 2 * Real.sqrt 3) * sq_sqrt2
    have hrt3 : Real.sqrt 3 = (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by
      have hdenr : (den : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hdenom
      dsimp only [p, q]
      push_cast at hlin ⊢
      field_simp
      linarith
    have hsq : ((p ^ 2 + 2 * q ^ 2 - 3 : ℚ) : ℝ) + ((2 * p * q : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
      have h3 : Real.sqrt 3 ^ 2 = ((p : ℝ) + (q : ℝ) * Real.sqrt 2) ^ 2 := congrArg (· ^ 2) hrt3
      rw [sq_sqrt3] at h3
      push_cast
      linear_combination -h3 - (q : ℝ) ^ 2 * sq_sqrt2
    rcases lin_indep_sqrt2 (p ^ 2 + 2 * q ^ 2 - 3) (2 * p * q) hsq with ⟨h1, h2⟩
    have hpq0 : p = 0 ∨ q = 0 := mul_eq_zero.mp (by linarith)
    rcases hpq0 with hp0 | hq0
    · rw [hp0] at h1
      exact rat_sq_ne_six (2 * q) (by linarith)
    · rw [hq0] at h1
      exact rat_sq_ne_three p (by linarith)
  rcases hcd with ⟨hc, hd⟩
  have hab : (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2 = 0 := by
    simp only [toRealK4Fun, hc, hd, Rat.cast_zero, zero_mul, add_zero] at hx
    exact hx
  rcases lin_indep_sqrt2 x.a x.b hab with ⟨ha, hb⟩
  exact K4.ext ha hb hc hd

private lemma toRealK4Fun_injective : Function.Injective toRealK4Fun := by
  intro x y hxy
  have h0 : toRealK4Fun (x - y) = 0 := by rw [toRealK4Fun_sub, hxy, sub_self]
  have hsub : x - y = 0 := toRealK4Fun_eq_zero h0
  exact K4.ext
    (sub_eq_zero.mp (congrArg K4.a hsub))
    (sub_eq_zero.mp (congrArg K4.b hsub))
    (sub_eq_zero.mp (congrArg K4.c hsub))
    (sub_eq_zero.mp (congrArg K4.d hsub))

private noncomputable instance : CommRing K4 :=
  toRealK4Fun_injective.commRing toRealK4Fun
    toRealK4Fun_zero toRealK4Fun_one toRealK4Fun_add toRealK4Fun_mul
    toRealK4Fun_neg toRealK4Fun_sub toRealK4Fun_nsmul toRealK4Fun_zsmul
    toRealK4Fun_pow toRealK4Fun_natCast toRealK4Fun_intCast

private def K4.ofRat : ℚ →+* K4 where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' x y := by
    apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d] <;> ring
  map_zero' := rfl
  map_add' x y := by
    apply K4.ext <;> simp only [K4.add_a, K4.add_b, K4.add_c, K4.add_d] <;> ring

private noncomputable instance : Algebra ℚ K4 where
  algebraMap := K4.ofRat
  commutes' r x := mul_comm _ _
  smul_def' r x := by
    apply K4.ext <;> simp only [K4.smul_a, K4.smul_b, K4.smul_c, K4.smul_d,
      K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.ofRat, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk] <;> ring

private noncomputable def toRealK4 : K4 →ₐ[ℚ] ℝ where
  toFun := toRealK4Fun
  map_one' := toRealK4Fun_one
  map_mul' := toRealK4Fun_mul
  map_zero' := toRealK4Fun_zero
  map_add' := toRealK4Fun_add
  commutes' r := by
    change toRealK4Fun ⟨r, 0, 0, 0⟩ = (r : ℝ)
    simp only [toRealK4Fun, Rat.cast_zero, zero_mul, add_zero]

private def g1 : K4 →+* K4 where
  toFun x := ⟨x.a, -x.b, x.c, -x.d⟩
  map_one' := by apply K4.ext <;> simp only [K4.one_a, K4.one_b, K4.one_c, K4.one_d, neg_zero]
  map_mul' x y := by
    apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d] <;> ring
  map_zero' := by apply K4.ext <;> simp only [K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d, neg_zero]
  map_add' x y := by
    apply K4.ext <;> simp only [K4.add_a, K4.add_b, K4.add_c, K4.add_d] <;> ring

private def g2 : K4 →+* K4 where
  toFun x := ⟨x.a, x.b, -x.c, -x.d⟩
  map_one' := by apply K4.ext <;> simp only [K4.one_a, K4.one_b, K4.one_c, K4.one_d, neg_zero]
  map_mul' x y := by
    apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d] <;> ring
  map_zero' := by apply K4.ext <;> simp only [K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d, neg_zero]
  map_add' x y := by
    apply K4.ext <;> simp only [K4.add_a, K4.add_b, K4.add_c, K4.add_d] <;> ring

private lemma g1_g1 (x : K4) : g1 (g1 x) = x := by
  apply K4.ext <;> simp only [g1, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, neg_neg]

private lemma g2_g2 (x : K4) : g2 (g2 x) = x := by
  apply K4.ext <;> simp only [g2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, neg_neg]

private lemma g1_g2 (x : K4) : g1 (g2 x) = g2 (g1 x) := by
  apply K4.ext <;> simp only [g1, g2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, neg_neg]

private lemma K4_exists_inv {y : K4} (hy : y ≠ 0) : ∃ z : K4, y * z = 1 := by
  let y1 := g2 y
  let prod1 := y * y1
  let u := prod1.a
  let v := prod1.b
  have hc0 : prod1.c = 0 := by
    simp only [prod1, y1, g2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, K4.mul_c]
    ring
  have hd0 : prod1.d = 0 := by
    simp only [prod1, y1, g2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, K4.mul_d]
    ring
  have hden : u ^ 2 - 2 * v ^ 2 ≠ 0 := by
    intro h0
    have huv : u = 0 ∧ v = 0 := by
      by_cases hv : v = 0
      · exact ⟨by nlinarith, hv⟩
      · exfalso
        exact rat_sq_ne_two (u / v) (by field_simp; linarith)
    have hp0 : prod1 = 0 := K4.ext huv.1 huv.2 hc0 hd0
    have hrmul : toRealK4 y * toRealK4 y1 = 0 := by
      rw [← map_mul, show y * y1 = prod1 from rfl, hp0, map_zero]
    rcases mul_eq_zero.mp hrmul with h1 | h2
    · exact hy (toRealK4Fun_eq_zero h1)
    · have hy1 : g2 y = 0 := toRealK4Fun_eq_zero h2
      have : y = 0 := by rw [← g2_g2 y, hy1, map_zero]
      exact hy this
  let d := (u ^ 2 - 2 * v ^ 2)⁻¹
  refine ⟨y1 * ⟨u * d, -v * d, 0, 0⟩, ?_⟩
  rw [← mul_assoc]
  have hp : y * y1 = ⟨u, v, 0, 0⟩ := K4.ext rfl rfl hc0 hd0
  rw [hp]
  apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d,
    K4.one_a, K4.one_b, K4.one_c, K4.one_d, d] <;> field_simp [hden] <;> ring

private def sK4 : K4 := ⟨6, 3, 2, 1⟩

private lemma toRealK4_sK4 : toRealK4 sK4 = α ^ 2 := by
  rw [sq_α]
  change (6 : ℚ) + (3 : ℚ) * Real.sqrt 2 + (2 : ℚ) * Real.sqrt 3 +
      (1 : ℚ) * (Real.sqrt 2 * Real.sqrt 3) = (2 + Real.sqrt 2) * (3 + Real.sqrt 3)
  push_cast
  ring

private structure A8 where
  re : K4
  im : K4

private lemma A8.ext {x y : A8} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private instance : Zero A8 := ⟨⟨0, 0⟩⟩
private instance : One A8 := ⟨⟨1, 0⟩⟩
private instance : Add A8 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg A8 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub A8 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul A8 :=
  ⟨fun x y => ⟨x.re * y.re + x.im * y.im * sK4, x.re * y.im + x.im * y.re⟩⟩
private instance : SMul ℕ A8 := ⟨fun n x => ⟨n • x.re, n • x.im⟩⟩
private instance : SMul ℤ A8 := ⟨fun n x => ⟨n • x.re, n • x.im⟩⟩
private instance : SMul ℚ A8 := ⟨fun r x => ⟨r • x.re, r • x.im⟩⟩
private instance : Pow A8 ℕ := ⟨fun x n => npowRec n x⟩
private instance : NatCast A8 := ⟨fun n => ⟨n, 0⟩⟩
private instance : IntCast A8 := ⟨fun n => ⟨n, 0⟩⟩

private lemma A8.zero_re : (0 : A8).re = 0 := rfl
private lemma A8.zero_im : (0 : A8).im = 0 := rfl
private lemma A8.one_re : (1 : A8).re = 1 := rfl
private lemma A8.one_im : (1 : A8).im = 0 := rfl
private lemma A8.add_re (x y : A8) : (x + y).re = x.re + y.re := rfl
private lemma A8.add_im (x y : A8) : (x + y).im = x.im + y.im := rfl
private lemma A8.neg_re (x : A8) : (-x).re = -x.re := rfl
private lemma A8.neg_im (x : A8) : (-x).im = -x.im := rfl
private lemma A8.sub_re (x y : A8) : (x - y).re = x.re - y.re := rfl
private lemma A8.sub_im (x y : A8) : (x - y).im = x.im - y.im := rfl
private lemma A8.mul_re (x y : A8) : (x * y).re = x.re * y.re + x.im * y.im * sK4 := rfl
private lemma A8.mul_im (x y : A8) : (x * y).im = x.re * y.im + x.im * y.re := rfl
private lemma A8.smul_re (r : ℚ) (x : A8) : (r • x).re = r • x.re := rfl
private lemma A8.smul_im (r : ℚ) (x : A8) : (r • x).im = r • x.im := rfl

private noncomputable def toRealA8Fun (x : A8) : ℝ :=
  toRealK4 x.re + toRealK4 x.im * α

private lemma toRealA8Fun_zero : toRealA8Fun 0 = 0 := by
  simp only [toRealA8Fun, A8.zero_re, A8.zero_im, map_zero, zero_mul, add_zero]

private lemma toRealA8Fun_one : toRealA8Fun 1 = 1 := by
  simp only [toRealA8Fun, A8.one_re, A8.one_im, map_one, map_zero, zero_mul, add_zero]

private lemma toRealA8Fun_add (x y : A8) : toRealA8Fun (x + y) = toRealA8Fun x + toRealA8Fun y := by
  simp only [toRealA8Fun, A8.add_re, A8.add_im, map_add]
  ring

private lemma toRealA8Fun_neg (x : A8) : toRealA8Fun (-x) = -toRealA8Fun x := by
  simp only [toRealA8Fun, A8.neg_re, A8.neg_im, map_neg]
  ring

private lemma toRealA8Fun_sub (x y : A8) : toRealA8Fun (x - y) = toRealA8Fun x - toRealA8Fun y := by
  simp only [toRealA8Fun, A8.sub_re, A8.sub_im, map_sub]
  ring

private lemma toRealA8Fun_mul (x y : A8) : toRealA8Fun (x * y) = toRealA8Fun x * toRealA8Fun y := by
  simp only [toRealA8Fun, A8.mul_re, A8.mul_im, map_add, map_mul, toRealK4_sK4]
  ring

private lemma toRealA8Fun_nsmul (n : ℕ) (x : A8) : toRealA8Fun (n • x) = n • toRealA8Fun x := by
  change toRealK4 (n • x.re) + toRealK4 (n • x.im) * α = n • (toRealK4 x.re + toRealK4 x.im * α)
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  ring

private lemma toRealA8Fun_zsmul (n : ℤ) (x : A8) : toRealA8Fun (n • x) = n • toRealA8Fun x := by
  change toRealK4 (n • x.re) + toRealK4 (n • x.im) * α = n • (toRealK4 x.re + toRealK4 x.im * α)
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
  ring

private lemma toRealA8Fun_pow (x : A8) (n : ℕ) : toRealA8Fun (x ^ n) = toRealA8Fun x ^ n := by
  induction n with
  | zero => exact toRealA8Fun_one
  | succ n ih =>
    change toRealA8Fun (x ^ n * x) = toRealA8Fun x ^ (n + 1)
    rw [toRealA8Fun_mul, ih, pow_succ]

private lemma toRealA8Fun_natCast (n : ℕ) : toRealA8Fun (n : A8) = (n : ℝ) := by
  change toRealK4 (n : K4) + toRealK4 (0 : K4) * α = (n : ℝ)
  simp only [map_natCast, map_zero, zero_mul, add_zero]

private lemma toRealA8Fun_intCast (n : ℤ) : toRealA8Fun (n : A8) = (n : ℝ) := by
  change toRealK4 (n : K4) + toRealK4 (0 : K4) * α = (n : ℝ)
  simp only [map_intCast, map_zero, zero_mul, add_zero]

private lemma toRealA8Fun_eq_zero {z : A8} (hz : toRealA8Fun z = 0) : z = 0 := by
  have him : z.im = 0 := by
    by_contra him0
    rcases K4_exists_inv him0 with ⟨yinv, hyinv⟩
    let w : K4 := -z.re * yinv
    have hw : toRealK4 w = α := by
      have h1 : toRealK4 z.re + toRealK4 z.im * α = 0 := hz
      have h2 : toRealK4 z.im * toRealK4 yinv = 1 := by rw [← map_mul, hyinv, map_one]
      have h3 : toRealK4 w = -(toRealK4 z.re) * toRealK4 yinv := by
        simp only [w, map_mul, map_neg]
      linear_combination h3 - toRealK4 yinv * h1 + α * h2
    have hwsq : w * w = sK4 := by
      apply toRealK4Fun_injective
      change toRealK4 (w * w) = toRealK4 sK4
      rw [map_mul, hw, ← sq, toRealK4_sK4]
    let wg := w * g2 w
    have hwg_c : wg.c = 0 := by
      simp only [wg, g2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, K4.mul_c]
      ring
    have hwg_d : wg.d = 0 := by
      simp only [wg, g2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, K4.mul_d]
      ring
    let q0 : K4 := wg * ⟨1, -1 / 2, 0, 0⟩
    have hq0_c : q0.c = 0 := by
      simp only [q0, K4.mul_c, hwg_c, hwg_d]; ring
    have hq0_d : q0.d = 0 := by
      simp only [q0, K4.mul_d, hwg_c, hwg_d]; ring
    have hq0_sq : q0 * q0 = ⟨6, 0, 0, 0⟩ := by
      have hwg_sq : wg * wg = sK4 * g2 sK4 := by
        calc
          wg * wg = (w * w) * (g2 w * g2 w) := by ring
          _ = (w * w) * g2 (w * w) := by rw [← map_mul g2 w w]
          _ = sK4 * g2 sK4 := by rw [hwsq]
      calc
        q0 * q0 = (wg * wg) * (⟨1, -1 / 2, 0, 0⟩ * ⟨1, -1 / 2, 0, 0⟩) := by ring
        _ = (sK4 * g2 sK4) * (⟨1, -1 / 2, 0, 0⟩ * ⟨1, -1 / 2, 0, 0⟩) := by rw [hwg_sq]
        _ = ⟨6, 0, 0, 0⟩ := by
          apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, sK4, g2,
            RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> norm_num
    have ha6 : q0.a ^ 2 + 2 * q0.b ^ 2 = 6 := by
      have := congrArg K4.a hq0_sq
      simp only [K4.mul_a, hq0_c, hq0_d] at this
      linarith
    have hab0 : 2 * q0.a * q0.b = 0 := by
      have := congrArg K4.b hq0_sq
      simp only [K4.mul_b, hq0_c, hq0_d] at this
      linarith
    rcases mul_eq_zero.mp (show q0.a * q0.b = 0 by linarith) with ha0 | hb0
    · exact rat_sq_ne_three q0.b (by rw [ha0] at ha6; linarith)
    · exact rat_sq_ne_six q0.a (by rw [hb0] at ha6; linarith)
  have hre : z.re = 0 := by
    apply toRealK4Fun_eq_zero
    change toRealK4 z.re = 0
    simp only [toRealA8Fun, him, map_zero, zero_mul, add_zero] at hz
    exact hz
  exact A8.ext hre him

private lemma toRealA8Fun_injective : Function.Injective toRealA8Fun := by
  intro x y hxy
  have h0 : toRealA8Fun (x - y) = 0 := by rw [toRealA8Fun_sub, hxy, sub_self]
  have hsub : x - y = 0 := toRealA8Fun_eq_zero h0
  exact A8.ext (sub_eq_zero.mp (congrArg A8.re hsub)) (sub_eq_zero.mp (congrArg A8.im hsub))

private noncomputable instance : CommRing A8 :=
  toRealA8Fun_injective.commRing toRealA8Fun
    toRealA8Fun_zero toRealA8Fun_one toRealA8Fun_add toRealA8Fun_mul
    toRealA8Fun_neg toRealA8Fun_sub toRealA8Fun_nsmul toRealA8Fun_zsmul
    toRealA8Fun_pow toRealA8Fun_natCast toRealA8Fun_intCast

private def A8.ofRat : ℚ →+* A8 where
  toFun r := ⟨K4.ofRat r, 0⟩
  map_one' := rfl
  map_mul' x y := by
    apply A8.ext
    · simp only [A8.mul_re, map_mul, zero_mul, add_zero]
    · simp only [A8.mul_im, mul_zero, zero_mul, add_zero]
  map_zero' := rfl
  map_add' x y := by
    apply A8.ext
    · simp only [A8.add_re, map_add]
    · simp only [A8.add_im, add_zero]

private noncomputable instance : Algebra ℚ A8 where
  algebraMap := A8.ofRat
  commutes' r x := mul_comm _ _
  smul_def' r x := by
    apply A8.ext
    · change r • x.re = K4.ofRat r * x.re + 0 * x.im * sK4
      rw [zero_mul, zero_mul, add_zero, Algebra.smul_def]
      rfl
    · change r • x.im = K4.ofRat r * x.im + 0 * x.re
      rw [zero_mul, add_zero, Algebra.smul_def]
      rfl

private noncomputable def toRealA8 : A8 →ₐ[ℚ] ℝ where
  toFun := toRealA8Fun
  map_one' := toRealA8Fun_one
  map_mul' := toRealA8Fun_mul
  map_zero' := toRealA8Fun_zero
  map_add' := toRealA8Fun_add
  commutes' r := by
    change toRealK4 (K4.ofRat r) + toRealK4 0 * α = (r : ℝ)
    rw [map_zero, zero_mul, add_zero]
    exact toRealK4.commutes r

private def αA8 : A8 := ⟨0, 1⟩
private def uA8 : A8 := ⟨⟨0, 1, 0, 0⟩, 0⟩
private def vA8 : A8 := ⟨⟨0, 0, 1, 0⟩, 0⟩

private lemma sK4_sq : sK4 * sK4 = ⟨72, 48, 36, 24⟩ := by
  apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, sK4] <;> norm_num

private lemma sK4_cube : sK4 * sK4 * sK4 = ⟨1080, 756, 600, 420⟩ := by
  rw [sK4_sq]
  apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, sK4] <;> norm_num

private lemma αA8_sq : αA8 ^ 2 = ⟨sK4, 0⟩ := by
  rw [sq]
  apply A8.ext
  · simp only [A8.mul_re, αA8, zero_mul, zero_add, one_mul]
  · simp only [A8.mul_im, αA8, zero_mul, mul_zero, add_zero]

private lemma αA8_pow4 : αA8 ^ 4 = ⟨⟨72, 48, 36, 24⟩, 0⟩ := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, αA8_sq]
  apply A8.ext
  · simp only [A8.mul_re, zero_mul, add_zero, sK4_sq]
  · simp only [A8.mul_im, mul_zero, zero_mul, add_zero]

private lemma αA8_pow6 : αA8 ^ 6 = ⟨⟨1080, 756, 600, 420⟩, 0⟩ := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, αA8_pow4, αA8_sq]
  apply A8.ext
  · simp only [A8.mul_re, zero_mul, add_zero, ← sK4_sq, sK4_cube]
  · simp only [A8.mul_im, mul_zero, zero_mul, add_zero]

private lemma uA8_eq_poly :
    uA8 = (-5 / 2 : ℚ) • (αA8 ^ 2) + (5 / 6 : ℚ) • (αA8 ^ 4) + (-1 / 24 : ℚ) • (αA8 ^ 6) := by
  rw [αA8_sq, αA8_pow4, αA8_pow6]
  apply A8.ext
  · apply K4.ext <;> simp only [A8.add_re, A8.smul_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
      K4.smul_a, K4.smul_b, K4.smul_c, K4.smul_d, uA8, sK4] <;> norm_num
  · apply K4.ext <;> simp only [A8.add_im, A8.smul_im, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
      K4.smul_a, K4.smul_b, K4.smul_c, K4.smul_d, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d,
      uA8] <;> norm_num

private lemma vA8_eq_poly :
    vA8 = algebraMap ℚ A8 (-6) + (7 : ℚ) • (αA8 ^ 2) + (-7 / 4 : ℚ) • (αA8 ^ 4) +
      (1 / 12 : ℚ) • (αA8 ^ 6) := by
  rw [αA8_sq, αA8_pow4, αA8_pow6]
  apply A8.ext
  · apply K4.ext <;> simp only [A8.add_re, A8.smul_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
      K4.smul_a, K4.smul_b, K4.smul_c, K4.smul_d, vA8, sK4,
      show (algebraMap ℚ A8 (-6)).re = ⟨-6, 0, 0, 0⟩ from rfl] <;> norm_num
  · apply K4.ext <;> simp only [A8.add_im, A8.smul_im, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
      K4.smul_a, K4.smul_b, K4.smul_c, K4.smul_d, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d,
      vA8, show (algebraMap ℚ A8 (-6)).im = 0 from rfl] <;> norm_num

private lemma uvA8 : uA8 * vA8 = ⟨⟨0, 0, 0, 1⟩, 0⟩ := by
  apply A8.ext
  · apply K4.ext <;> simp only [A8.mul_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
      K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d,
      uA8, vA8, sK4] <;> norm_num
  · apply K4.ext <;> simp only [A8.mul_im, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
      K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d,
      uA8, vA8] <;> norm_num

private lemma A8_decomp (x : A8) :
    x = algebraMap ℚ A8 x.re.a + x.re.b • uA8 + x.re.c • vA8 + x.re.d • (uA8 * vA8) +
      (algebraMap ℚ A8 x.im.a + x.im.b • uA8 + x.im.c • vA8 + x.im.d • (uA8 * vA8)) * αA8 := by
  rw [uvA8]
  have halg : ∀ r : ℚ, (algebraMap ℚ A8 r).re = ⟨r, 0, 0, 0⟩ ∧ (algebraMap ℚ A8 r).im = 0 :=
    fun _ => ⟨rfl, rfl⟩
  apply A8.ext
  · apply K4.ext <;> simp only [A8.add_re, A8.mul_re, A8.smul_re, A8.add_im, A8.smul_im,
      (halg _).1, (halg _).2, uA8, vA8, αA8, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
      K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.smul_a, K4.smul_b, K4.smul_c, K4.smul_d,
      K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d, K4.one_a, K4.one_b, K4.one_c, K4.one_d] <;> ring
  · apply K4.ext <;> simp only [A8.add_im, A8.mul_im, A8.smul_im, A8.add_re, A8.smul_re,
      (halg _).1, (halg _).2, uA8, vA8, αA8, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
      K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.smul_a, K4.smul_b, K4.smul_c, K4.smul_d,
      K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d, K4.one_a, K4.one_b, K4.one_c, K4.one_d] <;> ring

private lemma A8_algHom_ext {f g : A8 →ₐ[ℚ] A8} (h : f αA8 = g αA8) : f = g := by
  have hu : f uA8 = g uA8 := by
    rw [uA8_eq_poly]
    simp only [map_add, map_smul, map_pow, h]
  have hv : f vA8 = g vA8 := by
    rw [vA8_eq_poly]
    simp only [map_add, map_smul, map_pow, AlgHom.commutes, h]
  ext x
  conv_lhs => rw [A8_decomp x]
  conv_rhs => rw [A8_decomp x]
  simp only [map_add, map_mul, map_smul, AlgHom.commutes, h, hu, hv]

private lemma toRealA8_mem_E (x : A8) : toRealA8 x ∈ Algebra.adjoin ℚ {α} := by
  have hα : toRealA8 αA8 ∈ Algebra.adjoin ℚ {α} := by
    have : toRealA8 αA8 = α := by
      change toRealK4 0 + toRealK4 1 * α = α
      rw [map_zero, map_one, zero_add, one_mul]
    rw [this]
    exact Algebra.subset_adjoin rfl
  have hu : toRealA8 uA8 ∈ Algebra.adjoin ℚ {α} := by
    rw [uA8_eq_poly, map_add, map_add, map_smul, map_smul, map_smul, map_pow, map_pow, map_pow]
    exact add_mem (add_mem (Subalgebra.smul_mem _ (pow_mem hα 2) _)
      (Subalgebra.smul_mem _ (pow_mem hα 4) _)) (Subalgebra.smul_mem _ (pow_mem hα 6) _)
  have hv : toRealA8 vA8 ∈ Algebra.adjoin ℚ {α} := by
    rw [vA8_eq_poly, map_add, map_add, map_add, AlgHom.commutes, map_smul, map_smul, map_smul,
      map_pow, map_pow, map_pow]
    exact add_mem (add_mem (add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (pow_mem hα 2) _))
      (Subalgebra.smul_mem _ (pow_mem hα 4) _)) (Subalgebra.smul_mem _ (pow_mem hα 6) _)
  rw [A8_decomp x]
  simp only [map_add, map_mul, map_smul, AlgHom.commutes]
  exact add_mem
    (add_mem (add_mem (add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hu _))
      (Subalgebra.smul_mem _ hv _)) (Subalgebra.smul_mem _ (mul_mem hu hv) _))
    (mul_mem (add_mem (add_mem (add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hu _))
      (Subalgebra.smul_mem _ hv _)) (Subalgebra.smul_mem _ (mul_mem hu hv) _)) hα)

private noncomputable def toE : A8 →ₐ[ℚ] E :=
  toRealA8.codRestrict (Algebra.adjoin ℚ {α}) toRealA8_mem_E

private noncomputable def eA8 : A8 ≃ₐ[ℚ] E :=
  AlgEquiv.ofBijective toE ⟨by
    intro x y hxy
    apply toRealA8Fun_injective
    exact congrArg Subtype.val hxy, by
    intro y
    have hle : Algebra.adjoin ℚ {α} ≤ toRealA8.range := by
      rw [Algebra.adjoin_le_iff]
      rintro r (rfl : r = α)
      refine ⟨αA8, ?_⟩
      change toRealK4 0 + toRealK4 1 * α = α
      rw [map_zero, map_one, zero_add, one_mul]
    rcases hle y.2 with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩⟩

private def cσ : K4 := ⟨-1, 1, 0, 0⟩
private def cτ : K4 := ⟨0, -1 / 2, 0, 1 / 2⟩

private lemma cσ_sq_mul_sK4 : cσ * cσ * sK4 = g1 sK4 := by
  apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, cσ, sK4, g1,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> norm_num

private lemma cτ_sq_mul_sK4 : cτ * cτ * sK4 = g2 sK4 := by
  apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, cτ, sK4, g2,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> norm_num

private noncomputable def σHom : A8 →ₐ[ℚ] A8 where
  toFun x := ⟨g1 x.re, g1 x.im * cσ⟩
  map_one' := by
    apply A8.ext
    · exact map_one g1
    · change g1 0 * cσ = 0; rw [map_zero, zero_mul]
  map_mul' x y := by
    apply A8.ext
    · simp only [A8.mul_re, map_add, map_mul]
      calc
        g1 x.re * g1 y.re + g1 x.im * g1 y.im * g1 sK4
            = g1 x.re * g1 y.re + g1 x.im * g1 y.im * (cσ * cσ * sK4) := by rw [cσ_sq_mul_sK4]
        _ = g1 x.re * g1 y.re + (g1 x.im * cσ) * (g1 y.im * cσ) * sK4 := by ring
    · simp only [A8.mul_im, map_add, map_mul]; ring
  map_zero' := by
    apply A8.ext
    · exact map_zero g1
    · change g1 0 * cσ = 0; rw [map_zero, zero_mul]
  map_add' x y := by
    apply A8.ext
    · exact map_add g1 x.re y.re
    · change g1 (x.im + y.im) * cσ = g1 x.im * cσ + g1 y.im * cσ
      rw [map_add, add_mul]
  commutes' r := by
    apply A8.ext
    · change g1 ⟨r, 0, 0, 0⟩ = ⟨r, 0, 0, 0⟩
      apply K4.ext <;> simp only [g1, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, neg_zero]
    · change g1 0 * cσ = 0; rw [map_zero, zero_mul]

private noncomputable def τHom : A8 →ₐ[ℚ] A8 where
  toFun x := ⟨g2 x.re, g2 x.im * cτ⟩
  map_one' := by
    apply A8.ext
    · exact map_one g2
    · change g2 0 * cτ = 0; rw [map_zero, zero_mul]
  map_mul' x y := by
    apply A8.ext
    · simp only [A8.mul_re, map_add, map_mul]
      calc
        g2 x.re * g2 y.re + g2 x.im * g2 y.im * g2 sK4
            = g2 x.re * g2 y.re + g2 x.im * g2 y.im * (cτ * cτ * sK4) := by rw [cτ_sq_mul_sK4]
        _ = g2 x.re * g2 y.re + (g2 x.im * cτ) * (g2 y.im * cτ) * sK4 := by ring
    · simp only [A8.mul_im, map_add, map_mul]; ring
  map_zero' := by
    apply A8.ext
    · exact map_zero g2
    · change g2 0 * cτ = 0; rw [map_zero, zero_mul]
  map_add' x y := by
    apply A8.ext
    · exact map_add g2 x.re y.re
    · change g2 (x.im + y.im) * cτ = g2 x.im * cτ + g2 y.im * cτ
      rw [map_add, add_mul]
  commutes' r := by
    apply A8.ext
    · change g2 ⟨r, 0, 0, 0⟩ = ⟨r, 0, 0, 0⟩
      apply K4.ext <;> simp only [g2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, neg_zero]
    · change g2 0 * cτ = 0; rw [map_zero, zero_mul]

private lemma g1_cσ_mul_cσ : g1 cσ * cσ = -1 := by
  apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.neg_a, K4.neg_b,
    K4.neg_c, K4.neg_d, K4.one_a, K4.one_b, K4.one_c, K4.one_d, g1, cσ,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> norm_num

private lemma g2_cτ_mul_cτ : g2 cτ * cτ = -1 := by
  apply K4.ext <;> simp only [K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.neg_a, K4.neg_b,
    K4.neg_c, K4.neg_d, K4.one_a, K4.one_b, K4.one_c, K4.one_d, g2, cτ,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> norm_num

private lemma g1_cτ : g1 cτ = -cτ := by
  apply K4.ext <;> simp only [K4.neg_a, K4.neg_b, K4.neg_c, K4.neg_d, g1, cτ,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> norm_num

private lemma g2_cσ : g2 cσ = cσ := by
  apply K4.ext <;> simp only [g2, cσ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> norm_num

private lemma σHom_sq (x : A8) : σHom (σHom x) = ⟨x.re, -x.im⟩ := by
  apply A8.ext
  · exact g1_g1 x.re
  · change g1 (g1 x.im * cσ) * cσ = -x.im
    rw [map_mul, g1_g1, mul_assoc, g1_cσ_mul_cσ]
    ring

private lemma τHom_sq (x : A8) : τHom (τHom x) = ⟨x.re, -x.im⟩ := by
  apply A8.ext
  · exact g2_g2 x.re
  · change g2 (g2 x.im * cτ) * cτ = -x.im
    rw [map_mul, g2_g2, mul_assoc, g2_cτ_mul_cτ]
    ring

private noncomputable def σ : A8 ≃ₐ[ℚ] A8 :=
  AlgEquiv.ofAlgHom σHom (σHom.comp (σHom.comp σHom))
    (by ext x; change σHom (σHom (σHom (σHom x))) = x; rw [σHom_sq, σHom_sq]; apply A8.ext <;> simp only [neg_neg])
    (by ext x; change σHom (σHom (σHom (σHom x))) = x; rw [σHom_sq, σHom_sq]; apply A8.ext <;> simp only [neg_neg])

private noncomputable def τ : A8 ≃ₐ[ℚ] A8 :=
  AlgEquiv.ofAlgHom τHom (τHom.comp (τHom.comp τHom))
    (by ext x; change τHom (τHom (τHom (τHom x))) = x; rw [τHom_sq, τHom_sq]; apply A8.ext <;> simp only [neg_neg])
    (by ext x; change τHom (τHom (τHom (τHom x))) = x; rw [τHom_sq, τHom_sq]; apply A8.ext <;> simp only [neg_neg])

private lemma σ_sq_eq_τ_sq : σ ^ 2 = τ ^ 2 := by
  ext x
  change σHom (σHom x) = τHom (τHom x)
  rw [σHom_sq, τHom_sq]

private lemma σ_pow_four : σ ^ 4 = 1 := by
  ext x
  change σHom (σHom (σHom (σHom x))) = x
  rw [σHom_sq, σHom_sq]
  apply A8.ext <;> simp only [neg_neg]

private lemma σ_mul_τ : σ * τ = τ * σ ^ 3 := by
  ext x
  change σHom (τHom x) = τHom (σHom (σHom (σHom x)))
  rw [σHom_sq]
  apply A8.ext
  · change g1 (g2 x.re) = g2 (g1 x.re)
    exact g1_g2 x.re
  · change g1 (g2 x.im * cτ) * cσ = g2 (-(g1 x.im * cσ)) * cτ
    rw [map_mul, map_neg, map_mul, g1_cτ, g2_cσ, g1_g2]
    ring

private lemma σ_pow_zmod (n : ℕ) : σ ^ (n % 4) = σ ^ n := by
  have h : σ ^ n = σ ^ (4 * (n / 4) + n % 4) := by rw [Nat.div_add_mod]
  rw [h, pow_add, pow_mul, σ_pow_four, one_pow, one_mul]

private lemma σ_pow_comm_τ (k : ℕ) : σ ^ k * τ = τ * σ ^ (3 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      σ ^ (k + 1) * τ = σ ^ k * (σ * τ) := by rw [pow_succ, mul_assoc]
      _ = σ ^ k * (τ * σ ^ 3) := by rw [σ_mul_τ]
      _ = (σ ^ k * τ) * σ ^ 3 := by rw [← mul_assoc]
      _ = τ * σ ^ (3 * k) * σ ^ 3 := by rw [ih]
      _ = τ * σ ^ (3 * (k + 1)) := by rw [mul_assoc, ← pow_add, show 3 * k + 3 = 3 * (k + 1) by omega]

private noncomputable def Ψ : QuaternionGroup 2 →* (A8 ≃ₐ[ℚ] A8) where
  toFun
    | .a i => σ ^ i.val
    | .xa i => τ * σ ^ i.val
  map_one' := by
    change σ ^ (0 : ZMod 4).val = 1
    simp
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j
    · change σ ^ (i + j).val = σ ^ i.val * σ ^ j.val
      rw [← pow_add, ZMod.val_add, σ_pow_zmod]
    · change τ * σ ^ (j - i).val = σ ^ i.val * (τ * σ ^ j.val)
      rw [← mul_assoc, σ_pow_comm_τ, mul_assoc, ← pow_add]
      have hmod : (j - i).val = (3 * i.val + j.val) % 4 := by
        fin_cases i <;> fin_cases j <;> decide
      rw [hmod, σ_pow_zmod]
    · change τ * σ ^ (i + j).val = (τ * σ ^ i.val) * σ ^ j.val
      rw [mul_assoc, ← pow_add, ZMod.val_add, σ_pow_zmod]
    · change σ ^ ((2 : ZMod 4) + j - i).val = (τ * σ ^ i.val) * (τ * σ ^ j.val)
      symm
      calc
        (τ * σ ^ i.val) * (τ * σ ^ j.val)
            = τ * (σ ^ i.val * τ) * σ ^ j.val := by group
        _ = τ * (τ * σ ^ (3 * i.val)) * σ ^ j.val := by rw [σ_pow_comm_τ]
        _ = (τ ^ 2) * σ ^ (3 * i.val + j.val) := by rw [sq, pow_add]; group
        _ = σ ^ 2 * σ ^ (3 * i.val + j.val) := by rw [← σ_sq_eq_τ_sq]
        _ = σ ^ (2 + (3 * i.val + j.val)) := by rw [← pow_add]
        _ = σ ^ ((2 + (3 * i.val + j.val)) % 4) := (σ_pow_zmod _).symm
        _ = σ ^ ((2 : ZMod 4) + j - i).val := by
            congr 1
            fin_cases i <;> fin_cases j <;> decide

private def rootIm : QuaternionGroup 2 → K4
  | .a 0 => ⟨1, 0, 0, 0⟩
  | .a 1 => ⟨-1, 1, 0, 0⟩
  | .a 2 => ⟨-1, 0, 0, 0⟩
  | .a 3 => ⟨1, -1, 0, 0⟩
  | .xa 0 => ⟨0, -1 / 2, 0, 1 / 2⟩
  | .xa 1 => ⟨-1, 1 / 2, 1, -1 / 2⟩
  | .xa 2 => ⟨0, 1 / 2, 0, -1 / 2⟩
  | .xa 3 => ⟨1, -1 / 2, -1, 1 / 2⟩

private lemma Ψ_apply_αA8_im (g : QuaternionGroup 2) : (Ψ g αA8).im = rootIm g := by
  have h1 : σHom αA8 = ⟨0, ⟨-1, 1, 0, 0⟩⟩ := by
    apply A8.ext
    · exact map_zero g1
    · change g1 1 * cσ = ⟨-1, 1, 0, 0⟩; rw [map_one, one_mul]; rfl
  have h2 : σHom (σHom αA8) = ⟨0, ⟨-1, 0, 0, 0⟩⟩ := by
    rw [σHom_sq]
    apply A8.ext
    · rfl
    · apply K4.ext <;> simp only [αA8, K4.neg_a, K4.neg_b, K4.neg_c, K4.neg_d,
        K4.one_a, K4.one_b, K4.one_c, K4.one_d] <;> norm_num
  have h3 : σHom (σHom (σHom αA8)) = ⟨0, ⟨1, -1, 0, 0⟩⟩ := by
    rw [σHom_sq, h1]
    apply A8.ext
    · rfl
    · apply K4.ext <;> simp only [K4.neg_a, K4.neg_b, K4.neg_c, K4.neg_d] <;> norm_num
  rcases g with i | i <;> fin_cases i
  · change ((1 : A8 ≃ₐ[ℚ] A8) αA8).im = _; rfl
  · change (σHom αA8).im = _; rw [h1]; rfl
  · change (σHom (σHom αA8)).im = _; rw [h2]; rfl
  · change (σHom (σHom (σHom αA8))).im = _; rw [h3]; rfl
  · change (τHom αA8).im = _
    change g2 1 * cτ = _; rw [map_one, one_mul]; rfl
  · change (τHom (σHom αA8)).im = _
    rw [h1]
    apply K4.ext <;> simp only [τHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, cτ, g2, rootIm] <;> norm_num
  · change (τHom (σHom (σHom αA8))).im = _
    rw [h2]
    apply K4.ext <;> simp only [τHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, cτ, g2, rootIm] <;> norm_num
  · change (τHom (σHom (σHom (σHom αA8)))).im = _
    rw [h3]
    apply K4.ext <;> simp only [τHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, cτ, g2, rootIm] <;> norm_num

private def decodeRoot (k : K4) : QuaternionGroup 2 :=
  if k.d = 0 then
    if k.b = 0 then (if k.a = 1 then .a 0 else .a 2)
    else (if k.b = 1 then .a 1 else .a 3)
  else
    if k.c = 0 then (if k.d = 1 / 2 then .xa 0 else .xa 2)
    else (if k.c = 1 then .xa 1 else .xa 3)

private lemma decodeRoot_rootIm (g : QuaternionGroup 2) : decodeRoot (rootIm g) = g := by
  rcases g with i | i <;> fin_cases i <;> (simp only [decodeRoot, rootIm]; norm_num; try rfl)

private lemma rootIm_inj : Function.Injective rootIm := by
  intro g h hgh
  rw [← decodeRoot_rootIm g, ← decodeRoot_rootIm h, hgh]

private lemma Ψ_apply_αA8_inj : Function.Injective (fun g : QuaternionGroup 2 => Ψ g αA8) := by
  intro g h hgh
  dsimp only at hgh
  apply rootIm_inj
  rw [← Ψ_apply_αA8_im, ← Ψ_apply_αA8_im, hgh]

private lemma Ψ_injective : Function.Injective Ψ := by
  intro g h hgh
  exact Ψ_apply_αA8_inj (by dsimp only; rw [hgh])

private lemma poly_factor (x : A8) :
    x ^ 8 - algebraMap ℚ A8 24 * x ^ 6 + algebraMap ℚ A8 144 * x ^ 4 -
      algebraMap ℚ A8 288 * x ^ 2 + algebraMap ℚ A8 144 =
      ((x - Ψ (.a 0) αA8) * (x - Ψ (.a 2) αA8)) *
      ((x - Ψ (.a 1) αA8) * (x - Ψ (.a 3) αA8)) *
      ((x - Ψ (.xa 0) αA8) * (x - Ψ (.xa 2) αA8)) *
      ((x - Ψ (.xa 1) αA8) * (x - Ψ (.xa 3) αA8)) := by
  have ha2 : Ψ (.a 2) αA8 = -Ψ (.a 0) αA8 := by
    change σHom (σHom αA8) = -αA8
    rw [σHom_sq]; apply A8.ext <;> simp only [A8.neg_re, A8.neg_im, αA8, neg_zero]
  have ha3 : Ψ (.a 3) αA8 = -Ψ (.a 1) αA8 := by
    change σHom (σHom (σHom αA8)) = -σHom αA8
    rw [σHom_sq]; apply A8.ext
    · change g1 0 = -g1 0; rw [map_zero, neg_zero]
    · rfl
  have hxa2 : Ψ (.xa 2) αA8 = -Ψ (.xa 0) αA8 := by
    change τHom (σHom (σHom αA8)) = -τHom αA8
    rw [σHom_sq]; apply A8.ext
    · change g2 0 = -g2 0; rw [map_zero, neg_zero]
    · change g2 (-1) * cτ = -(g2 1 * cτ); rw [map_neg, neg_mul]
  have hxa3 : Ψ (.xa 3) αA8 = -Ψ (.xa 1) αA8 := by
    change τHom (σHom (σHom (σHom αA8))) = -τHom (σHom αA8)
    rw [σHom_sq]; apply A8.ext
    · change g2 (g1 0) = -g2 (g1 0); rw [map_zero, map_zero, neg_zero]
    · change g2 (-(g1 1 * cσ)) * cτ = -(g2 (g1 1 * cσ) * cτ); rw [map_neg, neg_mul]
  rw [ha2, ha3, hxa2, hxa3]
  have hpair : ∀ a : A8, (x - a) * (x - -a) = x ^ 2 - a ^ 2 := fun a => by ring
  rw [hpair, hpair, hpair, hpair]
  have hr0 : (Ψ (.a 0) αA8) ^ 2 = ⟨⟨6, 3, 2, 1⟩, 0⟩ := αA8_sq
  have hr1 : (Ψ (.a 1) αA8) ^ 2 = ⟨⟨6, -3, 2, -1⟩, 0⟩ := by
    change (σHom αA8) ^ 2 = _
    rw [← map_pow, αA8_sq]
    apply A8.ext
    · apply K4.ext <;> simp only [σHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, g1, sK4] <;> norm_num
    · change g1 0 * cσ = 0; rw [map_zero, zero_mul]
  have hr2 : (Ψ (.xa 0) αA8) ^ 2 = ⟨⟨6, 3, -2, -1⟩, 0⟩ := by
    change (τHom αA8) ^ 2 = _
    rw [← map_pow, αA8_sq]
    apply A8.ext
    · apply K4.ext <;> simp only [τHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, g2, sK4] <;> norm_num
    · change g2 0 * cτ = 0; rw [map_zero, zero_mul]
  have hr3 : (Ψ (.xa 1) αA8) ^ 2 = ⟨⟨6, -3, -2, 1⟩, 0⟩ := by
    change (τHom (σHom αA8)) ^ 2 = _
    rw [← map_pow, ← map_pow, αA8_sq]
    apply A8.ext
    · apply K4.ext <;> simp only [τHom, σHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, g1, g2, sK4] <;> norm_num
    · change g2 (g1 0 * cσ) * cτ = 0; rw [map_zero, zero_mul, map_zero, zero_mul]
  rw [hr0, hr1, hr2, hr3]
  set r0 : A8 := ⟨⟨6, 3, 2, 1⟩, 0⟩
  set r1 : A8 := ⟨⟨6, -3, 2, -1⟩, 0⟩
  set r2 : A8 := ⟨⟨6, 3, -2, -1⟩, 0⟩
  set r3 : A8 := ⟨⟨6, -3, -2, 1⟩, 0⟩
  have h01 : (x ^ 2 - r0) * (x ^ 2 - r1) =
      x ^ 4 - ⟨⟨12, 0, 4, 0⟩, 0⟩ * x ^ 2 + ⟨⟨24, 0, 12, 0⟩, 0⟩ := by
    have hs : r0 + r1 = ⟨⟨12, 0, 4, 0⟩, 0⟩ := by
      apply A8.ext
      · apply K4.ext <;> simp only [A8.add_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d, r0, r1] <;> norm_num
      · exact add_zero 0
    have hp : r0 * r1 = ⟨⟨24, 0, 12, 0⟩, 0⟩ := by
      apply A8.ext
      · apply K4.ext <;> simp only [A8.mul_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
          K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d,
          r0, r1, sK4] <;> norm_num
      · simp only [A8.mul_im, r0, r1, mul_zero, zero_mul, add_zero]
    rw [← hs, ← hp]; ring
  have h23 : (x ^ 2 - r2) * (x ^ 2 - r3) =
      x ^ 4 - ⟨⟨12, 0, -4, 0⟩, 0⟩ * x ^ 2 + ⟨⟨24, 0, -12, 0⟩, 0⟩ := by
    have hs : r2 + r3 = ⟨⟨12, 0, -4, 0⟩, 0⟩ := by
      apply A8.ext
      · apply K4.ext <;> simp only [A8.add_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d, r2, r3] <;> norm_num
      · exact add_zero 0
    have hp : r2 * r3 = ⟨⟨24, 0, -12, 0⟩, 0⟩ := by
      apply A8.ext
      · apply K4.ext <;> simp only [A8.mul_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
          K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d,
          r2, r3, sK4] <;> norm_num
      · simp only [A8.mul_im, r2, r3, mul_zero, zero_mul, add_zero]
    rw [← hs, ← hp]; ring
  rw [mul_assoc _ (x ^ 2 - r2), h01, h23]
  set a1 : A8 := ⟨⟨12, 0, 4, 0⟩, 0⟩
  set b1 : A8 := ⟨⟨24, 0, 12, 0⟩, 0⟩
  set a2 : A8 := ⟨⟨12, 0, -4, 0⟩, 0⟩
  set b2 : A8 := ⟨⟨24, 0, -12, 0⟩, 0⟩
  have he1 : a1 + a2 = algebraMap ℚ A8 24 := by
    apply A8.ext
    · apply K4.ext <;> simp only [A8.add_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d, a1, a2,
        show (algebraMap ℚ A8 24).re = ⟨24, 0, 0, 0⟩ from rfl] <;> norm_num
    · exact add_zero 0
  have he2 : b1 + b2 + a1 * a2 = algebraMap ℚ A8 144 := by
    apply A8.ext
    · apply K4.ext <;> simp only [A8.add_re, A8.mul_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
        K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d,
        a1, a2, b1, b2, sK4, show (algebraMap ℚ A8 144).re = ⟨144, 0, 0, 0⟩ from rfl] <;> norm_num
    · simp only [A8.add_im, A8.mul_im, a1, a2, b1, b2, mul_zero, zero_mul, add_zero]; rfl
  have he3 : a1 * b2 + a2 * b1 = algebraMap ℚ A8 288 := by
    apply A8.ext
    · apply K4.ext <;> simp only [A8.add_re, A8.mul_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
        K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d,
        a1, a2, b1, b2, sK4, show (algebraMap ℚ A8 288).re = ⟨288, 0, 0, 0⟩ from rfl] <;> norm_num
    · simp only [A8.add_im, A8.mul_im, a1, a2, b1, b2, mul_zero, zero_mul, add_zero]; rfl
  have he4 : b1 * b2 = algebraMap ℚ A8 144 := by
    apply A8.ext
    · apply K4.ext <;> simp only [A8.mul_re, K4.add_a, K4.add_b, K4.add_c, K4.add_d,
        K4.mul_a, K4.mul_b, K4.mul_c, K4.mul_d, K4.zero_a, K4.zero_b, K4.zero_c, K4.zero_d,
        b1, b2, sK4, show (algebraMap ℚ A8 144).re = ⟨144, 0, 0, 0⟩ from rfl] <;> norm_num
    · simp only [A8.mul_im, b1, b2, mul_zero, zero_mul, add_zero]; rfl
  rw [← he1, ← he3]
  nth_rw 1 [← he2]
  rw [← he4]
  ring

private lemma A8_mul_eq_zero {x y : A8} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hr : toRealA8 x * toRealA8 y = 0 := by rw [← map_mul, h, map_zero]
  rcases mul_eq_zero.mp hr with hx | hy
  · exact Or.inl (toRealA8Fun_eq_zero hx)
  · exact Or.inr (toRealA8Fun_eq_zero hy)

private lemma Ψ_surjective : Function.Surjective Ψ := by
  intro φ
  have hα_root : αA8 ^ 8 - algebraMap ℚ A8 24 * αA8 ^ 6 + algebraMap ℚ A8 144 * αA8 ^ 4 -
      algebraMap ℚ A8 288 * αA8 ^ 2 + algebraMap ℚ A8 144 = 0 := by
    rw [poly_factor]
    have h0 : αA8 - Ψ (.a 0) αA8 = 0 := sub_self αA8
    rw [h0]
    simp only [zero_mul]
  have hφ_root : (φ αA8) ^ 8 - algebraMap ℚ A8 24 * (φ αA8) ^ 6 +
      algebraMap ℚ A8 144 * (φ αA8) ^ 4 - algebraMap ℚ A8 288 * (φ αA8) ^ 2 +
      algebraMap ℚ A8 144 = 0 := by
    have hmap := congrArg φ hα_root
    simp only [map_add, map_sub, map_mul, map_pow, AlgEquiv.commutes, map_zero] at hmap
    exact hmap
  rw [poly_factor] at hφ_root
  have hmem : ∃ g : QuaternionGroup 2, φ αA8 = Ψ g αA8 := by
    rcases A8_mul_eq_zero hφ_root with h123 | h4
    · rcases A8_mul_eq_zero h123 with h12 | h3
      · rcases A8_mul_eq_zero h12 with h1 | h2
        · rcases A8_mul_eq_zero h1 with ha0 | ha2
          · exact ⟨.a 0, sub_eq_zero.mp ha0⟩
          · exact ⟨.a 2, sub_eq_zero.mp ha2⟩
        · rcases A8_mul_eq_zero h2 with ha1 | ha3
          · exact ⟨.a 1, sub_eq_zero.mp ha1⟩
          · exact ⟨.a 3, sub_eq_zero.mp ha3⟩
      · rcases A8_mul_eq_zero h3 with hxa0 | hxa2
        · exact ⟨.xa 0, sub_eq_zero.mp hxa0⟩
        · exact ⟨.xa 2, sub_eq_zero.mp hxa2⟩
    · rcases A8_mul_eq_zero h4 with hxa1 | hxa3
      · exact ⟨.xa 1, sub_eq_zero.mp hxa1⟩
      · exact ⟨.xa 3, sub_eq_zero.mp hxa3⟩
  rcases hmem with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  have hhom : (Ψ g : A8 →ₐ[ℚ] A8) = (φ : A8 →ₐ[ℚ] A8) := A8_algHom_ext hg.symm
  ext x
  exact congrArg (fun f : A8 →ₐ[ℚ] A8 => f x) hhom

private noncomputable def autEquiv : (E ≃ₐ[ℚ] E) ≃* (A8 ≃ₐ[ℚ] A8) where
  toFun f := eA8.trans (f.trans eA8.symm)
  invFun g := eA8.symm.trans (g.trans eA8)
  left_inv f := AlgEquiv.ext fun x => by simp
  right_inv g := AlgEquiv.ext fun x => by simp
  map_mul' f₁ f₂ := AlgEquiv.ext fun x => by simp

end FATE_X_19_Aux

/--
Let $\alpha = \sqrt{(2+\sqrt 2)(3+\sqrt 3)}$ and consider the extension $E =\mathbb{Q}(\alpha)$.
Show that $\mathrm{Gal}(E/\mathbb{Q}) \cong Q_8$, the quaternion group of order $8$.
-/
theorem galoisGroup_iso_quaternion_group : Nonempty ((E ≃ₐ[ℚ] E) ≃* (QuaternionGroup 2)) := by
  exact ⟨FATE_X_19_Aux.autEquiv.trans
    (MulEquiv.ofBijective FATE_X_19_Aux.Ψ
      ⟨FATE_X_19_Aux.Ψ_injective, FATE_X_19_Aux.Ψ_surjective⟩).symm⟩
