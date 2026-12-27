import Mathlib

section FATE_X_98_Helpers

noncomputable section

open scoped NumberField

/-! ### Module 1: Valuation helpers & Taylor / Chain Rule / Universal No-Torsion Lemma -/

private abbrev ZVal := WithZero (Multiplicative ℤ)

private def zVal (k : ℤ) : ZVal := WithZero.coe (Multiplicative.ofAdd k)

private lemma zVal_ne_zero (k : ℤ) : zVal k ≠ 0 := WithZero.coe_ne_zero

private lemma zVal_zero : zVal 0 = 1 := by simp [zVal]

private lemma zVal_mul (a b : ℤ) : zVal a * zVal b = zVal (a + b) := by
  simp [zVal, ← WithZero.coe_mul, ← ofAdd_add]

private lemma zVal_le_zVal {a b : ℤ} : zVal a ≤ zVal b ↔ a ≤ b := by
  simp [zVal]

private lemma zVal_lt_zVal {a b : ℤ} : zVal a < zVal b ↔ a < b := by
  simp [zVal]

private lemma val_sum_le {L : Type} [Field L] (v : Valuation L ZVal) {ι : Type*}
    (s : Finset ι) (f : ι → L) (c : ZVal) (h : ∀ i ∈ s, v (f i) ≤ c) :
    v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (v.map_add _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma val_natCast_eq_one_of_not_dvd {L : Type} [Field L] (v : Valuation L ZVal)
    {p : ℕ} (hp : Nat.Prime p) {e : ℕ} (he : 1 ≤ e)
    (hvp : v (p : L) = zVal (-(e : ℤ))) (hvint : ∀ n : ℤ, v (n : L) ≤ 1)
    {u : ℕ} (hu : ¬ p ∣ u) : v (u : L) = 1 := by
  have hle : v (u : L) ≤ 1 := by simpa using hvint u
  refine le_antisymm hle ?_
  by_contra hlt
  push_neg at hlt
  have hcop : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hu
  have hbez := Nat.gcd_eq_gcd_ab p u
  rw [hcop.gcd_eq_one] at hbez
  have h1 : (1 : L) = (p : L) * (Nat.gcdA p u : L) + (u : L) * (Nat.gcdB p u : L) := by
    have := congrArg (Int.cast (R := L)) hbez
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using this
  have hvp_lt : v (p : L) < 1 := by
    rw [hvp, ← zVal_zero, zVal_lt_zVal]; omega
  have hterm1 : v ((p : L) * (Nat.gcdA p u : L)) < 1 := by
    rw [map_mul]
    calc v (p : L) * v (Nat.gcdA p u : L) ≤ v (p : L) * 1 := mul_le_mul_left' (hvint _) _
      _ = v (p : L) := mul_one _
      _ < 1 := hvp_lt
  have hterm2 : v ((u : L) * (Nat.gcdB p u : L)) < 1 := by
    rw [map_mul]
    calc v (u : L) * v (Nat.gcdB p u : L) ≤ v (u : L) * 1 := mul_le_mul_left' (hvint _) _
      _ = v (u : L) := mul_one _
      _ < 1 := hlt
  have hcontr : v (1 : L) < 1 := by
    rw [h1]
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt hterm1 hterm2)
  rw [map_one] at hcontr
  exact lt_irrefl 1 hcontr

private lemma val_intCast_eq_one_of_not_dvd {L : Type} [Field L] (v : Valuation L ZVal)
    {p : ℕ} (hp : Nat.Prime p) {e : ℕ} (he : 1 ≤ e)
    (hvp : v (p : L) = zVal (-(e : ℤ))) (hvint : ∀ n : ℤ, v (n : L) ≤ 1)
    {z : ℤ} (hz : ¬ p ∣ z.natAbs) : v (z : L) = 1 := by
  have h1 : v (z : L) = v (z.natAbs : L) := by
    rcases Int.natAbs_eq z with h | h
    · conv_lhs => rw [h]
      simp only [Int.cast_natCast]
    · conv_lhs => rw [h]
      simp only [Int.cast_neg, Int.cast_natCast, v.map_neg]
  rw [h1]
  exact val_natCast_eq_one_of_not_dvd v hp he hvp hvint hz

private def evalG {L : Type} [CommRing L] {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) L) (x : Fin r → L) : Fin r → L :=
  fun i => MvPolynomial.eval x (G i)

private def jacG {L : Type} [CommRing L] {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) L) (x : Fin r → L) : Matrix (Fin r) (Fin r) L :=
  fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (G i))

private def compG {L : Type} [CommRing L] {r : ℕ}
    (G₁ G₂ : Fin r → MvPolynomial (Fin r) L) : Fin r → MvPolynomial (Fin r) L :=
  fun i => MvPolynomial.aeval G₂ (G₁ i)

private def iterG {L : Type} [CommRing L] {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) L) : ℕ → Fin r → MvPolynomial (Fin r) L
  | 0 => fun i => MvPolynomial.X i
  | n + 1 => compG G (iterG G n)

private lemma eval_aeval_eq {L : Type} [CommRing L] {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) L) (x : Fin r → L) (P : MvPolynomial (Fin r) L) :
    MvPolynomial.eval x (MvPolynomial.aeval G P) = MvPolynomial.eval (evalG G x) P := by
  induction P using MvPolynomial.induction_on with
  | h_C a => simp
  | h_add p q hp hq => simp only [map_add, hp, hq]
  | h_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, evalG, hp]

private lemma evalG_compG {L : Type} [CommRing L] {r : ℕ}
    (G₁ G₂ : Fin r → MvPolynomial (Fin r) L) (x : Fin r → L) :
    evalG (compG G₁ G₂) x = evalG G₁ (evalG G₂ x) := by
  ext i
  exact eval_aeval_eq G₂ x (G₁ i)

private lemma evalG_iterG {L : Type} [CommRing L] {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) L) (n : ℕ) (x : Fin r → L) :
    evalG (iterG G n) x = (evalG G)^[n] x := by
  induction n with
  | zero => ext i; simp [evalG, iterG]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact evalG_compG G (iterG G n) x

private lemma pderiv_aeval {L : Type} [CommRing L] {r : ℕ}
    (G : Fin r → MvPolynomial (Fin r) L) (P : MvPolynomial (Fin r) L) (j : Fin r) :
    MvPolynomial.pderiv j (MvPolynomial.aeval G P) =
      ∑ k : Fin r, MvPolynomial.aeval G (MvPolynomial.pderiv k P) * MvPolynomial.pderiv j (G k) := by
  induction P using MvPolynomial.induction_on with
  | h_C a => simp
  | h_add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | h_X p i hp =>
    simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp,
      MvPolynomial.pderiv_X, Pi.single_apply]
    rw [Finset.sum_mul]
    have hsplit : ∑ k : Fin r,
        (MvPolynomial.aeval G (MvPolynomial.pderiv k p) * G i +
          MvPolynomial.aeval G p * MvPolynomial.aeval G (if i = k then (1 : MvPolynomial (Fin r) L) else 0)) *
        MvPolynomial.pderiv j (G k) =
      (∑ k : Fin r, MvPolynomial.aeval G (MvPolynomial.pderiv k p) * MvPolynomial.pderiv j (G k) * G i) +
      MvPolynomial.aeval G p * MvPolynomial.pderiv j (G i) := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsplit]

private lemma jacG_compG {L : Type} [CommRing L] {r : ℕ}
    (G₁ G₂ : Fin r → MvPolynomial (Fin r) L) (x : Fin r → L) :
    jacG (compG G₁ G₂) x = jacG G₁ (evalG G₂ x) * jacG G₂ x := by
  ext i j
  simp only [jacG, compG, pderiv_aeval, map_sum, map_mul, Matrix.mul_apply, eval_aeval_eq]

/-- Polynomials with coefficients in the valuation ring `{y | v y ≤ 1}`. -/
private def InValRing {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ}
    (P : MvPolynomial (Fin r) L) : Prop :=
  ∀ m : Fin r →₀ ℕ, v (P.coeff m) ≤ 1

private lemma inValRing_C {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ} {c : L}
    (hc : v c ≤ 1) : InValRing v (MvPolynomial.C c : MvPolynomial (Fin r) L) := by
  intro m; rw [MvPolynomial.coeff_C]; split_ifs <;> simp [hc]

private lemma inValRing_X {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ} (i : Fin r) :
    InValRing v (MvPolynomial.X i : MvPolynomial (Fin r) L) := by
  intro m; rw [MvPolynomial.coeff_X']; split_ifs <;> simp

private lemma inValRing_add {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ}
    {P Q : MvPolynomial (Fin r) L} (hP : InValRing v P) (hQ : InValRing v Q) :
    InValRing v (P + Q) := fun m => by
  rw [MvPolynomial.coeff_add]
  exact le_trans (v.map_add _ _) (max_le (hP m) (hQ m))

private lemma inValRing_mul {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ}
    {P Q : MvPolynomial (Fin r) L} (hP : InValRing v P) (hQ : InValRing v Q) :
    InValRing v (P * Q) := fun m => by
  rw [MvPolynomial.coeff_mul]
  refine val_sum_le v _ _ 1 fun p _ => ?_
  rw [map_mul]
  exact mul_le_one' (hP p.1) (hQ p.2)

private lemma inValRing_pderiv {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ}
    (hvint : ∀ n : ℤ, v (n : L) ≤ 1) {P : MvPolynomial (Fin r) L} (hP : InValRing v P) (j : Fin r) :
    InValRing v (MvPolynomial.pderiv j P) := by
  classical
  rw [P.as_sum, map_sum]
  have hsum : ∀ (s : Finset (Fin r →₀ ℕ)),
      InValRing v (∑ d ∈ s, MvPolynomial.pderiv j (MvPolynomial.monomial d (P.coeff d))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro m; simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine inValRing_add v ?_ ih
      rw [MvPolynomial.pderiv_monomial]
      intro m
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      · rw [map_mul]
        exact mul_le_one' (hP a) (by simpa using hvint (a j : ℕ))
      · simp
  exact hsum P.support

private lemma inValRing_aeval {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ}
    {G : Fin r → MvPolynomial (Fin r) L} (hG : ∀ i, InValRing v (G i))
    {P : MvPolynomial (Fin r) L} (hP : InValRing v P) :
    InValRing v (MvPolynomial.aeval G P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have hsum : InValRing v (∑ d ∈ P.support, MvPolynomial.C (P.coeff d) * ∏ i : Fin r, G i ^ d i) := by
    have : ∀ (s : Finset (Fin r →₀ ℕ)),
        InValRing v (∑ d ∈ s, MvPolynomial.C (P.coeff d) * ∏ i : Fin r, G i ^ d i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro m; simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine inValRing_add v ?_ ih
        refine inValRing_mul v (inValRing_C v (hP a)) ?_
        have hprod : ∀ (t : Finset (Fin r)), InValRing v (∏ i ∈ t, G i ^ a i) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro m; simp [MvPolynomial.coeff_one]; split_ifs <;> simp
          | @insert j t hj iht =>
            rw [Finset.prod_insert hj]
            refine inValRing_mul v ?_ iht
            induction (a j) with
            | zero => intro m; simp [MvPolynomial.coeff_one]; split_ifs <;> simp
            | succ n ihn => rw [pow_succ]; exact inValRing_mul v ihn (hG j)
        exact hprod Finset.univ
    exact this P.support
  exact hsum

private lemma inValRing_iterG {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ}
    {G : Fin r → MvPolynomial (Fin r) L} (hG : ∀ i, InValRing v (G i)) (n : ℕ) :
    ∀ i, InValRing v (iterG G n i) := by
  induction n with
  | zero => intro i; exact inValRing_X v i
  | succ n ih => intro i; exact inValRing_aeval v ih (hG i)

private lemma val_eval_le_one {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ}
    {P : MvPolynomial (Fin r) L} (hP : InValRing v P) {x : Fin r → L} (hx : ∀ i, v (x i) ≤ 1) :
    v (MvPolynomial.eval x P) ≤ 1 := by
  rw [MvPolynomial.eval_eq']
  refine val_sum_le v _ _ 1 fun d _ => ?_
  rw [map_mul]
  refine mul_le_one' (hP d) ?_
  rw [map_prod]
  refine Finset.prod_le_one' fun i _ => ?_
  rw [map_pow]
  exact pow_le_one' (hx i) _

private lemma val_eval_sub_le {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ}
    {P : MvPolynomial (Fin r) L} (hP : InValRing v P)
    {x y : Fin r → L} (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1)
    {c : ZVal} (hc : ∀ i, v (x i - y i) ≤ c) :
    v (MvPolynomial.eval x P - MvPolynomial.eval y P) ≤ c := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
  refine val_sum_le v _ _ c fun d _ => ?_
  rw [← mul_sub, map_mul]
  have hprod : v (∏ i : Fin r, x i ^ d i - ∏ i : Fin r, y i ^ d i) ≤ c := by
    have hpow : ∀ (a b : L) (n : ℕ), v a ≤ 1 → v b ≤ 1 → v (a - b) ≤ c → v (a ^ n - b ^ n) ≤ c := by
      intro a b n ha hb hab
      induction n with
      | zero => simp
      | succ n ih =>
        have hdec : a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) := by ring
        rw [hdec]
        refine le_trans (v.map_add _ _) (max_le ?_ ?_)
        · rw [map_mul]; exact le_trans (mul_le_mul' ih ha) (by rw [mul_one])
        · rw [map_mul]
          have hbn : v (b ^ n) ≤ 1 := by rw [map_pow]; exact pow_le_one' hb _
          exact le_trans (mul_le_mul' hbn hab) (by rw [one_mul])
    have hgeneral : ∀ (t : Finset (Fin r)),
        v (∏ i ∈ t, x i ^ d i - ∏ i ∈ t, y i ^ d i) ≤ c := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        have hdec : x j ^ d j * (∏ i ∈ t, x i ^ d i) - y j ^ d j * (∏ i ∈ t, y i ^ d i) =
            (x j ^ d j - y j ^ d j) * (∏ i ∈ t, x i ^ d i) +
              y j ^ d j * (∏ i ∈ t, x i ^ d i - ∏ i ∈ t, y i ^ d i) := by ring
        rw [hdec]
        refine le_trans (v.map_add _ _) (max_le ?_ ?_)
        · rw [map_mul]
          have h1 : v (∏ i ∈ t, x i ^ d i) ≤ 1 := by
            rw [map_prod]; exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _
          exact le_trans (mul_le_mul' (hpow (x j) (y j) (d j) (hx j) (hy j) (hc j)) h1) (by rw [mul_one])
        · rw [map_mul]
          have h2 : v (y j ^ d j) ≤ 1 := by rw [map_pow]; exact pow_le_one' (hy j) _
          exact le_trans (mul_le_mul' h2 ih) (by rw [one_mul])
    exact hgeneral Finset.univ
  exact le_trans (mul_le_mul' (hP d) hprod) (by rw [one_mul])

/-- Taylor expansion to order 2 in a non-archimedean valuation. -/
private lemma val_taylor_remainder {L : Type} [Field L] (v : Valuation L ZVal) {r : ℕ}
    (hvint : ∀ n : ℤ, v (n : L) ≤ 1)
    {P : MvPolynomial (Fin r) L} (hP : InValRing v P)
    {x h : Fin r → L} (hx : ∀ i, v (x i) ≤ 1)
    {k : ℕ} (hh : ∀ i, v (h i) ≤ zVal (-(k : ℤ))) :
    v (MvPolynomial.eval (x + h) P - MvPolynomial.eval x P -
      ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j P) * h j) ≤ zVal (-(2 * k : ℤ)) := by
  have hh1 : ∀ i, v (h i) ≤ 1 := fun i =>
    le_trans (hh i) (by rw [← zVal_zero, zVal_le_zVal]; omega)
  have hxh1 : ∀ i, v (x i + h i) ≤ 1 := fun i =>
    le_trans (v.map_add _ _) (max_le (hx i) (hh1 i))
  -- Prove for monomials first, then sum over `P.support`!
  have hpow : ∀ (a b : L) (n : ℕ), v a ≤ 1 → v b ≤ zVal (-(k : ℤ)) →
      v ((a + b) ^ n - a ^ n - (n : L) * a ^ (n - 1) * b) ≤ zVal (-(2 * k : ℤ)) := by
    intro a b n ha hb
    have hb1 : v b ≤ 1 := le_trans hb (by rw [← zVal_zero, zVal_le_zVal]; omega)
    induction n with
    | zero => simp
    | succ n ih =>
      rcases n with _ | n
      · simp
      · set m := n + 1
        change v ((a + b) ^ (m + 1) - a ^ (m + 1) - ((m + 1 : ℕ) : L) * a ^ m * b) ≤ _
        have hdec : (a + b) ^ (m + 1) - a ^ (m + 1) - ((m + 1 : ℕ) : L) * a ^ m * b =
            ((a + b) ^ m - a ^ m - (m : L) * a ^ (m - 1) * b) * (a + b) +
              ((m : L) * a ^ (m - 1) * b) * b := by
          have hm : m - 1 + 1 = m := by omega
          have hpowm : a ^ (m - 1) * a = a ^ m := by rw [← pow_succ, hm]
          push_cast
          linear_combination ((m : L) * b) * hpowm
        rw [hdec]
        refine le_trans (v.map_add _ _) (max_le ?_ ?_)
        · rw [map_mul]
          have hab1 : v (a + b) ≤ 1 := le_trans (v.map_add _ _) (max_le ha hb1)
          exact le_trans (mul_le_mul_left' hab1 _) (by simpa using ih)
        · rw [map_mul, map_mul, map_mul]
          have hm1 : v (m : L) ≤ 1 := by simpa using hvint m
          have ha1 : v (a ^ (m - 1)) ≤ 1 := by rw [map_pow]; exact pow_le_one' ha _
          have hma : v (m : L) * v (a ^ (m - 1)) ≤ 1 := mul_le_one' hm1 ha1
          calc v (m : L) * v (a ^ (m - 1)) * v b * v b
              ≤ 1 * v b * v b := mul_le_mul_right' (mul_le_mul_right' hma _) _
            _ = v b * v b := by rw [one_mul]
            _ ≤ zVal (-(k : ℤ)) * zVal (-(k : ℤ)) := mul_le_mul' hb hb
            _ = zVal (-(2 * k : ℤ)) := by rw [zVal_mul]; congr 1; omega
  -- Helper: Taylor bound on product of `P * Q` given Taylor bounds on `P` and `Q`
  have hmul : ∀ {A B : MvPolynomial (Fin r) L}, InValRing v A → InValRing v B →
      v (MvPolynomial.eval (x + h) A - MvPolynomial.eval x A -
        ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j A) * h j) ≤ zVal (-(2 * k : ℤ)) →
      v (MvPolynomial.eval (x + h) B - MvPolynomial.eval x B -
        ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j B) * h j) ≤ zVal (-(2 * k : ℤ)) →
      v (MvPolynomial.eval (x + h) (A * B) - MvPolynomial.eval x (A * B) -
        ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j (A * B)) * h j) ≤
          zVal (-(2 * k : ℤ)) := by
    intro A B hA hB htA htB
    set a0 := MvPolynomial.eval x A
    set b0 := MvPolynomial.eval x B
    set LA := ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j A) * h j
    set LB := ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j B) * h j
    set RA := MvPolynomial.eval (x + h) A - a0 - LA
    set RB := MvPolynomial.eval (x + h) B - b0 - LB
    have hsum_AB : ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j (A * B)) * h j =
        a0 * LB + b0 * LA := by
      simp_rw [MvPolynomial.pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
      rw [Finset.mul_sum, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    have hdec : MvPolynomial.eval (x + h) (A * B) - MvPolynomial.eval x (A * B) -
        ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j (A * B)) * h j =
        RA * MvPolynomial.eval (x + h) B + a0 * RB + LA * (LB + RB) := by
      rw [hsum_AB, map_mul, map_mul]
      have hAeq : MvPolynomial.eval (x + h) A = a0 + LA + RA := by dsimp [RA]; ring
      have hBeq : MvPolynomial.eval (x + h) B = b0 + LB + RB := by dsimp [RB]; ring
      rw [hAeq, hBeq]; ring
    rw [hdec]
    have hLA : v LA ≤ zVal (-(k : ℤ)) := by
      refine val_sum_le v _ _ _ fun j _ => ?_
      rw [map_mul]
      have hdA : v (MvPolynomial.eval x (MvPolynomial.pderiv j A)) ≤ 1 :=
        val_eval_le_one v (inValRing_pderiv v hvint hA j) hx
      exact le_trans (mul_le_mul_right' hdA _) (by simpa using hh j)
    have hLB : v LB ≤ zVal (-(k : ℤ)) := by
      refine val_sum_le v _ _ _ fun j _ => ?_
      rw [map_mul]
      have hdB : v (MvPolynomial.eval x (MvPolynomial.pderiv j B)) ≤ 1 :=
        val_eval_le_one v (inValRing_pderiv v hvint hB j) hx
      exact le_trans (mul_le_mul_right' hdB _) (by simpa using hh j)
    have hRBk : v RB ≤ zVal (-(k : ℤ)) :=
      le_trans htB (by rw [zVal_le_zVal]; omega)
    have h1 : v (RA * MvPolynomial.eval (x + h) B) ≤ zVal (-(2 * k : ℤ)) := by
      rw [map_mul]
      exact le_trans (mul_le_mul_left' (val_eval_le_one v hB hxh1) _) (by simpa using htA)
    have h2 : v (a0 * RB) ≤ zVal (-(2 * k : ℤ)) := by
      rw [map_mul]
      exact le_trans (mul_le_mul_right' (val_eval_le_one v hA hx) _) (by simpa using htB)
    have h3 : v (LA * (LB + RB)) ≤ zVal (-(2 * k : ℤ)) := by
      rw [map_mul]
      calc v LA * v (LB + RB) ≤ zVal (-(k : ℤ)) * zVal (-(k : ℤ)) :=
            mul_le_mul' hLA (le_trans (v.map_add _ _) (max_le hLB hRBk))
        _ = zVal (-(2 * k : ℤ)) := by rw [zVal_mul]; congr 1; omega
    exact le_trans (v.map_add _ _) (max_le (le_trans (v.map_add _ _) (max_le h1 h2)) h3)
  -- Express `P` as finite sum of `C (P.coeff d) * ∏ i ∈ d.support, X i ^ d i`
  have hPeq : P = ∑ d ∈ P.support, MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hPeq]
  have hsum_step : ∀ (s : Finset (Fin r →₀ ℕ)),
      v (MvPolynomial.eval (x + h) (∑ d ∈ s, MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i) -
         MvPolynomial.eval x (∑ d ∈ s, MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i) -
         ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j
           (∑ d ∈ s, MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i)) * h j) ≤
        zVal (-(2 * k : ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd]
      have hterm : v (MvPolynomial.eval (x + h) (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i) -
          MvPolynomial.eval x (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i) -
          ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j
            (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i)) * h j) ≤
          zVal (-(2 * k : ℤ)) := by
        have hC : v (MvPolynomial.eval (x + h) (MvPolynomial.C (P.coeff d)) -
            MvPolynomial.eval x (MvPolynomial.C (P.coeff d)) -
            ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.C (P.coeff d))) * h j) ≤
            zVal (-(2 * k : ℤ)) := by simp
        have hprod : ∀ (t : Finset (Fin r)),
            InValRing v (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin r) L) ^ d i) ∧
            v (MvPolynomial.eval (x + h) (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin r) L) ^ d i) -
               MvPolynomial.eval x (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin r) L) ^ d i) -
               ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j
                 (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin r) L) ^ d i)) * h j) ≤
              zVal (-(2 * k : ℤ)) := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            refine ⟨fun m => by simp [MvPolynomial.coeff_one]; split_ifs <;> simp, by simp⟩
          | @insert i t hi iht =>
            rw [Finset.prod_insert hi]
            have hXpow_ring : InValRing v ((MvPolynomial.X i : MvPolynomial (Fin r) L) ^ d i) := by
              induction (d i) with
              | zero => intro m; simp [MvPolynomial.coeff_one]; split_ifs <;> simp
              | succ n ihn => rw [pow_succ]; exact inValRing_mul v ihn (inValRing_X v i)
            have hXpow_t : v (MvPolynomial.eval (x + h) ((MvPolynomial.X i : MvPolynomial (Fin r) L) ^ d i) -
                MvPolynomial.eval x ((MvPolynomial.X i : MvPolynomial (Fin r) L) ^ d i) -
                ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j
                  ((MvPolynomial.X i : MvPolynomial (Fin r) L) ^ d i)) * h j) ≤
                zVal (-(2 * k : ℤ)) := by
              simp only [map_pow, MvPolynomial.eval_X, Pi.add_apply, MvPolynomial.pderiv_pow,
                MvPolynomial.pderiv_X, Pi.single_apply, map_mul, map_natCast]
              have hsumj : ∑ j : Fin r,
                  ((d i : L) * x i ^ (d i - 1) *
                    MvPolynomial.eval x (if i = j then (1 : MvPolynomial (Fin r) L) else 0)) * h j =
                  (d i : L) * x i ^ (d i - 1) * h i := by
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [Ne.symm hji]
                · intro hi'; exact absurd (Finset.mem_univ i) hi'
              rw [hsumj]
              exact hpow (x i) (h i) (d i) (hx i) (hh i)
            exact ⟨inValRing_mul v hXpow_ring iht.1, hmul hXpow_ring iht.1 hXpow_t iht.2⟩
        exact hmul (inValRing_C v (hP d)) (hprod d.support).1 hC (hprod d.support).2
      have hadd_eq :
          MvPolynomial.eval (x + h) (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i +
            ∑ d' ∈ s, MvPolynomial.C (P.coeff d') * ∏ i ∈ d'.support, MvPolynomial.X i ^ d' i) -
          MvPolynomial.eval x (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i +
            ∑ d' ∈ s, MvPolynomial.C (P.coeff d') * ∏ i ∈ d'.support, MvPolynomial.X i ^ d' i) -
          ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j
            (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i +
            ∑ d' ∈ s, MvPolynomial.C (P.coeff d') * ∏ i ∈ d'.support, MvPolynomial.X i ^ d' i)) * h j =
          (MvPolynomial.eval (x + h) (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i) -
           MvPolynomial.eval x (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i) -
           ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j
             (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i)) * h j) +
          (MvPolynomial.eval (x + h) (∑ d' ∈ s, MvPolynomial.C (P.coeff d') * ∏ i ∈ d'.support, MvPolynomial.X i ^ d' i) -
           MvPolynomial.eval x (∑ d' ∈ s, MvPolynomial.C (P.coeff d') * ∏ i ∈ d'.support, MvPolynomial.X i ^ d' i) -
           ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j
             (∑ d' ∈ s, MvPolynomial.C (P.coeff d') * ∏ i ∈ d'.support, MvPolynomial.X i ^ d' i)) * h j) := by
        simp only [map_add, add_mul, Finset.sum_add_distrib]
        ring
      rw [hadd_eq]
      exact le_trans (v.map_add _ _) (max_le hterm ih)
  exact hsum_step P.support

/-- **Universal No-Torsion Theorem**: If `G` has coefficients in `V`, `x ∈ V^r`,
`G(x) ≡ x (mod π^{e+1})`, `J_G(x) ≡ E (mod π^{e+1})` with `E^2 ≡ E (mod π^{e+1})`,
and `G(x) ≠ x`, then `G^[N](x) ≠ x` for ALL `N > 0`. -/
private lemma universal_no_torsion {L : Type} [Field L] (v : Valuation L ZVal)
    {p : ℕ} (hp : Nat.Prime p) {e : ℕ} (he : 1 ≤ e)
    (hvp : v (p : L) = zVal (-(e : ℤ))) (hvint : ∀ n : ℤ, v (n : L) ≤ 1)
    {r : ℕ} {x : Fin r → L} (hx : ∀ i, v (x i) ≤ 1)
    {E : Matrix (Fin r) (Fin r) L} (hE : ∀ i j, v (E i j) ≤ 1)
    (hE_idem : ∀ i j, v ((E * E) i j - E i j) ≤ zVal (-((e + 1 : ℕ) : ℤ)))
    (N : ℕ) :
    0 < N →
    ∀ (G : Fin r → MvPolynomial (Fin r) L),
      (∀ i, InValRing v (G i)) →
      (∀ i, v (evalG G x i - x i) ≤ zVal (-((e + 1 : ℕ) : ℤ))) →
      (∀ i j, v (jacG G x i j - E i j) ≤ zVal (-((e + 1 : ℕ) : ℤ))) →
      evalG G x ≠ x →
      (evalG G)^[N] x ≠ x := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hNpos G hG hGx hJ hGne
    -- Find exact minimum valuation `k ≥ e + 1` of `c₀ = G(x) - x`
    let c₀ : Fin r → L := fun i => evalG G x i - x i
    have hc₀_ne : ∃ i : Fin r, c₀ i ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hGne (funext fun i => sub_eq_zero.mp (hall i))
    have hmax_ex : ∃ i₀ : Fin r, c₀ i₀ ≠ 0 ∧ ∀ i : Fin r, v (c₀ i) ≤ v (c₀ i₀) := by
      rcases hc₀_ne with ⟨i₁, hi₁⟩
      have hne_univ : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i₁, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => v (c₀ i)) hne_univ
      refine ⟨i₀, ?_, fun i => hi₀ i (Finset.mem_univ i)⟩
      intro h0
      have h1 := hi₀ i₁ (Finset.mem_univ i₁)
      rw [h0, map_zero] at h1
      exact hi₁ ((v.zero_iff).mp (le_antisymm h1 (WithZero.zero_le _)))
    obtain ⟨i₀, hi₀_ne, hi₀_max⟩ := hmax_ex
    have hv_ne : v (c₀ i₀) ≠ 0 := (v.ne_zero_iff).mpr hi₀_ne
    obtain ⟨z₀, hz₀⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
    have hz₀_le : Multiplicative.toAdd z₀ ≤ -((e + 1 : ℕ) : ℤ) := by
      have h := hGx i₀
      rw [← hz₀] at h
      exact (zVal_le_zVal (a := Multiplicative.toAdd z₀) (b := -((e + 1 : ℕ) : ℤ))).mp (by simpa [zVal] using h)
    let k : ℕ := (-Multiplicative.toAdd z₀).toNat
    have hk_eq : -((k : ℕ) : ℤ) = Multiplicative.toAdd z₀ := by omega
    have hk_ge : e + 1 ≤ k := by omega
    have hvi₀ : v (c₀ i₀) = zVal (-(k : ℤ)) := by
      rw [← hz₀, hk_eq]; simp [zVal]
    have hc₀_le : ∀ i, v (c₀ i) ≤ zVal (-(k : ℤ)) := fun i => by
      rw [← hvi₀]; exact hi₀_max i
    -- Prove `h_j := (evalG G)^[j] x - x` satisfies `h_j ∈ π^k` and `h_j ≡ c₀ + (j-1) E c₀ (mod π^{k+e+1})`
    have hiter_approx : ∀ j : ℕ, 1 ≤ j →
        (∀ i, v ((evalG G)^[j] x i - x i) ≤ zVal (-(k : ℤ))) ∧
        (∀ i, v ((evalG G)^[j] x i - x i - (c₀ i + ((j - 1 : ℕ) : L) * (E.mulVec c₀) i)) ≤
          zVal (-((k + e + 1 : ℕ) : ℤ))) := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ihj =>
        rcases j with _ | j
        · refine ⟨hc₀_le, fun i => by simp [c₀]⟩
        · obtain ⟨hh_le, hh_ap⟩ := ihj (by omega)
          set h : Fin r → L := fun i => (evalG G)^[j + 1] x i - x i
          have hxh : (evalG G)^[j + 1] x = x + h := funext fun i => by dsimp [h]; ring
          have hstep : ∀ i, v (evalG G (x + h) i - x i - (c₀ i + (E.mulVec h) i)) ≤
              zVal (-((k + e + 1 : ℕ) : ℤ)) := by
            intro i
            have hdec : evalG G (x + h) i - x i - (c₀ i + (E.mulVec h) i) =
                (MvPolynomial.eval (x + h) (G i) - MvPolynomial.eval x (G i) -
                  ∑ l : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv l (G i)) * h l) +
                ∑ l : Fin r, (jacG G x i l - E i l) * h l := by
              simp only [evalG, c₀, jacG, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
              ring
            rw [hdec]
            refine le_trans (v.map_add _ _) (max_le ?_ ?_)
            · refine le_trans (val_taylor_remainder v hvint (hG i) hx hh_le) ?_
              rw [zVal_le_zVal]; omega
            · refine val_sum_le v _ _ _ fun l _ => ?_
              rw [map_mul]
              calc v (jacG G x i l - E i l) * v (h l)
                  ≤ zVal (-((e + 1 : ℕ) : ℤ)) * zVal (-(k : ℤ)) := mul_le_mul' (hJ i l) (hh_le l)
                _ = zVal (-((k + e + 1 : ℕ) : ℤ)) := by rw [zVal_mul]; congr 1; omega
          have hE_h : ∀ i, v ((E.mulVec h) i - ((j + 1 : ℕ) : L) * (E.mulVec c₀) i) ≤
              zVal (-((k + e + 1 : ℕ) : ℤ)) := by
            intro i
            have hdec : (E.mulVec h) i - ((j + 1 : ℕ) : L) * (E.mulVec c₀) i =
                (∑ l : Fin r, E i l * (h l - (c₀ l + (j : L) * (E.mulVec c₀) l))) +
                (j : L) * (∑ l : Fin r, ((E * E) i l - E i l) * c₀ l) := by
              have hj1 : ((j + 1 : ℕ) : L) = (j : L) + 1 := by push_cast; rfl
              rw [hj1]
              simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_sub, mul_add,
                sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
                Finset.sum_mul, one_mul]
              have hswap : ∑ x_1 : Fin r, ∑ x_2 : Fin r, E i x_1 * ((j : L) * (E x_1 x_2 * c₀ x_2)) =
                  ∑ x_2 : Fin r, ∑ x_1 : Fin r, (j : L) * (E i x_1 * E x_1 x_2 * c₀ x_2) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x_2 _ => Finset.sum_congr rfl fun x_1 _ => by ring
              rw [hswap]
              ring
            rw [hdec]
            refine le_trans (v.map_add _ _) (max_le ?_ ?_)
            · refine val_sum_le v _ _ _ fun l _ => ?_
              rw [map_mul]
              exact le_trans (mul_le_mul_right' (hE i l) _) (by simpa using hh_ap l)
            · rw [map_mul]
              refine le_trans (mul_le_mul_right' (by simpa using hvint j) _) (by
                rw [one_mul]
                refine val_sum_le v _ _ _ fun l _ => ?_
                rw [map_mul]
                calc v ((E * E) i l - E i l) * v (c₀ l)
                    ≤ zVal (-((e + 1 : ℕ) : ℤ)) * zVal (-(k : ℤ)) := mul_le_mul' (hE_idem i l) (hc₀_le l)
                  _ = zVal (-((k + e + 1 : ℕ) : ℤ)) := by rw [zVal_mul]; congr 1; omega)
          have hcomb : ∀ i, v ((evalG G)^[j + 2] x i - x i - (c₀ i + ((j + 1 : ℕ) : L) * (E.mulVec c₀) i)) ≤
              zVal (-((k + e + 1 : ℕ) : ℤ)) := fun i => by
            rw [Function.iterate_succ_apply', hxh]
            have hdec : evalG G (x + h) i - x i - (c₀ i + ((j + 1 : ℕ) : L) * (E.mulVec c₀) i) =
                (evalG G (x + h) i - x i - (c₀ i + (E.mulVec h) i)) +
                ((E.mulVec h) i - ((j + 1 : ℕ) : L) * (E.mulVec c₀) i) := by ring
            rw [hdec]
            exact le_trans (v.map_add _ _) (max_le (hstep i) (hE_h i))
          refine ⟨fun i => ?_, hcomb⟩
          have hdec : (evalG G)^[j + 2] x i - x i =
              ((evalG G)^[j + 2] x i - x i - (c₀ i + ((j + 1 : ℕ) : L) * (E.mulVec c₀) i)) +
              (c₀ i + ((j + 1 : ℕ) : L) * (E.mulVec c₀) i) := by ring
          rw [hdec]
          refine le_trans (v.map_add _ _) (max_le (le_trans (hcomb i) (by rw [zVal_le_zVal]; omega)) ?_)
          refine le_trans (v.map_add _ _) (max_le (hc₀_le i) ?_)
          rw [map_mul]
          refine le_trans (mul_le_mul_right' (by simpa using hvint (j + 1 : ℕ)) _) (by
            rw [one_mul]
            simp only [Matrix.mulVec, dotProduct]
            refine val_sum_le v _ _ _ fun l _ => ?_
            rw [map_mul]
            exact le_trans (mul_le_mul' (hE i l) (hc₀_le l)) (by rw [one_mul]))
    -- Auxiliary: for any `m ≥ 1`, `v (E.mulVec h_m - m • E.mulVec c₀) ≤ π^{k + e + 1}`
    have hE_hm : ∀ (m : ℕ), 1 ≤ m → ∀ i,
        v ((E.mulVec (fun l => (evalG G)^[m] x l - x l)) i - (m : L) * (E.mulVec c₀) i) ≤
          zVal (-((k + e + 1 : ℕ) : ℤ)) := by
      intro m hm i
      obtain ⟨_, hap⟩ := hiter_approx m hm
      have hdec : (E.mulVec (fun l => (evalG G)^[m] x l - x l)) i - (m : L) * (E.mulVec c₀) i =
          (∑ l : Fin r, E i l * ((evalG G)^[m] x l - x l - (c₀ l + ((m - 1 : ℕ) : L) * (E.mulVec c₀) l))) +
          ((m - 1 : ℕ) : L) * (∑ l : Fin r, ((E * E) i l - E i l) * c₀ l) := by
        have hm1 : (m : L) = ((m - 1 : ℕ) : L) + 1 := by
          have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
          conv_lhs => rw [this]
          push_cast; rfl
        rw [hm1]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_sub, mul_add, sub_mul, add_mul,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, one_mul]
        have hswap : ∑ x_1 : Fin r, ∑ x_2 : Fin r, E i x_1 * (((m - 1 : ℕ) : L) * (E x_1 x_2 * c₀ x_2)) =
            ∑ x_2 : Fin r, ∑ x_1 : Fin r, ((m - 1 : ℕ) : L) * (E i x_1 * E x_1 x_2 * c₀ x_2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x_2 _ => Finset.sum_congr rfl fun x_1 _ => by ring
        rw [hswap]
        ring
      rw [hdec]
      refine le_trans (v.map_add _ _) (max_le ?_ ?_)
      · refine val_sum_le v _ _ _ fun l _ => ?_
        rw [map_mul]
        exact le_trans (mul_le_mul' (hE i l) (hap l)) (by rw [one_mul])
      · rw [map_mul]
        refine le_trans (mul_le_mul_right' (by simpa using hvint (m - 1 : ℕ)) _) (by
          rw [one_mul]
          refine val_sum_le v _ _ _ fun l _ => ?_
          rw [map_mul]
          calc v ((E * E) i l - E i l) * v (c₀ l)
              ≤ zVal (-((e + 1 : ℕ) : ℤ)) * zVal (-(k : ℤ)) := mul_le_mul' (hE_idem i l) (hc₀_le l)
            _ = zVal (-((k + e + 1 : ℕ) : ℤ)) := by rw [zVal_mul]; congr 1; omega)
    -- Helper: if `v (m : L) ≥ zVal (-e)` (true for `p ∤ m` AND for `m = p`!), then `(evalG G)^[m] x ≠ x`!
    have hnonzero_of_val_ge : ∀ (m : ℕ), 1 ≤ m → zVal (-(e : ℤ)) ≤ v (m : L) →
        (evalG G)^[m] x ≠ x := by
      intro m hm hvm heq
      have hhm0 : ∀ i, (evalG G)^[m] x i - x i = 0 := fun i => by rw [heq, sub_self]
      by_cases hEc : ∀ i, v ((E.mulVec c₀) i) ≤ zVal (-((k + 1 : ℕ) : ℤ))
      · have hap := (hiter_approx m hm).2 i₀
        rw [hhm0 i₀, zero_sub, v.map_neg] at hap
        have h1 : v (c₀ i₀) ≤ zVal (-((k + 1 : ℕ) : ℤ)) := by
          have hdec : c₀ i₀ = (c₀ i₀ + ((m - 1 : ℕ) : L) * (E.mulVec c₀) i₀) -
              ((m - 1 : ℕ) : L) * (E.mulVec c₀) i₀ := by ring
          rw [hdec]
          refine le_trans (v.map_sub _ _) (max_le (le_trans hap (by rw [zVal_le_zVal]; omega)) ?_)
          rw [map_mul]
          exact le_trans (mul_le_mul' (by simpa using hvint (m - 1 : ℕ)) (hEc i₀)) (by rw [one_mul])
        rw [hvi₀, zVal_le_zVal] at h1
        omega
      · push_neg at hEc
        rcases hEc with ⟨i₁, hi₁⟩
        have hE_le : v ((E.mulVec c₀) i₁) ≤ zVal (-(k : ℤ)) := by
          simp only [Matrix.mulVec, dotProduct]
          refine val_sum_le v _ _ _ fun l _ => ?_
          rw [map_mul]
          exact le_trans (mul_le_mul' (hE i₁ l) (hc₀_le l)) (by rw [one_mul])
        have hE_eq : v ((E.mulVec c₀) i₁) = zVal (-(k : ℤ)) := by
          have hne : v ((E.mulVec c₀) i₁) ≠ 0 := ne_of_gt (lt_of_le_of_lt (WithZero.zero_le _) hi₁)
          obtain ⟨z₁, hz₁⟩ := WithZero.ne_zero_iff_exists.mp hne
          rw [← hz₁] at hi₁ hE_le ⊢
          have hlt : -((k + 1 : ℕ) : ℤ) < Multiplicative.toAdd z₁ :=
            (zVal_lt_zVal (a := -((k + 1 : ℕ) : ℤ)) (b := Multiplicative.toAdd z₁)).mp (by simpa [zVal] using hi₁)
          have hle : Multiplicative.toAdd z₁ ≤ -(k : ℤ) :=
            (zVal_le_zVal (a := Multiplicative.toAdd z₁) (b := -(k : ℤ))).mp (by simpa [zVal] using hE_le)
          have heqz : Multiplicative.toAdd z₁ = -(k : ℤ) := by omega
          rw [← heqz]; simp [zVal]
        have hEm := hE_hm m hm i₁
        have hzero : E.mulVec (fun l => (evalG G)^[m] x l - x l) i₁ = 0 := by
          simp [Matrix.mulVec, dotProduct, hhm0]
        rw [hzero, zero_sub, v.map_neg, map_mul, hE_eq] at hEm
        have hge : zVal (-((k + e : ℕ) : ℤ)) ≤ v (m : L) * zVal (-(k : ℤ)) := by
          calc zVal (-((k + e : ℕ) : ℤ)) = zVal (-(e : ℤ)) * zVal (-(k : ℤ)) := by
                rw [zVal_mul]; congr 1; omega
            _ ≤ v (m : L) * zVal (-(k : ℤ)) := mul_le_mul_right' hvm _
        have hcontr := le_trans hge hEm
        rw [zVal_le_zVal] at hcontr
        omega
    by_cases hpN : p ∣ N
    · rcases hpN with ⟨N', rfl⟩
      have hN'pos : 0 < N' := by
        rcases Nat.eq_zero_or_pos N' with rfl | hpos
        · simp at hNpos
        · exact hpos
      have hN'lt : N' < p * N' := lt_mul_of_one_lt_left hN'pos hp.one_lt
      have hp_ge1 : 1 ≤ p := hp.one_le
      have hGp_ne : evalG (iterG G p) x ≠ x := by
        rw [evalG_iterG]
        exact hnonzero_of_val_ge p hp_ge1 (by rw [hvp])
      have hGp_x : ∀ i, v (evalG (iterG G p) x i - x i) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := fun i => by
        rw [evalG_iterG]
        exact le_trans ((hiter_approx p hp_ge1).1 i) (by rw [zVal_le_zVal]; omega)
      -- Show `jacG (iterG G p) x ≡ E (mod π^{e+1})`
      have hJ_iter : ∀ m : ℕ, 1 ≤ m →
          ∀ i j, v (jacG (iterG G m) x i j - E i j) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          rcases m with _ | m
          · intro i j
            have : iterG G 1 = G := by
              ext l d; simp [iterG, compG]
            rw [this]; exact hJ i j
          · intro i j
            have hstepJ : jacG (iterG G (m + 2)) x =
                jacG G ((evalG G)^[m + 1] x) * jacG (iterG G (m + 1)) x := by
              change jacG (compG G (iterG G (m + 1))) x = _
              rw [jacG_compG, evalG_iterG]
            rw [hstepJ]
            have hJ1 : ∀ a b, v (jacG G ((evalG G)^[m + 1] x) a b - E a b) ≤
                zVal (-((e + 1 : ℕ) : ℤ)) := fun a b => by
              have hdec : jacG G ((evalG G)^[m + 1] x) a b - E a b =
                  (jacG G ((evalG G)^[m + 1] x) a b - jacG G x a b) + (jacG G x a b - E a b) := by ring
              rw [hdec]
              refine le_trans (v.map_add _ _) (max_le ?_ (hJ a b))
              have hfx_le : ∀ l, v ((evalG G)^[m + 1] x l) ≤ 1 := fun l => by
                have hdec2 : (evalG G)^[m + 1] x l = ((evalG G)^[m + 1] x l - x l) + x l := by ring
                rw [hdec2]
                exact le_trans (v.map_add _ _)
                  (max_le (le_trans ((hiter_approx (m + 1) (by omega)).1 l)
                    (by rw [← zVal_zero, zVal_le_zVal]; omega)) (hx l))
              exact val_eval_sub_le v (inValRing_pderiv v hvint (hG a) b) hfx_le hx
                (fun l => le_trans ((hiter_approx (m + 1) (by omega)).1 l) (by rw [zVal_le_zVal]; omega))
            have hJ2 := ihm (by omega)
            have hJ2_le : ∀ a b, v (jacG (iterG G (m + 1)) x a b) ≤ 1 := fun a b => by
              have hdec : jacG (iterG G (m + 1)) x a b =
                  (jacG (iterG G (m + 1)) x a b - E a b) + E a b := by ring
              rw [hdec]
              exact le_trans (v.map_add _ _)
                (max_le (le_trans (hJ2 a b) (by rw [← zVal_zero, zVal_le_zVal]; omega)) (hE a b))
            have hdec : (jacG G ((evalG G)^[m + 1] x) * jacG (iterG G (m + 1)) x) i j - E i j =
                (∑ l : Fin r, (jacG G ((evalG G)^[m + 1] x) i l - E i l) * jacG (iterG G (m + 1)) x l j) +
                (∑ l : Fin r, E i l * (jacG (iterG G (m + 1)) x l j - E l j)) +
                ((E * E) i j - E i j) := by
              simp only [Matrix.mul_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
            rw [hdec]
            refine le_trans (v.map_add _ _) (max_le (le_trans (v.map_add _ _) (max_le ?_ ?_)) (hE_idem i j))
            · refine val_sum_le v _ _ _ fun l _ => ?_
              rw [map_mul]
              exact le_trans (mul_le_mul_left' (hJ2_le l j) _) (by simpa using hJ1 i l)
            · refine val_sum_le v _ _ _ fun l _ => ?_
              rw [map_mul]
              exact le_trans (mul_le_mul_right' (hE i l) _) (by simpa using hJ2 l j)
      have hres := ih N' hN'lt hN'pos (iterG G p) (inValRing_iterG v hG p) hGp_x (hJ_iter p hp_ge1) hGp_ne
      rwa [show evalG (iterG G p) = (evalG G)^[p] from funext (evalG_iterG G p),
        ← Function.iterate_mul] at hres
    · exact hnonzero_of_val_ge N (by omega)
        (by rw [val_natCast_eq_one_of_not_dvd v hp he hvp hvint hpN, ← zVal_zero, zVal_le_zVal]; omega)

/-! ### Module 2: Bounded Period Reduction using Finite Congruence Ring -/

private lemma periodic_implies_fixed_at_bound {L : Type} [Field L] (v : Valuation L ZVal)
    {p : ℕ} (hp : Nat.Prime p) {e : ℕ} (he : 1 ≤ e)
    (hvp : v (p : L) = zVal (-(e : ℤ))) (hvint : ∀ n : ℤ, v (n : L) ≤ 1)
    {C : ℕ} (hC : ∃ (R₀ : Type) (_ : CommRing R₀) (_ : Fintype R₀) (q : v.integer →+* R₀),
      Fintype.card R₀ ≤ C ∧
      ∀ a : v.integer, q a = 0 ↔ v a.1 ≤ zVal (-((e + 1 : ℕ) : ℤ)))
    {r : ℕ} {F : Fin r → MvPolynomial (Fin r) L} (hF : ∀ i, InValRing v (F i))
    {x : Fin r → L} (hx : ∀ i, v (x i) ≤ 1)
    {N : ℕ} (hN : 0 < N) (hper : (evalG F)^[N] x = x) :
    (evalG F)^[(C ^ r).factorial * (C ^ (r * r)).factorial] x = x := by
  rcases hC with ⟨R₀, _, _, q, hcard, hq_ker⟩
  have hq_eq : ∀ a b : v.integer, q a = q b ↔ v (a.1 - b.1) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := fun a b => by
    rw [← sub_eq_zero, ← map_sub, hq_ker]; rfl
  have hfx_mem : ∀ n i, v ((evalG F)^[n] x i) ≤ 1 := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact val_eval_le_one v (hF i) ih
  -- Step 1: Find `1 ≤ r₀ ≤ C ^ r` with `F^[r₀] x ≡ x (mod π^{e+1})`
  let orb : Fin (C ^ r + 1) → (Fin r → R₀) :=
    fun t i => q ⟨(evalG F)^[t.1] x i, hfx_mem t.1 i⟩
  have hcard_vec : Fintype.card (Fin r → R₀) < Fintype.card (Fin (C ^ r + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hcard r) (Nat.lt_succ_self _)
  obtain ⟨t₁, t₂, htne, hteq⟩ := Fintype.exists_ne_map_eq_of_card_lt orb hcard_vec
  have hlt_or : t₁.1 < t₂.1 ∨ t₂.1 < t₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne htne)
  obtain ⟨i₁, i₂, hi_lt, hi_le, hi_eq⟩ :
      ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ i₂ ≤ C ^ r ∧
        ∀ l, v ((evalG F)^[i₁] x l - (evalG F)^[i₂] x l) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := by
    rcases hlt_or with h | h
    · exact ⟨t₁.1, t₂.1, h, Nat.lt_succ_iff.mp t₂.2, fun l => (hq_eq _ _).mp (congrFun hteq l)⟩
    · exact ⟨t₂.1, t₁.1, h, Nat.lt_succ_iff.mp t₁.2, fun l => (hq_eq _ _).mp (congrFun hteq.symm l)⟩
  let r₀ := i₂ - i₁
  have hr₀_pos : 1 ≤ r₀ := by omega
  have hr₀_le : r₀ ≤ C ^ r := by omega
  have hFr₀_x : ∀ l, v ((evalG F)^[r₀] x l - x l) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := by
    -- Shift both `F^[i₁] x` and `F^[i₂] x` forward by `i₁ * N - i₁`!
    let shift := i₁ * N - i₁
    have hsh : i₁ + shift = i₁ * N := by
      have : i₁ ≤ i₁ * N := Nat.le_mul_of_pos_right i₁ hN
      omega
    have hmy_mem : ∀ (m : ℕ) (y : Fin r → L), (∀ a, v (y a) ≤ 1) → ∀ a, v ((evalG F)^[m] y a) ≤ 1 := by
      intro m
      induction m with
      | zero => intro y hy; exact hy
      | succ m ih =>
        intro y hy a
        rw [Function.iterate_succ_apply']
        exact val_eval_le_one v (hF a) (ih y hy)
    have hshift_congr : ∀ m : ℕ, ∀ y₁ y₂ : Fin r → L,
        (∀ l, v (y₁ l) ≤ 1) → (∀ l, v (y₂ l) ≤ 1) →
        (∀ l, v (y₁ l - y₂ l) ≤ zVal (-((e + 1 : ℕ) : ℤ))) →
        ∀ l, v ((evalG F)^[m] y₁ l - (evalG F)^[m] y₂ l) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := by
      intro m
      induction m with
      | zero => intro _ _ _ _ h l; exact h l
      | succ m ihm =>
        intro y₁ y₂ hy₁ hy₂ h12 l
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact val_eval_sub_le v (hF l) (hmy_mem m y₁ hy₁) (hmy_mem m y₂ hy₂) (ihm y₁ y₂ hy₁ hy₂ h12)
    have h1 := hshift_congr shift ((evalG F)^[i₁] x) ((evalG F)^[i₂] x)
      (hfx_mem i₁) (hfx_mem i₂) hi_eq
    have hfN_k : ∀ k : ℕ, (evalG F)^[k * N] x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
    intro l
    have hl := h1 l
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show shift + i₁ = i₁ * N by omega,
      show shift + i₂ = r₀ + i₁ * N by omega,
      Function.iterate_add_apply, hfN_k i₁] at hl
    rwa [← v.map_neg, neg_sub] at hl
  -- Step 2: Find `1 ≤ s ≤ C ^ (r * r)` so `A₀ ^ s` is idempotent mod `π^{e+1}`
  let G₀ := iterG F r₀
  have hG₀ : ∀ i, InValRing v (G₀ i) := inValRing_iterG v hF r₀
  have hJ₀_le : ∀ i j, v (jacG G₀ x i j) ≤ 1 := fun i j =>
    val_eval_le_one v (inValRing_pderiv v hvint (hG₀ i) j) hx
  let A₀ : Matrix (Fin r) (Fin r) R₀ := fun i j => q ⟨jacG G₀ x i j, hJ₀_le i j⟩
  have hcard_mat : Fintype.card (Matrix (Fin r) (Fin r) R₀) < Fintype.card (Fin (C ^ (r * r) + 1)) := by
    simp only [Matrix, Fintype.card_fun, Fintype.card_fin]
    have h1 : (Fintype.card R₀ ^ r) ^ r = Fintype.card R₀ ^ (r * r) := (pow_mul _ r r).symm
    rw [h1]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hcard (r * r)) (Nat.lt_succ_self _)
  obtain ⟨u₁, u₂, hune, hueq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun u : Fin (C ^ (r * r) + 1) => A₀ ^ (u.1 + 1)) hcard_mat
  obtain ⟨a, b, ha_pos, hab_lt, hb_le, hab_eq⟩ :
      ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ C ^ (r * r) + 1 ∧ A₀ ^ a = A₀ ^ b := by
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hune) with h | h
    · exact ⟨u₁.1 + 1, u₂.1 + 1, by omega, by omega, by omega, hueq⟩
    · exact ⟨u₂.1 + 1, u₁.1 + 1, by omega, by omega, by omega, hueq.symm⟩
  let d := b - a
  have hd_pos : 1 ≤ d := by omega
  let s := ((a + d - 1) / d) * d
  have hs_ge_a : a ≤ s := by
    have hdiv := Nat.div_add_mod (a + d - 1) d
    rw [Nat.mul_comm] at hdiv
    have hmod : (a + d - 1) % d < d := Nat.mod_lt _ (by omega)
    dsimp [s]; omega
  have hs_le : s ≤ C ^ (r * r) := by
    have h1 : (a + d - 1) / d * d ≤ a + d - 1 := Nat.div_mul_le_self (a + d - 1) d
    have h2 : a + d - 1 ≤ C ^ (r * r) := by dsimp [d]; omega
    exact le_trans h1 h2
  have hs_pos : 1 ≤ s := by omega
  have hs_dvd : d ∣ s := dvd_mul_left d _
  have hA₀_per : ∀ m : ℕ, a ≤ m → A₀ ^ (m + d) = A₀ ^ m := by
    intro m hm
    obtain ⟨t, rfl⟩ : ∃ t, m = a + t := ⟨m - a, by omega⟩
    have hd_eq : d = b - a := rfl
    rw [show a + t + d = b + t by omega, pow_add, ← hab_eq, ← pow_add]
  have hA₀_idem : A₀ ^ (s + s) = A₀ ^ s := by
    rcases hs_dvd with ⟨t, ht⟩
    have : ∀ k : ℕ, A₀ ^ (s + k * d) = A₀ ^ s := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Nat.succ_mul, ← add_assoc, hA₀_per (s + k * d) (by omega), ihk]
    rw [show s + s = s + t * d by rw [ht, mul_comm]]
    exact this t
  -- Lift `E := (jacG G₀ x) ^ s`
  let E : Matrix (Fin r) (Fin r) L := (jacG G₀ x) ^ s
  have hpow_le : ∀ m : ℕ, ∀ i j, v (((jacG G₀ x) ^ m) i j) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      refine val_sum_le v _ _ 1 fun l _ => ?_
      rw [map_mul]
      exact mul_le_one' (ih i l) (hJ₀_le l j)
  have hpow_map : ∀ m : ℕ, ∀ i j, q ⟨((jacG G₀ x) ^ m) i j, hpow_le m i j⟩ = (A₀ ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs
      · exact map_one q
      · exact map_zero q
    | succ m ih =>
      intro i j
      have hsub : (⟨((jacG G₀ x) ^ (m + 1)) i j, hpow_le (m + 1) i j⟩ : v.integer) =
          ∑ l : Fin r, ⟨((jacG G₀ x) ^ m) i l, hpow_le m i l⟩ * ⟨jacG G₀ x l j, hJ₀_le l j⟩ :=
        Subtype.ext (by
          change ((jacG G₀ x) ^ (m + 1)) i j =
            v.integer.subtype (∑ l : Fin r, ⟨((jacG G₀ x) ^ m) i l, hpow_le m i l⟩ *
              ⟨jacG G₀ x l j, hJ₀_le l j⟩)
          rw [pow_succ, Matrix.mul_apply, map_sum]
          rfl)
      rw [hsub, map_sum, pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => by rw [map_mul, ih i l]
  have hE_le : ∀ i j, v (E i j) ≤ 1 := hpow_le s
  have hE_idem : ∀ i j, v ((E * E) i j - E i j) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := fun i j => by
    have hEE : E * E = (jacG G₀ x) ^ (s + s) := by dsimp [E]; rw [pow_add]
    have hqeq : q ⟨(E * E) i j, by rw [hEE]; exact hpow_le (s + s) i j⟩ = q ⟨E i j, hE_le i j⟩ := by
      have h1 := hpow_map (s + s) i j
      have h2 := hpow_map s i j
      have h3 : (A₀ ^ (s + s)) i j = (A₀ ^ s) i j := congrFun (congrFun hA₀_idem i) j
      simpa [hEE, E, h3] using h1.trans (h3.trans h2.symm)
    exact (hq_eq _ _).mp hqeq
  -- Set `G := iterG G₀ s` (note `evalG G = (evalG F)^[r₀ * s]`)
  let G := iterG G₀ s
  have hG : ∀ i, InValRing v (G i) := inValRing_iterG v hG₀ s
  have hGx_iter : ∀ m : ℕ, ∀ i, v ((evalG G₀)^[m] x i - x i) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [Function.iterate_succ_apply']
      have hdec : evalG G₀ ((evalG G₀)^[m] x) i - x i =
          (evalG G₀ ((evalG G₀)^[m] x) i - evalG G₀ x i) + (evalG G₀ x i - x i) := by ring
      rw [hdec]
      refine le_trans (v.map_add _ _) (max_le ?_ ?_)
      · have hle : ∀ l, v ((evalG G₀)^[m] x l) ≤ 1 := fun l => by
          rw [show (evalG G₀)^[m] x l = ((evalG G₀)^[m] x l - x l) + x l by ring]
          exact le_trans (v.map_add _ _)
            (max_le (le_trans (ih l) (by rw [← zVal_zero, zVal_le_zVal]; omega)) (hx l))
        exact val_eval_sub_le v (hG₀ i) hle hx ih
      · rw [evalG_iterG]; exact hFr₀_x i
  have hGx : ∀ i, v (evalG G x i - x i) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := fun i => by
    rw [evalG_iterG]; exact hGx_iter s i
  have hJG : ∀ i j, v (jacG G x i j - E i j) ≤ zVal (-((e + 1 : ℕ) : ℤ)) := by
    -- Show by induction on `m` that `jacG (iterG G₀ m) x ≡ (jacG G₀ x)^m (mod π^{e+1})`
    have hind : ∀ m : ℕ, ∀ i j, v (jacG (iterG G₀ m) x i j - ((jacG G₀ x) ^ m) i j) ≤
        zVal (-((e + 1 : ℕ) : ℤ)) := by
      intro m
      induction m with
      | zero =>
        intro i j
        simp only [iterG, jacG, MvPolynomial.pderiv_X, Pi.single_apply, pow_zero, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      | succ m ih =>
        intro i j
        change v (jacG (compG G₀ (iterG G₀ m)) x i j - ((jacG G₀ x) ^ (m + 1)) i j) ≤ _
        rw [jacG_compG, evalG_iterG, pow_succ']
        have hJ_m_le : ∀ a b, v (jacG (iterG G₀ m) x a b) ≤ 1 := fun a b =>
          val_eval_le_one v (inValRing_pderiv v hvint (inValRing_iterG v hG₀ m a) b) hx
        have hdiff_G₀ : ∀ a b, v (jacG G₀ ((evalG G₀)^[m] x) a b - jacG G₀ x a b) ≤
            zVal (-((e + 1 : ℕ) : ℤ)) := fun a b => by
          have hle : ∀ l, v ((evalG G₀)^[m] x l) ≤ 1 := fun l => by
            rw [show (evalG G₀)^[m] x l = ((evalG G₀)^[m] x l - x l) + x l by ring]
            exact le_trans (v.map_add _ _)
              (max_le (le_trans (hGx_iter m l) (by rw [← zVal_zero, zVal_le_zVal]; omega)) (hx l))
          exact val_eval_sub_le v (inValRing_pderiv v hvint (hG₀ a) b) hle hx (hGx_iter m)
        have hdec : (jacG G₀ ((evalG G₀)^[m] x) * jacG (iterG G₀ m) x) i j -
            (jacG G₀ x * (jacG G₀ x) ^ m) i j =
            (∑ l : Fin r, (jacG G₀ ((evalG G₀)^[m] x) i l - jacG G₀ x i l) * jacG (iterG G₀ m) x l j) +
            (∑ l : Fin r, jacG G₀ x i l * (jacG (iterG G₀ m) x l j - ((jacG G₀ x) ^ m) l j)) := by
          simp only [Matrix.mul_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
        rw [hdec]
        refine le_trans (v.map_add _ _) (max_le ?_ ?_)
        · refine val_sum_le v _ _ _ fun l _ => ?_
          rw [map_mul]
          exact le_trans (mul_le_mul_left' (hJ_m_le l j) _) (by simpa using hdiff_G₀ i l)
        · refine val_sum_le v _ _ _ fun l _ => ?_
          rw [map_mul]
          exact le_trans (mul_le_mul_right' (hJ₀_le i l) _) (by simpa using ih l j)
    exact hind s
  -- Apply Universal No-Torsion Theorem: since `G^[N] x = x`, we must have `G x = x`!
  have hG_iter_eq : ∀ t : ℕ, (evalG G)^[t] x = (evalG F)^[r₀ * s * t] x := by
    intro t
    have hG1 : evalG G = (evalG F)^[r₀ * s] := by
      ext y i
      rw [evalG_iterG, show evalG G₀ = (evalG F)^[r₀] from funext (evalG_iterG F r₀),
        ← Function.iterate_mul]
    rw [hG1, ← Function.iterate_mul]
  have hGN : (evalG G)^[N] x = x := by
    rw [hG_iter_eq N, mul_comm (r₀ * s) N, Function.iterate_mul]
    have : ∀ k : ℕ, ((evalG F)^[N])^[k] x = x := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hper]
    exact this (r₀ * s)
  have hGx_eq : evalG G x = x := by
    by_contra hne
    exact universal_no_torsion v hp he hvp hvint hx hE_le hE_idem N hN G hG hGx hJG hne hGN
  have hr₀s_dvd : r₀ * s ∣ (C ^ r).factorial * (C ^ (r * r)).factorial :=
    Nat.mul_dvd_mul (Nat.dvd_factorial hr₀_pos hr₀_le) (Nat.dvd_factorial hs_pos hs_le)
  rcases hr₀s_dvd with ⟨t, ht⟩
  rw [ht, ← hG_iter_eq t]
  have hGt : ∀ k : ℕ, (evalG G)^[k] x = x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hGx_eq]
  exact hGt t

/-! ### Module 3: NumberField valuation and residue ring cardinality bound -/

private lemma exists_valuation_with_bound {L : Type} [Field L] [CharZero L]
    [FiniteDimensional ℚ L] {N₀ : ℕ} (hdim : Module.finrank ℚ L ≤ N₀)
    {p : ℕ} (hp : Nat.Prime p) :
    ∃ (v : Valuation L ZVal) (e : ℕ), 1 ≤ e ∧
      v (p : L) = zVal (-(e : ℤ)) ∧
      (∀ n : ℤ, v (n : L) ≤ 1) ∧
      ∃ (R₀ : Type) (_ : CommRing R₀) (_ : Fintype R₀) (q : v.integer →+* R₀),
        Fintype.card R₀ ≤ p ^ ((p ^ N₀ + 1) * N₀) ∧
        ∀ a : v.integer, q a = 0 ↔ v a.1 ≤ zVal (-((e + 1 : ℕ) : ℤ)) := by
  haveI : NumberField L := ⟨⟩
  classical
  let O := 𝓞 L
  -- Show `(p : O)` is not a unit in `O`, hence contained in a maximal ideal `𝔭`
  have hp_not_unit : ¬ IsUnit (p : O) := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have hinv_int : IsIntegral ℤ ((p : L)⁻¹) := by
      have hval : (algebraMap O L ((u⁻¹ : Oˣ) : O)) = (p : L)⁻¹ := by
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : L) ≠ 0)
        have h1 : (p : L) = algebraMap O L (u : O) := by rw [hu]; simp
        rw [h1, ← map_mul, Units.mul_inv, map_one, ← h1,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      rw [← hval]
      exact NumberField.RingOfIntegers.isIntegral_coe _
    have hq_int : IsIntegral ℤ ((p : ℚ)⁻¹) := by
      rw [← isIntegral_algebraMap_iff (algebraMap ℚ L).injective]
      simpa using hinv_int
    rcases IsIntegrallyClosed.isIntegral_iff.mp hq_int with ⟨z, hz⟩
    have hz1 : (z : ℚ) * (p : ℚ) = 1 := by
      rw [show (z : ℚ) = algebraMap ℤ ℚ z from rfl, hz,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    have hz2 : z * (p : ℤ) = 1 := Int.cast_injective (α := ℚ) (by simpa using hz1)
    have hp_dvd_1 : (p : ℤ) ∣ 1 := ⟨z, by linarith⟩
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp_dvd_1)
  have hspan_ne_top : Ideal.span {(p : O)} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨𝔭, h𝔭_max, hp_le⟩ := Ideal.exists_le_maximal _ hspan_ne_top
  have hp_mem : (p : O) ∈ 𝔭 := hp_le (Ideal.subset_span (Set.mem_singleton _))
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact hp.ne_zero (Nat.cast_eq_zero.mp hp_mem)
  let spec : IsDedekindDomain.HeightOneSpectrum O :=
    ⟨𝔭, h𝔭_max.isPrime, h𝔭_ne_bot⟩
  let v : Valuation L ZVal := spec.valuation
  have hvint : ∀ n : ℤ, v (n : L) ≤ 1 := fun n => by
    have : (n : L) = algebraMap O L (n : O) := by simp
    rw [this]
    exact spec.valuation_le_one (n : O)
  have hvp_lt : v (p : L) < 1 := by
    have : (p : L) = algebraMap O L (p : O) := by simp
    rw [this, spec.valuation_lt_one_iff_dvd]
    exact Ideal.dvd_span_singleton.mpr hp_mem
  have hvp_ne : v (p : L) ≠ 0 := (v.ne_zero_iff).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨zp, hzp⟩ := WithZero.ne_zero_iff_exists.mp hvp_ne
  have hzp_neg : Multiplicative.toAdd zp < 0 := by
    rw [← hzp, ← zVal_zero] at hvp_lt
    exact (zVal_lt_zVal (a := Multiplicative.toAdd zp) (b := 0)).mp (by simpa [zVal] using hvp_lt)
  let e : ℕ := (-Multiplicative.toAdd zp).toNat
  have he_pos : 1 ≤ e := by omega
  have hvp_eq : v (p : L) = zVal (-(e : ℤ)) := by
    rw [← hzp]
    have : -(e : ℤ) = Multiplicative.toAdd zp := by omega
    rw [this]; rfl
  -- Bound `Nat.card (O ⧸ Ideal.span {(m : O)}) = m ^ finrank ℚ L` for any `m ≥ 1`
  have hcard_O_mod : ∀ m : ℕ, 1 ≤ m →
      ∃ (Q : Type) (_ : CommRing Q) (_ : Fintype Q) (φ : O →+* Q),
        Function.Surjective φ ∧ (∀ x : O, φ x = 0 ↔ x ∈ Ideal.span {(m : O)}) ∧
        Fintype.card Q ≤ m ^ N₀ := by
    intro m hm
    let b := NumberField.RingOfIntegers.basis L
    let ι := Module.Free.ChooseBasisIndex ℤ O
    have hcard_ι : Fintype.card ι ≤ N₀ := by
      have h1 : Fintype.card ι = Module.finrank ℤ O := (Module.finrank_eq_card_basis b).symm
      rw [h1, NumberField.RingOfIntegers.rank]
      exact hdim
    letI : NeZero m := ⟨by omega⟩
    let Q := O ⧸ Ideal.span {(m : O)}
    -- Build additive equivalence `Q ≃+ (ι → ZMod m)`!
    let toZMod : O →+ (ι → ZMod m) :=
      { toFun := fun x i => (b.repr x i : ZMod m)
        map_zero' := by ext i; simp
        map_add' := fun x y => by ext i; simp }
    have htoZMod_surj : Function.Surjective toZMod := fun f => by
      refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm fun i => (f i).val), ?_⟩
      ext i
      simp [toZMod]
    have htoZMod_ker : ∀ x : O, toZMod x = 0 ↔ x ∈ Ideal.span {(m : O)} := by
      intro x
      constructor
      · intro hx
        have hdvd : ∀ i : ι, (m : ℤ) ∣ b.repr x i := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (b.repr x i) m).mp (congrFun hx i)
        choose c hc using hdvd
        let y : O := b.repr.symm (Finsupp.equivFunOnFinite.symm c)
        have hxy : x = (m : O) * y := by
          apply b.repr.injective
          ext i
          have hmy : (m : O) * y = (m : ℤ) • y := by simp [zsmul_eq_mul]
          rw [hmy, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
          simp [y, hc i]
        rw [hxy, Ideal.mem_span_singleton]
        exact ⟨y, rfl⟩
      · intro hx
        rw [Ideal.mem_span_singleton] at hx
        rcases hx with ⟨y, rfl⟩
        ext i
        have hmy : (m : O) * y = (m : ℤ) • y := by simp [zsmul_eq_mul]
        rw [hmy]
        change (((b.repr ((m : ℤ) • y)) i : ℤ) : ZMod m) = 0
        rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_self, zero_mul]
    let eAdd : Q ≃+ (ι → ZMod m) :=
      AddEquiv.ofBijective
        (QuotientAddGroup.lift (Ideal.span {(m : O)}).toAddSubgroup toZMod
          (fun x hx => (htoZMod_ker x).mpr hx))
        ⟨by
          rw [injective_iff_map_eq_zero]
          intro q hq
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ((htoZMod_ker x).mp hq),
         fun f => by
          obtain ⟨x, hx⟩ := htoZMod_surj f
          exact ⟨Ideal.Quotient.mk _ x, hx⟩⟩
    letI : Fintype Q := Fintype.ofEquiv (ι → ZMod m) eAdd.symm.toEquiv
    refine ⟨Q, inferInstance, inferInstance, Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective,
      fun x => Ideal.Quotient.eq_zero_iff_mem, ?_⟩
    rw [Fintype.card_congr eAdd.toEquiv, Fintype.card_fun, ZMod.card]
    exact Nat.pow_le_pow_right hm hcard_ι
  -- Bound `e ≤ p ^ N₀` via `e` distinct elements in `O ⧸ Ideal.span {(p : O)}`
  have he_le : e ≤ p ^ N₀ := by
    obtain ⟨Qp, _, _, φp, _, hφp_ker, hQp_card⟩ := hcard_O_mod p hp.one_le
    obtain ⟨π, hπ⟩ := spec.intValuation_exists_uniformizer
    have hπ' : spec.intValuationDef π = zVal (-1) := hπ
    have hpow_val : ∀ j : ℕ, spec.intValuationDef (π ^ j) = zVal (-(j : ℤ)) := fun j => by
      induction j with
      | zero => rw [pow_zero, ← spec.intValuation_apply, map_one]; simp [zVal]
      | succ j ih =>
        rw [pow_succ, ← spec.intValuation_apply, map_mul, spec.intValuation_apply,
          spec.intValuation_apply, ih, hπ', zVal_mul]
        congr 1; omega
    have hinj : Function.Injective (fun j : Fin e => φp (π ^ j.1)) := by
      intro j₁ j₂ heq
      by_contra hne
      have hlt_or : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
      have hdiff_val : ∀ a b : ℕ, a < b → b < e → φp (π ^ a) ≠ φp (π ^ b) := by
        intro a b hab hbe hφeq
        have hmem : π ^ a - π ^ b ∈ Ideal.span {(p : O)} :=
          (hφp_ker _).mp (by rw [map_sub, hφeq, sub_self])
        rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
        have hv_sub : spec.intValuationDef (π ^ a - π ^ b) ≤ zVal (-(e : ℤ)) := by
          rw [hq, ← spec.intValuation_apply, map_mul]
          have hvpO : spec.intValuation (p : O) = zVal (-(e : ℤ)) := by
            rw [← spec.valuation_of_algebraMap (K := L)]; simpa using hvp_eq
          rw [hvpO]
          exact le_trans (mul_le_mul_left' (spec.intValuation_le_one q) _) (by simp)
        have hvb : spec.intValuationDef (π ^ b) ≤ zVal (-((a + 1 : ℕ) : ℤ)) := by
          rw [hpow_val b, zVal_le_zVal]; omega
        have hva : spec.intValuationDef (π ^ a) ≤ zVal (-((a + 1 : ℕ) : ℤ)) := by
          have hdec : π ^ a = (π ^ a - π ^ b) + π ^ b := by ring
          rw [hdec]
          exact le_trans (spec.intValuation.map_add_le_max' _ _)
            (max_le (le_trans hv_sub (by rw [zVal_le_zVal]; omega)) hvb)
        rw [hpow_val a, zVal_le_zVal] at hva
        omega
      rcases hlt_or with h | h
      · exact hdiff_val j₁.1 j₂.1 h j₂.2 heq
      · exact hdiff_val j₂.1 j₁.1 h j₁.2 heq.symm
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hle
    exact le_trans hle hQp_card
  -- Build the quotient ring `R₀ := v.integer ⧸ J` and show `O ⧸ p^{e+1} O` surjects onto it!
  let J : Ideal v.integer :=
    { carrier := {a | v a.1 ≤ zVal (-((e + 1 : ℕ) : ℤ))}
      add_mem' := fun {a b} ha hb => le_trans (v.map_add _ _) (max_le ha hb)
      zero_mem' := by simp
      smul_mem' := fun c {a} ha => by
        change v (c.1 * a.1) ≤ _
        rw [map_mul]
        exact le_trans (mul_le_mul_right' c.2 _) (by simpa using ha) }
  let R₀ := v.integer ⧸ J
  -- Surjectivity of `O → R₀` via `𝔭^m = 𝔭^(m + e + 1) ⊔ (b)` in the Dedekind domain `O`!
  let iO : O →+* v.integer :=
    { toFun := fun x => ⟨algebraMap O L x, spec.valuation_le_one x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  let proj : O →+* R₀ := (Ideal.Quotient.mk J).comp iO
  have hproj_surj : Function.Surjective proj := by
    intro rbar
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective rbar
    obtain ⟨a, b, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors O) y.1
    have hb_ne : (b : O) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hvb_ne : spec.intValuationDef b ≠ 0 := spec.intValuation_ne_zero b hb_ne
    obtain ⟨zb, hzb⟩ := WithZero.ne_zero_iff_exists.mp hvb_ne
    have hzb_le : Multiplicative.toAdd zb ≤ 0 := by
      have h := spec.intValuation_le_one b
      rw [← hzb, ← zVal_zero] at h
      exact (zVal_le_zVal (a := Multiplicative.toAdd zb) (b := 0)).mp (by simpa [zVal] using h)
    let m : ℕ := (-Multiplicative.toAdd zb).toNat
    have hvb_eq : spec.intValuationDef b = zVal (-(m : ℤ)) := by
      have hm_eq : -(m : ℤ) = Multiplicative.toAdd zb := by omega
      rw [← hzb, hm_eq]; simp [zVal]
    have hy_eq : y.1 = algebraMap O L a / algebraMap O L b := by
      rw [← hy, IsFractionRing.mk'_eq_div]
    have hva_le : spec.intValuationDef a ≤ zVal (-(m : ℤ)) := by
      have hy1 : v y.1 ≤ 1 := y.2
      rw [hy_eq, map_div₀, spec.valuation_eq_intValuationDef, spec.valuation_eq_intValuationDef,
        hvb_eq] at hy1
      have h2 := mul_le_mul_right' hy1 (zVal (-(m : ℤ)))
      rwa [div_mul_cancel₀ _ (zVal_ne_zero _), one_mul] at h2
    have ha_mem : a ∈ 𝔭 ^ m :=
      Ideal.dvd_span_singleton.mp ((spec.intValuation_le_pow_iff_dvd a m).mp hva_le)
    -- Show `𝔭 ^ m ≤ 𝔭 ^ (m + e + 1) ⊔ Ideal.span {(b : O)}` using Dedekind domain `Associates`
    have hsup : 𝔭 ^ m ≤ 𝔭 ^ (m + e + 1) ⊔ Ideal.span {(b : O)} := by
      let K_id : Ideal O := 𝔭 ^ (m + e + 1) ⊔ Ideal.span {(b : O)}
      have hKdvd : K_id ∣ 𝔭 ^ (m + e + 1) := Ideal.dvd_iff_le.mpr le_sup_left
      have hK_assoc : Associates.mk K_id ∣ Associates.mk 𝔭 ^ (m + e + 1) := by
        rw [← Associates.mk_pow]; exact Associates.mk_dvd_mk.mpr hKdvd
      obtain ⟨j, hj_le, hK_eq_assoc⟩ :=
        (dvd_prime_pow spec.associates_irreducible.prime (m + e + 1)).mp hK_assoc
      have hK_eq : K_id = 𝔭 ^ j := by
        rw [← Associates.mk_pow] at hK_eq_assoc
        have h1 : K_id ∣ 𝔭 ^ j := Associates.mk_dvd_mk.mp hK_eq_assoc.dvd
        have h2 : 𝔭 ^ j ∣ K_id := Associates.mk_dvd_mk.mp hK_eq_assoc.symm.dvd
        exact le_antisymm (Ideal.dvd_iff_le.mp h2) (Ideal.dvd_iff_le.mp h1)
      have hb_in_K : (b : O) ∈ 𝔭 ^ j := by
        rw [← hK_eq]; exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
      have hvb_j : spec.intValuationDef b ≤ zVal (-(j : ℤ)) :=
        (spec.intValuation_le_pow_iff_dvd b j).mpr (Ideal.dvd_span_singleton.mpr hb_in_K)
      rw [hvb_eq, zVal_le_zVal] at hvb_j
      have hjm : j ≤ m := by omega
      change 𝔭 ^ m ≤ K_id
      rw [hK_eq]
      exact Ideal.pow_le_pow_right hjm
    have ha_sup := hsup ha_mem
    rw [Submodule.mem_sup] at ha_sup
    rcases ha_sup with ⟨rem, hrem, cb, hcb, hsum⟩
    rcases Ideal.mem_span_singleton.mp hcb with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    change Ideal.Quotient.mk J (iO c) = Ideal.Quotient.mk J y
    rw [Ideal.Quotient.eq]
    change v (algebraMap O L c - y.1) ≤ zVal (-((e + 1 : ℕ) : ℤ))
    have hdiff : algebraMap O L c - y.1 = -(algebraMap O L rem / algebraMap O L b) := by
      have hbL : algebraMap O L b ≠ 0 := by
        intro h0; exact hb_ne (NoZeroSMulDivisors.algebraMap_injective O L (by simpa using h0))
      rw [hy_eq]
      have hsumL : algebraMap O L rem + algebraMap O L b * algebraMap O L c = algebraMap O L a := by
        rw [← map_mul, ← map_add, hsum]
      field_simp [hbL]
      linear_combination hsumL
    rw [hdiff, v.map_neg, map_div₀, spec.valuation_eq_intValuationDef,
      spec.valuation_eq_intValuationDef, hvb_eq]
    have hvrem : spec.intValuationDef rem ≤ zVal (-((m + e + 1 : ℕ) : ℤ)) :=
      (spec.intValuation_le_pow_iff_dvd rem (m + e + 1)).mpr (Ideal.dvd_span_singleton.mpr hrem)
    rw [div_eq_mul_inv]
    refine le_trans (mul_le_mul_right' hvrem _) (le_of_eq ?_)
    rw [← div_eq_mul_inv, div_eq_iff (zVal_ne_zero _), zVal_mul]
    congr 1; omega
  -- Factor `proj : O →+* R₀` through `Q_{p^{e+1}} = O ⧸ (p^{e+1})`
  obtain ⟨Q, _, _, φ, hφ_surj, hφ_ker, hQ_card⟩ :=
    hcard_O_mod (p ^ (e + 1)) (Nat.one_le_pow _ _ hp.pos)
  have hproj_ker : ∀ x : O, φ x = 0 → proj x = 0 := by
    intro x hx
    rcases Ideal.mem_span_singleton.mp ((hφ_ker x).mp hx) with ⟨y, rfl⟩
    change Ideal.Quotient.mk J (iO (((p ^ (e + 1) : ℕ) : O) * y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change v (algebraMap O L (((p ^ (e + 1) : ℕ) : O) * y)) ≤ zVal (-((e + 1 : ℕ) : ℤ))
    rw [map_mul, map_mul]
    have hpe : v (algebraMap O L ((p ^ (e + 1) : ℕ) : O)) = zVal (-(((e + 1) * e : ℕ) : ℤ)) := by
      have : algebraMap O L ((p ^ (e + 1) : ℕ) : O) = (p : L) ^ (e + 1) := by simp
      rw [this, map_pow, hvp_eq]
      induction (e + 1) with
      | zero => simp [zVal]
      | succ n ih => rw [pow_succ, ih, zVal_mul]; congr 1; push_cast; ring
    rw [hpe]
    refine le_trans (mul_le_mul_left' (spec.valuation_le_one y) _) ?_
    rw [mul_one, zVal_le_zVal]
    have : e + 1 ≤ (e + 1) * e := Nat.le_mul_of_pos_right (e + 1) (by omega)
    omega
  -- Construct surjection `Q → R₀` to get `Fintype R₀` and `Fintype.card R₀ ≤ Fintype.card Q`
  have hsurj_Q : ∃ g : Q → R₀, Function.Surjective g := by
    choose lift hlift using hφ_surj
    refine ⟨fun q => proj (lift q), fun rbar => ?_⟩
    obtain ⟨x, rfl⟩ := hproj_surj rbar
    refine ⟨φ x, ?_⟩
    have hdiff : φ (lift (φ x) - x) = 0 := by rw [map_sub, hlift (φ x), sub_self]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hproj_ker _ hdiff)
  rcases hsurj_Q with ⟨g, hg_surj⟩
  letI : Fintype R₀ := Fintype.ofSurjective g hg_surj
  have hR₀_card : Fintype.card R₀ ≤ p ^ ((p ^ N₀ + 1) * N₀) := by
    calc Fintype.card R₀ ≤ Fintype.card Q := Fintype.card_le_of_surjective g hg_surj
      _ ≤ (p ^ (e + 1)) ^ N₀ := hQ_card
      _ = p ^ ((e + 1) * N₀) := by rw [← pow_mul]
      _ ≤ p ^ ((p ^ N₀ + 1) * N₀) :=
          Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right N₀ (Nat.add_le_add_right he_le 1))
  exact ⟨v, e, he_pos, hvp_eq, hvint, R₀, inferInstance, inferInstance, Ideal.Quotient.mk J,
    hR₀_card, fun a => Ideal.Quotient.eq_zero_iff_mem⟩

/-! ### Module 4: Valuation integrality from polynomial relation & non-vanishing on shifted lattices -/

private lemma val_le_one_of_poly_eq_zero {L : Type} [Field L] (v : Valuation L ZVal)
    {x : L} {q : Polynomial L} (hq_eval : q.eval x = 0)
    (hq_coeffs : ∀ i, v (q.coeff i) ≤ 1) (hq_lead : v q.leadingCoeff = 1) :
    v x ≤ 1 := by
  by_contra hgt
  push_neg at hgt
  have hdeg : 1 ≤ q.natDegree := by
    by_contra h0
    have hd0 : q.natDegree = 0 := by omega
    have hq0 : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hlead : q.leadingCoeff = q.coeff 0 := by rw [Polynomial.leadingCoeff, hd0]
    have hev : q.coeff 0 = 0 := by rw [hq0, Polynomial.eval_C] at hq_eval; exact hq_eval
    rw [hlead, hev, map_zero] at hq_lead
    exact zero_ne_one hq_lead
  have hsplit : q.leadingCoeff * x ^ q.natDegree =
      - ∑ i ∈ Finset.range q.natDegree, q.coeff i * x ^ i := by
    have hsum := Polynomial.eval_eq_sum_range (p := q) (x := x)
    rw [hq_eval, Finset.sum_range_succ] at hsum
    have : q.coeff q.natDegree = q.leadingCoeff := rfl
    rw [this] at hsum
    linear_combination -hsum
  have hlhs : v (q.leadingCoeff * x ^ q.natDegree) = v x ^ q.natDegree := by
    rw [map_mul, hq_lead, one_mul, map_pow]
  have hrhs : v (- ∑ i ∈ Finset.range q.natDegree, q.coeff i * x ^ i) < v x ^ q.natDegree := by
    rw [v.map_neg]
    have hbound : ∀ i ∈ Finset.range q.natDegree, v (q.coeff i * x ^ i) < v x ^ q.natDegree := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow]
      calc v (q.coeff i) * v x ^ i ≤ 1 * v x ^ i := mul_le_mul_right' (hq_coeffs i) _
        _ = v x ^ i := one_mul _
        _ < v x ^ q.natDegree := by
          have hvx_pos : 0 < v x := lt_trans zero_lt_one hgt
          exact pow_lt_pow_right₀ hgt hi
    have hlt_sum : ∀ (s : Finset ℕ) (f : ℕ → L) (c : ZVal), 0 < c →
        (∀ i ∈ s, v (f i) < c) → v (∑ i ∈ s, f i) < c := by
      intro s f c hc hf
      induction s using Finset.induction_on with
      | empty => simpa using hc
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact lt_of_le_of_lt (v.map_add _ _)
          (max_lt (hf a (Finset.mem_insert_self a s))
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    have hpow_pos : 0 < v x ^ q.natDegree := pow_pos (lt_trans zero_lt_one hgt) _
    exact hlt_sum _ _ _ hpow_pos hbound
  rw [hsplit] at hlhs
  exact lt_irrefl _ (hlhs ▸ hrhs)

/-- A nonzero multivariate polynomial over `ℚ` does not vanish on any shifted lattice `z₀ + p • ℤ^S`. -/
private lemma exists_nonroot_in_shifted_lattice {σ : Type} [Fintype σ]
    (P : MvPolynomial σ ℚ) (hP : P ≠ 0) (z₀ : σ → ℤ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ z : σ → ℤ, (∀ s, (p : ℤ) ∣ z s - z₀ s) ∧
      MvPolynomial.eval (fun s => (z s : ℚ)) P ≠ 0 := by
  classical
  have hgen : ∀ (n : ℕ) (σ : Type) (e : σ ≃ Fin n) (P : MvPolynomial σ ℚ), P ≠ 0 →
      ∀ (z₀ : σ → ℤ), ∃ z : σ → ℤ, (∀ s, (p : ℤ) ∣ z s - z₀ s) ∧
        MvPolynomial.eval (fun s => (z s : ℚ)) P ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro σ e P hP z₀
      refine ⟨z₀, fun s => by simp, ?_⟩
      haveI : IsEmpty σ := e.isEmpty
      have hC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
        ext d
        have hd : d = 0 := by ext s; exact IsEmpty.elim' inferInstance s
        subst hd; rw [MvPolynomial.coeff_C, if_pos rfl]; rfl
      rw [hC, MvPolynomial.eval_C]
      intro hc
      apply hP; rw [hC, hc, map_zero]
    | succ n ih =>
      intro σ e P hP z₀
      let e' : σ ≃ Option (Fin n) := e.trans (finSuccEquiv n)
      let Q : Polynomial (MvPolynomial (Fin n) ℚ) :=
        MvPolynomial.optionEquivLeft ℚ (Fin n) (MvPolynomial.rename e' P)
      have hQ_ne : Q ≠ 0 := by
        intro h0
        apply hP
        have h1 : MvPolynomial.rename e' P = 0 :=
          (MvPolynomial.optionEquivLeft ℚ (Fin n)).injective (by rw [map_zero]; exact h0)
        exact (MvPolynomial.renameEquiv ℚ e').injective (by rw [map_zero]; exact h1)
      let lc : MvPolynomial (Fin n) ℚ := Q.leadingCoeff
      have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      obtain ⟨z_tail, hz_tail_dvd, hz_tail_ne⟩ :=
        ih (Fin n) (Equiv.refl (Fin n)) lc hlc_ne (fun j => z₀ (e'.symm (some j)))
      let q_eval : Polynomial ℚ := Q.map (MvPolynomial.eval (fun j => (z_tail j : ℚ)))
      have hq_ne : q_eval ≠ 0 := by
        intro h0
        have hlc0 : q_eval.coeff Q.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map] at hlc0
        exact hz_tail_ne hlc0
      -- `q_eval` has finitely many roots, so some `z₀ (e'.symm none) + p * t` is not a root!
      let a₀ : ℤ := z₀ (e'.symm none)
      have hinf : ∃ t : ℕ, q_eval.eval ((a₀ + (p : ℤ) * (t : ℤ) : ℤ) : ℚ) ≠ 0 := by
        by_contra hall
        push_neg at hall
        let f : ℕ → ℚ := fun t => ((a₀ + (p : ℤ) * (t : ℤ) : ℤ) : ℚ)
        have hf_inj : Function.Injective f := fun t₁ t₂ heq => by
          have h1 : a₀ + (p : ℤ) * (t₁ : ℤ) = a₀ + (p : ℤ) * (t₂ : ℤ) := Int.cast_injective heq
          have h2 : (p : ℤ) * (t₁ : ℤ) = (p : ℤ) * (t₂ : ℤ) := add_left_cancel h1
          have h3 : (t₁ : ℤ) = (t₂ : ℤ) := mul_left_cancel₀ (by omega) h2
          exact Int.ofNat.inj h3
        have hsub : ∀ t : ℕ, f t ∈ q_eval.roots.toFinset := fun t =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hall t))
        have hcard := Fintype.card_le_of_injective
          (fun t : Fin (q_eval.roots.toFinset.card + 1) =>
            (⟨f t.1, hsub t.1⟩ : q_eval.roots.toFinset))
          (fun t₁ t₂ h => Fin.ext (hf_inj (congrArg Subtype.val h)))
        simp at hcard
      obtain ⟨t, ht⟩ := hinf
      let z : σ → ℤ := fun s =>
        match e' s with
        | none => a₀ + (p : ℤ) * (t : ℤ)
        | some j => z_tail j
      refine ⟨z, ?_, ?_⟩
      · intro s
        cases hs : e' s with
        | none =>
          have hs0 : s = e'.symm none := e'.injective (by simp [hs])
          simp [z, hs, a₀, hs0]
        | some j =>
          have hsj : s = e'.symm (some j) := e'.injective (by simp [hs])
          simpa [z, hs, hsj] using hz_tail_dvd j
      · have heval_eq : MvPolynomial.eval (fun s => (z s : ℚ)) P =
            q_eval.eval ((a₀ + (p : ℤ) * (t : ℤ) : ℤ) : ℚ) := by
          have h1 : MvPolynomial.eval (fun s => (z s : ℚ)) P =
              MvPolynomial.eval (fun o => (z (e'.symm o) : ℚ)) (MvPolynomial.rename e' P) := by
            rw [MvPolynomial.eval_rename]
            exact congrArg (fun f => MvPolynomial.eval f P)
              (funext fun s => by simp [Function.comp, Equiv.symm_apply_apply])
          rw [h1]
          have h2 : ∀ R : MvPolynomial (Option (Fin n)) ℚ,
              MvPolynomial.eval (fun o => (z (e'.symm o) : ℚ)) R =
                ((MvPolynomial.optionEquivLeft ℚ (Fin n) R).map
                  (MvPolynomial.eval (fun j => (z_tail j : ℚ)))).eval
                  ((a₀ + (p : ℤ) * (t : ℤ) : ℤ) : ℚ) := by
            intro R
            induction R using MvPolynomial.induction_on with
            | h_C c => simp [MvPolynomial.optionEquivLeft]
            | h_add a b ha hb => simp [ha, hb]
            | h_X a o ha =>
              cases o with
              | none =>
                rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ha]
                congr 1
                simp only [MvPolynomial.eval_X, MvPolynomial.optionEquivLeft_X_none,
                  Polynomial.map_X, Polynomial.eval_X, z, Equiv.apply_symm_apply]
              | some j =>
                rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ha]
                congr 1
                simp only [MvPolynomial.eval_X, MvPolynomial.optionEquivLeft_X_some,
                  Polynomial.map_C, Polynomial.eval_C, z, Equiv.apply_symm_apply]
          exact h2 (MvPolynomial.rename e' P)
        rw [heval_eq]
        exact ht
  exact hgen (Fintype.card σ) σ (Fintype.equivFin σ) P hP z₀

/-! ### Module 5: Main proof assembling transcendence basis, localization, and no-torsion -/

/-- A `ℚ`-automorphism of a finite-dimensional `ℚ`-field extension has finite order. -/
private lemma algHom_finite_order_of_finiteDimensional {E : Type} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] (g : E →ₐ[ℚ] E) :
    ∃ k > 0, g ^ k = 1 := by
  classical
  -- Pick a finite `ℚ`-basis `b : Fin d → E`
  let b := Module.finBasis ℚ E
  have hroot : ∀ i, ∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval (b i) p = 0 := fun i =>
    let hp := Algebra.IsIntegral.isIntegral (R := ℚ) (b i)
    ⟨minpoly ℚ (b i), minpoly.ne_zero hp, minpoly.aeval ℚ (b i)⟩
  choose p hp_ne hp_eval using hroot
  have hmem : ∀ (n : ℕ) (i : Fin (Module.finrank ℚ E)),
      (g ^ n) (b i) ∈ ((p i).map (algebraMap ℚ E)).roots.toFinset := fun n i => by
    have hmap_ne : (p i).map (algebraMap ℚ E) ≠ 0 := by
      intro h0
      exact hp_ne i ((Polynomial.map_eq_zero_iff (algebraMap ℚ E).injective).mp h0)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne, Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply, hp_eval i, map_zero]
  let S := ∀ i : Fin (Module.finrank ℚ E), ((p i).map (algebraMap ℚ E)).roots.toFinset
  let φ : ℕ → S := fun n i => ⟨(g ^ n) (b i), hmem n i⟩
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite φ
  have hlt_or : n₁ < n₂ ∨ n₂ < n₁ := Nat.lt_or_gt.mp hne
  obtain ⟨m₁, m₂, hmlt, hmeq⟩ : ∃ m₁ m₂, m₁ < m₂ ∧ g ^ m₁ = g ^ m₂ := by
    have hfun : ∀ m₁ m₂, φ m₁ = φ m₂ → g ^ m₁ = g ^ m₂ := fun m₁ m₂ h => by
      apply AlgHom.toLinearMap_injective
      apply b.ext
      intro i
      exact congrArg Subtype.val (congrFun h i)
    rcases hlt_or with h | h
    · exact ⟨n₁, n₂, h, hfun n₁ n₂ heq⟩
    · exact ⟨n₂, n₁, h, hfun n₂ n₁ heq.symm⟩
  -- Since `g` is injective (field hom!) and `E` is finite-dimensional, `g` is surjective, hence invertible!
  have hg_bij : Function.Bijective g :=
    ⟨g.toRingHom.injective, LinearMap.surjective_of_injective (f := g.toLinearMap) g.toRingHom.injective⟩
  have hgk_inj : ∀ m : ℕ, Function.Injective (g ^ m) := fun m => by
    induction m with
    | zero => exact Function.injective_id
    | succ m ih =>
      intro x y hxy
      have h1 : (g ^ m) (g x) = (g ^ m) (g y) := by
        simpa only [pow_succ, AlgHom.mul_apply] using hxy
      exact hg_bij.1 (ih h1)
  refine ⟨m₂ - m₁, by omega, ?_⟩
  ext x
  apply hgk_inj m₁
  have h1 : (g ^ m₁) ((g ^ (m₂ - m₁)) x) = (g ^ m₂) x := by
    rw [← AlgHom.mul_apply, ← pow_add, show m₁ + (m₂ - m₁) = m₂ by omega]
  rw [h1, ← hmeq]
  rfl

/-- Helper: given algebraic relations `q i` over `ℚ[S]` for generators `a i` of `A`,
the localization `A[1/H]` is spanned over `ℚ[S][1/H]` by the bounded monomials. -/
private lemma localization_span_monoms_eq_top {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    {r : ℕ} (a : Fin r → A) (hπA_surj : Function.Surjective (MvPolynomial.aeval (R := ℚ) a))
    (S : Finset (Fin r)) (q : Fin r → Polynomial (MvPolynomial S ℚ))
    (hq_eval : ∀ i : Fin r,
      Polynomial.eval₂ (MvPolynomial.aeval (R := ℚ) (fun s : S => a s.1)).toRingHom (a i) (q i) = 0)
    (H : MvPolynomial S ℚ) (hH_eq : H = ∏ i : Fin r, (q i).leadingCoeff) :
    let evalS : MvPolynomial S ℚ →ₐ[ℚ] A := MvPolynomial.aeval (fun s : S => a s.1)
    let R₀ := Localization.Away H
    let A₀ := Localization.Away (evalS H)
    let hH_unit : IsUnit (algebraMap A A₀ (evalS H)) := IsLocalization.Away.algebraMap_isUnit (evalS H)
    letI : Algebra R₀ A₀ :=
      (IsLocalization.Away.lift (S := R₀) (g := (algebraMap A A₀).comp evalS.toRingHom) H hH_unit).toAlgebra
    Submodule.span R₀ (Set.range (fun e : ∀ i : Fin r, Fin ((q i).natDegree + 1) =>
      ∏ i : Fin r, (algebraMap A A₀ (a i)) ^ (e i).1)) = ⊤ := by
  classical
  let evalS : MvPolynomial S ℚ →ₐ[ℚ] A := MvPolynomial.aeval (fun s : S => a s.1)
  let H_A : A := evalS H
  let R₀ := Localization.Away H
  let A₀ := Localization.Away H_A
  have hH_unit : IsUnit (algebraMap A A₀ (evalS H)) := IsLocalization.Away.algebraMap_isUnit H_A
  let ιRA : R₀ →+* A₀ :=
    IsLocalization.Away.lift (S := R₀) (g := (algebraMap A A₀).comp evalS.toRingHom) H hH_unit
  letI : Algebra R₀ A₀ := ιRA.toAlgebra
  have hιRA_mk : ∀ u : MvPolynomial S ℚ,
      algebraMap R₀ A₀ (algebraMap (MvPolynomial S ℚ) R₀ u) = algebraMap A A₀ (evalS u) := fun u =>
    IsLocalization.Away.lift_eq H hH_unit u
  let monoms : (∀ i : Fin r, Fin ((q i).natDegree + 1)) → A₀ :=
    fun e => ∏ i : Fin r, (algebraMap A A₀ (a i)) ^ (e i).1
  let spanM : Submodule R₀ A₀ := Submodule.span R₀ (Set.range monoms)
  have hxi_pow : ∀ i : Fin r, (algebraMap A A₀ (a i)) ^ (q i).natDegree ∈
      Submodule.span R₀ (Set.range (fun j : Fin (q i).natDegree => (algebraMap A A₀ (a i)) ^ j.1)) := by
    intro i
    have hlc_dvd : (q i).leadingCoeff ∣ H := by
      rw [hH_eq]; exact Finset.dvd_prod_of_mem (fun j => (q j).leadingCoeff) (Finset.mem_univ i)
    have hlc_unit : IsUnit (algebraMap (MvPolynomial S ℚ) R₀ (q i).leadingCoeff) :=
      isUnit_of_dvd_unit (map_dvd _ hlc_dvd) (IsLocalization.Away.algebraMap_isUnit H)
    rcases hlc_unit with ⟨u_lc, hu_lc⟩
    have hrel0 : Polynomial.eval₂ ((algebraMap A A₀).comp evalS.toRingHom) (algebraMap A A₀ (a i)) (q i) = 0 := by
      have h1 := congrArg (algebraMap A A₀) (hq_eval i)
      rw [Polynomial.hom_eval₂, map_zero] at h1
      exact h1
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hrel0
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom] at hrel0
    have hlead : (algebraMap A A₀) (evalS ((q i).coeff (q i).natDegree)) *
        (algebraMap A A₀ (a i)) ^ (q i).natDegree =
        - ∑ j ∈ Finset.range (q i).natDegree,
          (algebraMap A A₀) (evalS ((q i).coeff j)) * (algebraMap A A₀ (a i)) ^ j := by
      linear_combination hrel0
    have hmonic : (algebraMap A A₀ (a i)) ^ (q i).natDegree =
        ∑ j : Fin (q i).natDegree,
          (- ((u_lc⁻¹ : R₀ˣ) : R₀) * algebraMap (MvPolynomial S ℚ) R₀ ((q i).coeff j.1)) •
            (algebraMap A A₀ (a i)) ^ j.1 := by
      have hmul : ((u_lc⁻¹ : R₀ˣ) : R₀) •
          ((algebraMap A A₀) (evalS ((q i).coeff (q i).natDegree)) *
            (algebraMap A A₀ (a i)) ^ (q i).natDegree) =
          ((u_lc⁻¹ : R₀ˣ) : R₀) •
            (- ∑ j ∈ Finset.range (q i).natDegree,
              (algebraMap A A₀) (evalS ((q i).coeff j)) * (algebraMap A A₀ (a i)) ^ j) :=
        congrArg _ hlead
      have hlhs : ((u_lc⁻¹ : R₀ˣ) : R₀) •
          ((algebraMap A A₀) (evalS ((q i).coeff (q i).natDegree)) *
            (algebraMap A A₀ (a i)) ^ (q i).natDegree) =
          (algebraMap A A₀ (a i)) ^ (q i).natDegree := by
        rw [Algebra.smul_def, ← mul_assoc, ← hιRA_mk, ← map_mul]
        have : (q i).coeff (q i).natDegree = (q i).leadingCoeff := rfl
        rw [this, ← hu_lc, Units.inv_mul, map_one, one_mul]
      rw [hlhs, Algebra.smul_def, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Fin.sum_univ_eq_sum_range] at hmul
      rw [hmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, map_neg, hιRA_mk]
      ring
    rw [hmonic]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hspan_mul_ai : ∀ (i : Fin r) (z : A₀), z ∈ spanM → algebraMap A A₀ (a i) * z ∈ spanM := by
    intro i z hz
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hz
    rintro _ ⟨e, rfl⟩
    by_cases hlt : (e i).1 + 1 < (q i).natDegree + 1
    · let e' : ∀ j : Fin r, Fin ((q j).natDegree + 1) :=
        fun j => if hj : j = i then ⟨(e j).1 + 1, hj ▸ hlt⟩ else e j
      have heq : algebraMap A A₀ (a i) * monoms e = monoms e' := by
        dsimp [monoms]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
        congr 1
        · simp only [e', ↓reduceDIte, pow_succ']
        · refine Finset.prod_congr rfl fun j hj => by
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [e', hne]
      rw [heq]
      exact Submodule.subset_span ⟨e', rfl⟩
    · have heqi : (e i).1 = (q i).natDegree := by have := (e i).2; omega
      have hdecomp : algebraMap A A₀ (a i) * monoms e =
          (algebraMap A A₀ (a i)) ^ (q i).natDegree *
            (algebraMap A A₀ (a i) * ∏ j ∈ Finset.univ.erase i, (algebraMap A A₀ (a j)) ^ (e j).1) := by
        dsimp [monoms]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), heqi]; ring
      rw [hdecomp]
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [add_mul]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) (hxi_pow i)
      rintro _ ⟨j, rfl⟩
      let e' : ∀ l : Fin r, Fin ((q l).natDegree + 1) :=
        fun l => if hl : l = i then ⟨j.1 + 1, by subst hl; have := j.2; omega⟩ else e l
      have heq : (algebraMap A A₀ (a i)) ^ j.1 *
          (algebraMap A A₀ (a i) * ∏ l ∈ Finset.univ.erase i, (algebraMap A A₀ (a l)) ^ (e l).1) =
          monoms e' := by
        dsimp [monoms]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
        congr 1
        · simp only [e', ↓reduceDIte, pow_succ]
        · refine Finset.prod_congr rfl fun l hl => by
            have hne : l ≠ i := (Finset.mem_erase.mp hl).1
            simp [e', hne]
      rw [heq]
      exact Submodule.subset_span ⟨e', rfl⟩
  have hone_mem : (1 : A₀) ∈ spanM := by
    let e0 : ∀ i : Fin r, Fin ((q i).natDegree + 1) := fun _ => ⟨0, Nat.succ_pos _⟩
    have : monoms e0 = 1 := by simp [monoms, e0]
    rw [← this]; exact Submodule.subset_span ⟨e0, rfl⟩
  have hx_mem : ∀ x : A, algebraMap A A₀ x ∈ spanM := fun x => by
    obtain ⟨P_x, rfl⟩ := hπA_surj x
    induction P_x using MvPolynomial.induction_on with
    | h_C c =>
      have hc : algebraMap A A₀ (MvPolynomial.aeval a (MvPolynomial.C c)) =
          (algebraMap (MvPolynomial S ℚ) R₀ (MvPolynomial.C c)) • (1 : A₀) := by
        rw [Algebra.smul_def, mul_one, hιRA_mk]; simp [evalS]
      rw [hc]; exact Submodule.smul_mem _ _ hone_mem
    | h_add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add]; exact Submodule.add_mem _ hp₁ hp₂
    | h_X p₁ i hp₁ =>
      simp only [map_mul, MvPolynomial.aeval_X]
      rw [mul_comm]; exact hspan_mul_ai i _ hp₁
  rw [eq_top_iff]
  intro z _
  obtain ⟨x, ⟨y, m, hm⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers H_A) z
  have hHm_unit : IsUnit (algebraMap (MvPolynomial S ℚ) R₀ (H ^ m)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit H).pow m
  rcases hHm_unit with ⟨u_m, hu_m⟩
  have hz_eq : z = ((u_m⁻¹ : R₀ˣ) : R₀) • algebraMap A A₀ x := by
    rw [← hz]
    apply IsLocalization.mk'_eq_iff_eq_mul.mpr
    have hy_eq : algebraMap A A₀ y = algebraMap R₀ A₀ (u_m : R₀) := by
      rw [hu_m, hιRA_mk, map_pow]
      change algebraMap A A₀ y = algebraMap A A₀ (H_A ^ m)
      exact congrArg (algebraMap A A₀) hm.symm
    have h1 : algebraMap R₀ A₀ (u_m : R₀) * algebraMap R₀ A₀ ((u_m⁻¹ : R₀ˣ) : R₀) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [Algebra.smul_def, hy_eq]
    linear_combination -algebraMap A A₀ x * h1
  rw [hz_eq]
  exact Submodule.smul_mem _ _ (hx_mem x)

/-- Helper: if `evalS : ℚ[S] → A` is injective and `A[1/H]` is integral over `ℚ[S][1/H]`,
any nonzero `b ∈ A` divides some nonzero `evalS c₀` in `A`. -/
private lemma exists_nonzero_poly_in_principal_ideal {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    {S : Type} [Fintype S] (evalS : MvPolynomial S ℚ →ₐ[ℚ] A) (hevalS_inj : Function.Injective evalS)
    (H : MvPolynomial S ℚ) (hH_ne : H ≠ 0)
    (hA₀_int : let R₀ := Localization.Away H
      let A₀ := Localization.Away (evalS H)
      let hH_unit : IsUnit (algebraMap A A₀ (evalS H)) := IsLocalization.Away.algebraMap_isUnit (evalS H)
      letI : Algebra R₀ A₀ :=
        (IsLocalization.Away.lift (S := R₀) (g := (algebraMap A A₀).comp evalS.toRingHom) H hH_unit).toAlgebra
      Algebra.IsIntegral R₀ A₀)
    {b : A} (hb_ne : b ≠ 0) :
    ∃ c₀ : MvPolynomial S ℚ, c₀ ≠ 0 ∧ ∃ w : A, evalS c₀ = b * w := by
  classical
  let H_A : A := evalS H
  have hHA_ne : H_A ≠ 0 := fun h0 => hH_ne (hevalS_inj (by rw [map_zero]; exact h0))
  let R₀ := Localization.Away H
  let A₀ := Localization.Away H_A
  have hH_unit : IsUnit (algebraMap A A₀ (evalS H)) := IsLocalization.Away.algebraMap_isUnit H_A
  let ιRA : R₀ →+* A₀ :=
    IsLocalization.Away.lift (S := R₀) (g := (algebraMap A A₀).comp evalS.toRingHom) H hH_unit
  letI : Algebra R₀ A₀ := ιRA.toAlgebra
  have hιRA_mk : ∀ u : MvPolynomial S ℚ,
      algebraMap R₀ A₀ (algebraMap (MvPolynomial S ℚ) R₀ u) = algebraMap A A₀ (evalS u) := fun u =>
    IsLocalization.Away.lift_eq H hH_unit u
  have hb_int : IsIntegral R₀ (algebraMap A A₀ b) := hA₀_int.isIntegral _
  obtain ⟨p_b, hp_b_monic, hp_b_eval⟩ := hb_int
  have hqb_exists : ∃ qb : Polynomial (MvPolynomial S ℚ),
      qb ≠ 0 ∧ Polynomial.eval₂ evalS.toRingHom b qb = 0 := by
    have hclear : ∀ j ∈ p_b.support, ∃ (k : ℕ) (num : MvPolynomial S ℚ),
        algebraMap (MvPolynomial S ℚ) R₀ (H ^ k) * p_b.coeff j = algebraMap (MvPolynomial S ℚ) R₀ num := by
      intro j _
      obtain ⟨num, ⟨y, k, hk⟩, hmk⟩ := IsLocalization.mk'_surjective (Submonoid.powers H) (p_b.coeff j)
      refine ⟨k, num, ?_⟩
      rw [← hmk]
      have hyk : (⟨y, k, hk⟩ : Submonoid.powers H) = ⟨H ^ k, k, rfl⟩ := Subtype.ext hk.symm
      rw [hyk]
      exact IsLocalization.mk'_spec' (M := Submonoid.powers H) R₀ num ⟨H ^ k, k, rfl⟩
    choose k_j num_j hk_j using hclear
    let K_max : ℕ := p_b.support.sup fun j => if hj : j ∈ p_b.support then k_j j hj else 0
    let qb : Polynomial (MvPolynomial S ℚ) :=
      ∑ j ∈ p_b.support, Polynomial.monomial j
        (if hj : j ∈ p_b.support then H ^ (K_max - k_j j hj) * num_j j hj else 0)
    have hqb_map : qb.map (algebraMap (MvPolynomial S ℚ) R₀) =
        Polynomial.C (algebraMap (MvPolynomial S ℚ) R₀ (H ^ K_max)) * p_b := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      dsimp [qb]
      rw [Polynomial.finset_sum_coeff]
      by_cases hj : j ∈ p_b.support
      · rw [Finset.sum_eq_single j]
        · simp only [Polynomial.coeff_monomial, ↓reduceIte, hj, ↓reduceDIte, map_mul, ← map_pow]
          rw [← hk_j j hj, ← mul_assoc, ← map_mul, ← pow_add]
          have hle : k_j j hj ≤ K_max := by
            have := Finset.le_sup (f := fun l => if hl : l ∈ p_b.support then k_j l hl else 0) hj
            dsimp only at this
            rwa [dif_pos hj] at this
          rw [Nat.sub_add_cancel hle]
        · intro l _ hlj; simp [Polynomial.coeff_monomial, hlj]
        · intro h; exact absurd hj h
      · rw [Finset.sum_eq_zero fun l hl => by
            have hlj : l ≠ j := fun h => hj (h ▸ hl)
            simp [Polynomial.coeff_monomial, hlj]]
        rw [Polynomial.not_mem_support_iff.mp hj, mul_zero, map_zero]
    refine ⟨qb, ?_, ?_⟩
    · intro h0
      rw [h0, Polynomial.map_zero] at hqb_map
      have hdeg := congrArg (fun p => p.coeff p_b.natDegree) hqb_map
      dsimp only at hdeg
      rw [Polynomial.coeff_zero, Polynomial.coeff_C_mul, hp_b_monic.coeff_natDegree, mul_one] at hdeg
      have hH_zero : H ^ K_max = 0 :=
        IsLocalization.injective R₀ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hH_ne))
          (by rw [map_zero]; exact hdeg.symm)
      exact hH_ne (pow_eq_zero hH_zero)
    · have hA₀_inj : Function.Injective (algebraMap A A₀) :=
        IsLocalization.injective A₀ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hHA_ne))
      apply hA₀_inj
      rw [Polynomial.hom_eval₂, map_zero]
      have hev : Polynomial.eval₂ ((algebraMap A A₀).comp evalS.toRingHom) (algebraMap A A₀ b) qb =
          Polynomial.eval₂ (algebraMap R₀ A₀) (algebraMap A A₀ b) (qb.map (algebraMap (MvPolynomial S ℚ) R₀)) := by
        rw [Polynomial.eval₂_map]
        congr 1; exact RingHom.ext fun u => (hιRA_mk u).symm
      rw [hev, hqb_map, Polynomial.eval₂_mul, hp_b_eval, mul_zero]
  obtain ⟨qb, hqb_ne, hqb_eval⟩ := hqb_exists
  have hind : ∀ n : ℕ, ∀ p_cur : Polynomial (MvPolynomial S ℚ),
      p_cur.natDegree ≤ n → p_cur ≠ 0 → Polynomial.eval₂ evalS.toRingHom b p_cur = 0 →
      ∃ c₀ : MvPolynomial S ℚ, c₀ ≠ 0 ∧ ∃ w : A, evalS c₀ = b * w := by
    intro n
    induction n with
    | zero =>
      intro p_cur hdeg hpne hpeval
      have hC : p_cur = Polynomial.C (p_cur.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      have hc_ne : p_cur.coeff 0 ≠ 0 := fun h0 => hpne (by rw [hC, h0, map_zero])
      rw [hC, Polynomial.eval₂_C] at hpeval
      exact absurd (hevalS_inj (by rw [map_zero]; exact hpeval)) hc_ne
    | succ n ih =>
      intro p_cur hdeg hpne hpeval
      by_cases hc0 : p_cur.coeff 0 = 0
      · have hdvd : Polynomial.X ∣ p_cur := Polynomial.X_dvd_iff.mpr hc0
        rcases hdvd with ⟨p', rfl⟩
        have hp'_ne : p' ≠ 0 := right_ne_zero_of_mul hpne
        have hdeg' : p'.natDegree ≤ n := by
          have := Polynomial.natDegree_X_mul hp'_ne
          omega
        have hpeval' : Polynomial.eval₂ evalS.toRingHom b p' = 0 := by
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_X] at hpeval
          exact (mul_eq_zero.mp hpeval).resolve_left hb_ne
        exact ih p' hdeg' hp'_ne hpeval'
      · refine ⟨p_cur.coeff 0, hc0, ?_⟩
        have hsplit : p_cur = Polynomial.C (p_cur.coeff 0) + Polynomial.X * p_cur.divX := by
          simpa [add_comm] using (Polynomial.X_mul_divX_add p_cur).symm
        rw [hsplit, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
          Polynomial.eval₂_X] at hpeval
        exact ⟨-Polynomial.eval₂ evalS.toRingHom b p_cur.divX, by linear_combination hpeval⟩
  exact hind qb.natDegree qb le_rfl hqb_ne hqb_eval

/-- Helper: if `z ≡ z₀ (mod p)` and `p` divides neither the common denominator `D_H` of `H`
nor the numerator of `H(z₀)`, then `H(z) ≠ 0`. -/
private lemma eval_ne_zero_of_congr_mod_prime {S : Type} [Fintype S]
    (H : MvPolynomial S ℚ) (z₀ z : S → ℤ) (p D_H : ℕ) (hp_prime : Nat.Prime p)
    (hz_congr : ∀ s : S, (p : ℤ) ∣ z s - z₀ s)
    (hDH_dvd : ∀ m ∈ H.support, (H.coeff m).den ∣ D_H)
    (hp_ndvd_DH : ¬ p ∣ D_H)
    (hp_ndvd_Hz0 : ¬ p ∣ (MvPolynomial.eval (fun s => (z₀ s : ℚ)) H).num.natAbs) :
    MvPolynomial.eval (fun s => (z s : ℚ)) H ≠ 0 := by
  classical
  intro h0
  have hcoeff_int : ∀ m ∈ H.support, ∃ num : ℤ, (D_H : ℚ) * H.coeff m = (num : ℚ) := fun m hm => by
    rcases hDH_dvd m hm with ⟨k, hk⟩
    refine ⟨(H.coeff m).num * (k : ℤ), ?_⟩
    have hden_ne : ((H.coeff m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have hq : ((H.coeff m).num : ℚ) = H.coeff m * ((H.coeff m).den : ℚ) :=
      (div_eq_iff hden_ne).mp (Rat.num_div_den (H.coeff m))
    linear_combination (k : ℚ) * hq.symm
  choose numH hnumH using hcoeff_int
  have hdiff_dvd : ∃ u : ℤ,
      (D_H : ℚ) * (MvPolynomial.eval (fun s => (z s : ℚ)) H -
        MvPolynomial.eval (fun s => (z₀ s : ℚ)) H) = ((p : ℤ) * u : ℚ) := by
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hterm : ∀ m ∈ H.support, ∃ u : ℤ,
        (D_H : ℚ) * (H.coeff m * ∏ s : S, (z s : ℚ) ^ m s -
          H.coeff m * ∏ s : S, (z₀ s : ℚ) ^ m s) = ((p : ℤ) * u : ℚ) := fun m hm => by
      have hprod_dvd : (p : ℤ) ∣ (∏ s : S, z s ^ m s - ∏ s : S, z₀ s ^ m s) := by
        have hgen : ∀ (t : Finset S),
            (p : ℤ) ∣ (∏ s ∈ t, z s ^ m s - ∏ s ∈ t, z₀ s ^ m s) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert s t hs ih =>
            rw [Finset.prod_insert hs, Finset.prod_insert hs]
            have hdec : z s ^ m s * ∏ x ∈ t, z x ^ m x - z₀ s ^ m s * ∏ x ∈ t, z₀ x ^ m x =
                (z s ^ m s - z₀ s ^ m s) * ∏ x ∈ t, z x ^ m x +
                  z₀ s ^ m s * (∏ x ∈ t, z x ^ m x - ∏ x ∈ t, z₀ x ^ m x) := by ring
            rw [hdec]
            refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_right ih _)
            exact dvd_trans (hz_congr s) (sub_dvd_pow_sub_pow (z s) (z₀ s) (m s))
        exact hgen Finset.univ
      rcases hprod_dvd with ⟨w, hw⟩
      refine ⟨numH m hm * w, ?_⟩
      have h1 : (D_H : ℚ) * (H.coeff m * ∏ s : S, (z s : ℚ) ^ m s -
          H.coeff m * ∏ s : S, (z₀ s : ℚ) ^ m s) =
          ((D_H : ℚ) * H.coeff m) *
            ((∏ s : S, z s ^ m s - ∏ s : S, z₀ s ^ m s : ℤ) : ℚ) := by
        push_cast; ring
      rw [h1, hnumH m hm, hw]; push_cast; ring
    choose u hu using hterm
    refine ⟨∑ m ∈ H.support.attach, u m.1 m.2, ?_⟩
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_attach H.support]
    refine Finset.sum_congr rfl fun x _ => ?_
    simpa [Int.cast_mul, Int.cast_natCast] using hu x.1 x.2
  rcases hdiff_dvd with ⟨u, hu⟩
  rw [h0, zero_sub, mul_neg] at hu
  set q0 := MvPolynomial.eval (fun s => (z₀ s : ℚ)) H
  have hden_ne : (q0.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
  have hmul := congrArg (fun x : ℚ => x * (q0.den : ℚ)) hu
  have hnum_eq : q0 * (q0.den : ℚ) = (q0.num : ℚ) :=
    ((div_eq_iff hden_ne).mp (Rat.num_div_den q0)).symm
  have hint_eq : -((D_H : ℤ) * q0.num) = (p : ℤ) * (u * (q0.den : ℤ)) :=
    Int.cast_injective (α := ℚ) (by
      push_cast
      linear_combination hmul + (D_H : ℚ) * hnum_eq)
  have hp_dvd_prod : (p : ℤ) ∣ (D_H : ℤ) * q0.num := ⟨-(u * q0.den), by linarith⟩
  have hp_dvd_nat : p ∣ D_H * q0.num.natAbs := by
    have := Int.natCast_dvd.mp hp_dvd_prod
    simpa [Int.natAbs_mul] using this
  rcases hp_prime.dvd_mul.mp hp_dvd_nat with h1 | h2
  · exact hp_ndvd_DH h1
  · exact hp_ndvd_Hz0 h2

/-- Helper: quotient `A₀` by a maximal ideal `Mtilde` lying over `ker ψz`, yielding an opaque
char-0 field `L` with surjection `qL : A₀ →+* L` satisfying `qL ∘ algebraMap = algebraMap ℚ L ∘ ψz`. -/
private lemma field_hom_of_maximal_ideal {R₀ A₀ : Type} [CommRing R₀] [CommRing A₀] [Algebra R₀ A₀]
    (ψz : R₀ →+* ℚ) (ιQ : ℚ →+* R₀) (hψz_ιQ : ∀ c : ℚ, ψz (ιQ c) = c)
    (Mtilde : Ideal A₀) (hMtilde_max : Mtilde.IsMaximal)
    (hMtilde_over : Ideal.comap (algebraMap R₀ A₀) Mtilde = RingHom.ker ψz) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (qL : A₀ →+* L),
      Function.Surjective qL ∧
      (∀ u : R₀, qL (algebraMap R₀ A₀ u) = algebraMap ℚ L (ψz u)) := by
  haveI : Mtilde.IsMaximal := hMtilde_max
  letI : Field (A₀ ⧸ Mtilde) := Ideal.Quotient.field Mtilde
  let qL : A₀ →+* A₀ ⧸ Mtilde := Ideal.Quotient.mk Mtilde
  have hchar : CharZero (A₀ ⧸ Mtilde) := ⟨fun n₁ n₂ hn => by
    have hmem : ((n₁ : R₀) - (n₂ : R₀)) ∈ RingHom.ker ψz := by
      rw [← hMtilde_over]
      change algebraMap R₀ A₀ ((n₁ : R₀) - (n₂ : R₀)) ∈ Mtilde
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change qL (algebraMap R₀ A₀ ((n₁ : R₀) - (n₂ : R₀))) = 0
      rw [RingHom.map_sub, RingHom.map_sub, map_natCast, map_natCast,
        map_natCast, map_natCast, sub_eq_zero]
      exact hn
    have hq : ψz ((n₁ : R₀) - (n₂ : R₀)) = 0 := hmem
    rw [RingHom.map_sub, map_natCast, map_natCast, sub_eq_zero] at hq
    exact Nat.cast_injective hq⟩
  haveI : CharZero (A₀ ⧸ Mtilde) := hchar
  have hQ_to_L : ∀ c : ℚ, qL (algebraMap R₀ A₀ (ιQ c)) = algebraMap ℚ (A₀ ⧸ Mtilde) c := fun c =>
    RingHom.congr_fun (RingHom.ext_rat (qL.comp ((algebraMap R₀ A₀).comp ιQ)) (algebraMap ℚ (A₀ ⧸ Mtilde))) c
  have hR₀_to_L : ∀ u : R₀, qL (algebraMap R₀ A₀ u) = algebraMap ℚ (A₀ ⧸ Mtilde) (ψz u) := fun u => by
    have hdiff : u - ιQ (ψz u) ∈ RingHom.ker ψz := by
      change ψz (u - ιQ (ψz u)) = 0
      rw [RingHom.map_sub, hψz_ιQ, sub_self]
    have hmem : algebraMap R₀ A₀ (u - ιQ (ψz u)) ∈ Mtilde := by
      rw [← hMtilde_over] at hdiff; exact hdiff
    have h0 : qL (algebraMap R₀ A₀ (u - ιQ (ψz u))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [RingHom.map_sub, RingHom.map_sub, sub_eq_zero] at h0
    rw [h0, hQ_to_L]
  exact ⟨A₀ ⧸ Mtilde, inferInstance, hchar, qL, Ideal.Quotient.mk_surjective, hR₀_to_L⟩

/-- Helper: given `evalS : ℚ[S] → A` injective, `A[1/H]` finite over `ℚ[S][1/H]` of rank ≤ `N₀`,
and `z : S → ℤ` with `H(z) ≠ 0`, produce a number field `L` of degree `≤ N₀` and a ring hom
`φ : A →+* L` with maximal kernel extending `eval z : ℚ[S] → ℚ`. -/
private lemma exists_field_hom_from_localization {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    {r : ℕ} (a : Fin r → A) (hπA_surj : Function.Surjective (MvPolynomial.aeval (R := ℚ) a))
    (S : Finset (Fin r))
    (hevalS_inj : Function.Injective (MvPolynomial.aeval (R := ℚ) (fun s : S => a s.1)))
    (q : Fin r → Polynomial (MvPolynomial S ℚ))
    (hq_eval : ∀ i : Fin r, Polynomial.eval₂ (MvPolynomial.aeval (R := ℚ) (fun s : S => a s.1)).toRingHom (a i) (q i) = 0)
    (H : MvPolynomial S ℚ) (hH_eq : H = ∏ i : Fin r, (q i).leadingCoeff) (hH_ne : H ≠ 0)
    (z : S → ℤ) (hHz_ne : MvPolynomial.eval (fun s => (z s : ℚ)) H ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : FiniteDimensional ℚ L) (φ : A →+* L),
      Module.finrank ℚ L ≤ (∏ i : Fin r, ((q i).natDegree + 1)) ∧
      (RingHom.ker φ).IsMaximal ∧
      ∀ u : MvPolynomial S ℚ,
        φ (MvPolynomial.aeval (R := ℚ) (fun s : S => a s.1) u) =
          algebraMap ℚ L (MvPolynomial.eval (fun s => (z s : ℚ)) u) := by
  classical
  let evalS : MvPolynomial S ℚ →ₐ[ℚ] A := MvPolynomial.aeval (fun s : S => a s.1)
  let H_A : A := evalS H
  have hHA_ne : H_A ≠ 0 := fun h0 => hH_ne (hevalS_inj (by rw [map_zero]; exact h0))
  let R₀ := Localization.Away H
  let A₀ := Localization.Away H_A
  have hH_unit : IsUnit (algebraMap A A₀ (evalS H)) := IsLocalization.Away.algebraMap_isUnit H_A
  let ιRA : R₀ →+* A₀ :=
    IsLocalization.Away.lift (S := R₀) (g := (algebraMap A A₀).comp evalS.toRingHom) H hH_unit
  letI : Algebra R₀ A₀ := ιRA.toAlgebra
  have hιRA_mk : ∀ u : MvPolynomial S ℚ,
      algebraMap R₀ A₀ (algebraMap (MvPolynomial S ℚ) R₀ u) = algebraMap A A₀ (evalS u) := fun u =>
    IsLocalization.Away.lift_eq H hH_unit u
  let monoms : (∀ i : Fin r, Fin ((q i).natDegree + 1)) → A₀ :=
    fun e => ∏ i : Fin r, (algebraMap A A₀ (a i)) ^ (e i).1
  let spanM : Submodule R₀ A₀ := Submodule.span R₀ (Set.range monoms)
  have hspan_top : spanM = ⊤ :=
    localization_span_monoms_eq_top a hπA_surj S q hq_eval H hH_eq
  haveI hA₀_fin : Module.Finite R₀ A₀ :=
    ⟨⟨Finset.univ.image monoms, by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_top⟩⟩
  haveI hA₀_int : Algebra.IsIntegral R₀ A₀ := Algebra.IsIntegral.of_finite R₀ A₀
  let evz : MvPolynomial S ℚ →+* ℚ := MvPolynomial.eval (fun s => (z s : ℚ))
  have hHz_unit : IsUnit (evz H) := isUnit_iff_ne_zero.mpr hHz_ne
  let ψz : R₀ →+* ℚ := IsLocalization.Away.lift H hHz_unit
  let ιQ : ℚ →+* R₀ := (algebraMap (MvPolynomial S ℚ) R₀).comp MvPolynomial.C
  have hψz_ιQ : ∀ c : ℚ, ψz (ιQ c) = c := fun c => by
    dsimp [ιQ, ψz]
    rw [IsLocalization.Away.lift_eq]; simp [evz]
  have hψz_surj : Function.Surjective ψz := fun c => ⟨ιQ c, hψz_ιQ c⟩
  let M₀ : Ideal R₀ := RingHom.ker ψz
  have hfield : IsField (R₀ ⧸ M₀) :=
    (RingHom.quotientKerEquivOfSurjective hψz_surj).toMulEquiv.isField ℚ (Field.toIsField ℚ)
  haveI hM₀_max : M₀.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient M₀).mpr hfield
  have hR₀_inj : Function.Injective (algebraMap R₀ A₀) := by
    intro x₁ x₂ heq
    obtain ⟨u₁, s₁, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers H) x₁
    obtain ⟨u₂, s₂, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers H) x₂
    have h1 : algebraMap (MvPolynomial S ℚ) R₀ s₁.1 * IsLocalization.mk' R₀ u₁ s₁ =
        algebraMap (MvPolynomial S ℚ) R₀ u₁ := IsLocalization.mk'_spec' R₀ u₁ s₁
    have h2 : algebraMap (MvPolynomial S ℚ) R₀ s₂.1 * IsLocalization.mk' R₀ u₂ s₂ =
        algebraMap (MvPolynomial S ℚ) R₀ u₂ := IsLocalization.mk'_spec' R₀ u₂ s₂
    have hmul : algebraMap R₀ A₀ (algebraMap (MvPolynomial S ℚ) R₀ (s₂.1 * u₁)) =
        algebraMap R₀ A₀ (algebraMap (MvPolynomial S ℚ) R₀ (s₁.1 * u₂)) := by
      rw [RingHom.map_mul (algebraMap (MvPolynomial S ℚ) R₀),
        RingHom.map_mul (algebraMap (MvPolynomial S ℚ) R₀), ← h1, ← h2]
      simp only [map_mul, heq]; ring
    rw [hιRA_mk, hιRA_mk] at hmul
    have hA₀_inj : Function.Injective (algebraMap A A₀) :=
      IsLocalization.injective A₀ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hHA_ne))
    have hu_eq : s₂.1 * u₁ = s₁.1 * u₂ := hevalS_inj (hA₀_inj hmul)
    have hR₀_mul : algebraMap (MvPolynomial S ℚ) R₀ s₂.1 *
        (algebraMap (MvPolynomial S ℚ) R₀ s₁.1 * IsLocalization.mk' R₀ u₁ s₁) =
        algebraMap (MvPolynomial S ℚ) R₀ s₁.1 *
        (algebraMap (MvPolynomial S ℚ) R₀ s₂.1 * IsLocalization.mk' R₀ u₂ s₂) := by
      rw [h1, h2, ← map_mul, ← map_mul, hu_eq]
    have hu1 : IsUnit (algebraMap (MvPolynomial S ℚ) R₀ s₁.1) := IsLocalization.map_units R₀ s₁
    have hu2 : IsUnit (algebraMap (MvPolynomial S ℚ) R₀ s₂.1) := IsLocalization.map_units R₀ s₂
    exact hu1.mul_left_cancel (hu2.mul_left_cancel (by linear_combination hR₀_mul))
  obtain ⟨Mtilde, hMtilde_max, hMtilde_over⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := R₀) (S := A₀) M₀ (fun x hx => by
      have hx0 : x = 0 := hR₀_inj (by rw [map_zero]; exact hx)
      rw [hx0]; exact M₀.zero_mem)
  obtain ⟨L, _, _, qL, hqL_surj, hR₀_to_L⟩ :=
    field_hom_of_maximal_ideal ψz ιQ hψz_ιQ Mtilde hMtilde_max hMtilde_over
  let φ : A →+* L := qL.comp (algebraMap A A₀)
  have hL_span : Submodule.span ℚ (Set.range (fun e => qL (monoms e))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨w, rfl⟩ := hqL_surj y
    have hw : w ∈ spanM := by rw [hspan_top]; trivial
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ hx₁ hx₂ => by rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂)
      (fun c x _ hx => by
        rw [Algebra.smul_def, map_mul, hR₀_to_L, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hx) hw
    rintro _ ⟨e, rfl⟩
    exact Submodule.subset_span ⟨e, rfl⟩
  haveI hL_fin : FiniteDimensional ℚ L :=
    ⟨⟨Finset.univ.image (fun e => qL (monoms e)), by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hL_span⟩⟩
  have hL_dim : Module.finrank ℚ L ≤ (∏ i : Fin r, ((q i).natDegree + 1)) := by
    have hle := finrank_span_le_card (R := ℚ) (Set.range (fun e => qL (monoms e)))
    rw [hL_span, finrank_top] at hle
    refine le_trans hle ?_
    rw [Set.toFinset_card]
    have hcard : Fintype.card (Set.range (fun e => qL (monoms e))) ≤
        Fintype.card (∀ i : Fin r, Fin ((q i).natDegree + 1)) :=
      Fintype.card_range_le (fun e => qL (monoms e))
    simpa [Fintype.card_pi, Fintype.card_fin] using hcard
  let m : Ideal A := RingHom.ker φ
  have hm_max : m.IsMaximal := by
    have hφ_Q : ∀ c : ℚ, φ (algebraMap ℚ A c) = algebraMap ℚ L c := fun c =>
      RingHom.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ A)) (algebraMap ℚ L)) c
    let φAlg : A →ₐ[ℚ] L := { φ with commutes' := hφ_Q }
    let R_im : Subalgebra ℚ L := φAlg.range
    haveI : FiniteDimensional ℚ R_im :=
      Module.Finite.of_injective R_im.val.toLinearMap Subtype.val_injective
    have hR_im_field : IsField R_im :=
      { exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {x} hx => by
          let mulX : R_im →ₗ[ℚ] R_im := LinearMap.mulLeft ℚ x
          have hinj : Function.Injective mulX := fun y₁ y₂ h =>
            Subtype.ext (mul_left_cancel₀ (fun h0 => hx (Subtype.ext h0)) (congrArg Subtype.val h))
          have hsurj : Function.Surjective mulX := LinearMap.surjective_of_injective hinj
          obtain ⟨y, hy⟩ := hsurj 1
          exact ⟨y, by simpa [mulX] using hy⟩ }
    have hm_eq : RingHom.ker φAlg.rangeRestrict.toRingHom = m := by
      ext x; simp [m, φAlg, Subtype.ext_iff]
    let e_quot : (A ⧸ RingHom.ker φAlg.rangeRestrict.toRingHom) ≃+* R_im :=
      RingHom.quotientKerEquivOfSurjective (f := φAlg.rangeRestrict.toRingHom)
        (fun y => by rcases y.2 with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩)
    have hquot_field : IsField (A ⧸ RingHom.ker φAlg.rangeRestrict.toRingHom) :=
      e_quot.toMulEquiv.isField R_im hR_im_field
    rw [hm_eq] at hquot_field
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mpr hquot_field
  have hφ_evalS : ∀ u : MvPolynomial S ℚ, φ (evalS u) = algebraMap ℚ L (evz u) := fun u => by
    change qL (algebraMap A A₀ (evalS u)) = _
    rw [← hιRA_mk u, hR₀_to_L, IsLocalization.Away.lift_eq]
  exact ⟨L, inferInstance, inferInstance, hL_fin, φ, hL_dim, hm_max, hφ_evalS⟩

/-- Helper: under the valuation `v` above `p`, verify `v (φ (a i)) ≤ 1` for all `i`. -/
private lemma val_gens_le_one_of_localization {A L : Type} [CommRing A] [Algebra ℚ A]
    [Field L] [CharZero L]
    {r : ℕ} (a : Fin r → A) (S : Finset (Fin r))
    (q : Fin r → Polynomial (MvPolynomial S ℚ))
    (hq_eval : ∀ i : Fin r, Polynomial.eval₂ (MvPolynomial.aeval (R := ℚ) (fun s : S => a s.1)).toRingHom (a i) (q i) = 0)
    (H : MvPolynomial S ℚ) (hH_eq : H = ∏ i : Fin r, (q i).leadingCoeff)
    (z₀ z : S → ℤ) (p : ℕ) (hp_prime : Nat.Prime p)
    (hz_congr : ∀ s : S, (p : ℤ) ∣ z s - z₀ s)
    (hp_ndvd_Dq : ∀ (i : Fin r) (j : ℕ), j ∈ (q i).support → ∀ (d : S →₀ ℕ), d ∈ ((q i).coeff j).support → ¬ p ∣ (((q i).coeff j).coeff d).den)
    (hp_ndvd_DH : ∀ d ∈ H.support, ¬ p ∣ (H.coeff d).den)
    (hp_ndvd_Hz0 : ¬ p ∣ (MvPolynomial.eval (fun s => (z₀ s : ℚ)) H).num.natAbs)
    (φ : A →+* L)
    (hφ_evalS : ∀ u : MvPolynomial S ℚ,
      φ (MvPolynomial.aeval (R := ℚ) (fun s : S => a s.1) u) =
        algebraMap ℚ L (MvPolynomial.eval (fun s => (z s : ℚ)) u))
    (v : Valuation L ZVal) (e : ℕ) (he_pos : 1 ≤ e)
    (hvp_eq : v (p : L) = zVal (-(e : ℤ))) (hvint : ∀ n : ℤ, v (n : L) ≤ 1) :
    ∀ i : Fin r, v (φ (a i)) ≤ 1 := by
  classical
  let evz : MvPolynomial S ℚ →+* ℚ := MvPolynomial.eval (fun s => (z s : ℚ))
  have hrat_val : ∀ (q_r : ℚ), ¬ p ∣ q_r.den → v (algebraMap ℚ L q_r) ≤ 1 := fun q_r hndvd => by
    have hqeq : algebraMap ℚ L q_r = (q_r.num : L) / (q_r.den : L) := by
      have h := congrArg (algebraMap ℚ L) (Rat.num_div_den q_r).symm
      simpa [map_div₀] using h
    rw [hqeq, map_div₀, val_natCast_eq_one_of_not_dvd v hp_prime he_pos hvp_eq hvint hndvd, div_one]
    exact hvint q_r.num
  have hHz_val : v (algebraMap ℚ L (evz H)) = 1 := by
    have hv_z0 : v (algebraMap ℚ L (MvPolynomial.eval (fun s => (z₀ s : ℚ)) H)) = 1 := by
      set q0 := MvPolynomial.eval (fun s => (z₀ s : ℚ)) H
      have hq0_le : v (algebraMap ℚ L q0) ≤ 1 := by
        dsimp [q0]
        rw [MvPolynomial.eval_eq', map_sum]
        refine val_sum_le v _ _ 1 fun d hd => ?_
        rw [map_mul, map_mul, map_prod, map_prod]
        refine mul_le_one' (hrat_val (H.coeff d) (hp_ndvd_DH d hd)) ?_
        refine Finset.prod_le_one' fun s _ => by rw [map_pow, map_pow]; exact pow_le_one' (by simpa using hvint (z₀ s)) _
      have hq0_num : v (algebraMap ℚ L q0) = (v (q0.num : L)) / (v (q0.den : L)) := by
        have h := congrArg (fun x => v (algebraMap ℚ L x)) (Rat.num_div_den q0).symm
        simpa [map_div₀] using h
      have hnum1 : v (q0.num : L) = 1 :=
        val_intCast_eq_one_of_not_dvd v hp_prime he_pos hvp_eq hvint hp_ndvd_Hz0
      have hden_le : v (q0.den : L) ≤ 1 := by simpa using hvint q0.den
      have hden_ne : v (q0.den : L) ≠ 0 :=
        mt v.zero_iff.mp (Nat.cast_ne_zero.mpr (Rat.den_pos _).ne')
      have hge1 : 1 ≤ v (algebraMap ℚ L q0) := by
        rw [hq0_num, hnum1, one_div]
        have h1 := mul_le_mul_right' hden_le (v (q0.den : L))⁻¹
        rwa [mul_inv_cancel₀ hden_ne, one_mul] at h1
      exact le_antisymm hq0_le hge1
    have hdiff_lt : v (algebraMap ℚ L (evz H) - algebraMap ℚ L (MvPolynomial.eval (fun s => (z₀ s : ℚ)) H)) < 1 := by
      have hsub_le : v (algebraMap ℚ L (evz H) - algebraMap ℚ L (MvPolynomial.eval (fun s => (z₀ s : ℚ)) H)) ≤
          zVal (-(e : ℤ)) := by
        dsimp [evz]
        rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq',
          map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine val_sum_le v _ _ _ fun d hd => ?_
        rw [map_mul, map_mul, ← mul_sub, map_mul]
        have hc : v (algebraMap ℚ L (H.coeff d)) ≤ 1 := hrat_val (H.coeff d) (hp_ndvd_DH d hd)
        have hprod : v (algebraMap ℚ L (∏ s : S, (z s : ℚ) ^ d s) -
            algebraMap ℚ L (∏ s : S, (z₀ s : ℚ) ^ d s)) ≤ zVal (-(e : ℤ)) := by
          have hgen : ∀ t : Finset S,
              v (algebraMap ℚ L (∏ s ∈ t, (z s : ℚ) ^ d s) -
                algebraMap ℚ L (∏ s ∈ t, (z₀ s : ℚ) ^ d s)) ≤ zVal (-(e : ℤ)) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp
            | @insert s t hs ih =>
              rw [Finset.prod_insert hs, Finset.prod_insert hs, map_mul, map_mul]
              have hdec : algebraMap ℚ L ((z s : ℚ) ^ d s) * algebraMap ℚ L (∏ x ∈ t, (z x : ℚ) ^ d x) -
                  algebraMap ℚ L ((z₀ s : ℚ) ^ d s) * algebraMap ℚ L (∏ x ∈ t, (z₀ x : ℚ) ^ d x) =
                  (algebraMap ℚ L ((z s : ℚ) ^ d s) - algebraMap ℚ L ((z₀ s : ℚ) ^ d s)) *
                    algebraMap ℚ L (∏ x ∈ t, (z x : ℚ) ^ d x) +
                  algebraMap ℚ L ((z₀ s : ℚ) ^ d s) *
                    (algebraMap ℚ L (∏ x ∈ t, (z x : ℚ) ^ d x) - algebraMap ℚ L (∏ x ∈ t, (z₀ x : ℚ) ^ d x)) := by ring
              rw [hdec]
              refine le_trans (v.map_add _ _) (max_le ?_ ?_)
              · rw [map_mul]
                have h1 : v (algebraMap ℚ L (∏ x ∈ t, (z x : ℚ) ^ d x)) ≤ 1 := by
                  rw [map_prod, map_prod]
                  refine Finset.prod_le_one' fun x _ => by rw [map_pow, map_pow]; exact pow_le_one' (by simpa using hvint (z x)) _
                have hpow_dvd : (p : ℤ) ∣ (z s ^ d s - z₀ s ^ d s) :=
                  dvd_trans (hz_congr s) (sub_dvd_pow_sub_pow (z s) (z₀ s) (d s))
                rcases hpow_dvd with ⟨k, hk⟩
                have hpow_le : v (algebraMap ℚ L ((z s : ℚ) ^ d s) - algebraMap ℚ L ((z₀ s : ℚ) ^ d s)) ≤
                    zVal (-(e : ℤ)) := by
                  have hkeq : algebraMap ℚ L ((z s : ℚ) ^ d s) - algebraMap ℚ L ((z₀ s : ℚ) ^ d s) =
                      (p : L) * (k : L) := by
                    have := congrArg (Int.cast (R := L)) hk
                    simpa [map_pow, map_intCast, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast] using this
                  rw [hkeq, map_mul, hvp_eq]
                  exact le_trans (mul_le_mul_left' (hvint k) _) (by rw [mul_one])
                exact le_trans (mul_le_mul' hpow_le h1) (by rw [mul_one])
              · rw [map_mul]
                have h2 : v (algebraMap ℚ L ((z₀ s : ℚ) ^ d s)) ≤ 1 := by
                  rw [map_pow, map_pow]; exact pow_le_one' (by simpa using hvint (z₀ s)) _
                exact le_trans (mul_le_mul' h2 ih) (by rw [one_mul])
          exact hgen Finset.univ
        exact le_trans (mul_le_mul' hc hprod) (by rw [one_mul])
      exact lt_of_le_of_lt hsub_le (by rw [← zVal_zero, zVal_lt_zVal]; omega)
    have heq_sum : algebraMap ℚ L (evz H) =
        (algebraMap ℚ L (evz H) - algebraMap ℚ L (MvPolynomial.eval (fun s => (z₀ s : ℚ)) H)) +
          algebraMap ℚ L (MvPolynomial.eval (fun s => (z₀ s : ℚ)) H) := by ring
    rw [heq_sum, v.map_add_eq_of_lt_right (by rw [hv_z0]; exact hdiff_lt), hv_z0]
  have hqi_val : ∀ (i : Fin r) (j : ℕ), v (algebraMap ℚ L (evz ((q i).coeff j))) ≤ 1 := by
    intro i j
    by_cases hj : j ∈ (q i).support
    · dsimp [evz]; rw [MvPolynomial.eval_eq', map_sum]
      refine val_sum_le v _ _ 1 fun d hd => ?_
      rw [map_mul, map_mul, map_prod, map_prod]
      refine mul_le_one' (hrat_val (((q i).coeff j).coeff d) (hp_ndvd_Dq i j hj d hd)) ?_
      refine Finset.prod_le_one' fun s _ => by rw [map_pow, map_pow]; exact pow_le_one' (by simpa using hvint (z s)) _
    · rw [Polynomial.not_mem_support_iff.mp hj, map_zero, map_zero, map_zero]; exact WithZero.zero_le 1
  have hlc_val : ∀ i : Fin r, v (algebraMap ℚ L (evz (q i).leadingCoeff)) = 1 := by
    intro i
    have hle : v (algebraMap ℚ L (evz (q i).leadingCoeff)) ≤ 1 := hqi_val i (q i).natDegree
    have hprod1 : ∏ j : Fin r, v (algebraMap ℚ L (evz (q j).leadingCoeff)) = 1 := by
      rw [← map_prod, ← map_prod, ← map_prod, ← hH_eq]; exact hHz_val
    refine le_antisymm hle ?_
    by_contra hlt; push_neg at hlt
    have hrest : ∏ j ∈ Finset.univ.erase i, v (algebraMap ℚ L (evz (q j).leadingCoeff)) ≤ 1 :=
      Finset.prod_le_one' fun j _ => hqi_val j (q j).natDegree
    have hprod_lt : ∏ j : Fin r, v (algebraMap ℚ L (evz (q j).leadingCoeff)) < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc v (algebraMap ℚ L (evz (q i).leadingCoeff)) *
              ∏ j ∈ Finset.univ.erase i, v (algebraMap ℚ L (evz (q j).leadingCoeff))
          ≤ v (algebraMap ℚ L (evz (q i).leadingCoeff)) * 1 := mul_le_mul_left' hrest _
        _ = v (algebraMap ℚ L (evz (q i).leadingCoeff)) := mul_one _
        _ < 1 := hlt
    rw [hprod1] at hprod_lt
    exact lt_irrefl 1 hprod_lt
  intro i
  let qi_L : Polynomial L := (q i).map ((algebraMap ℚ L).comp evz)
  have hqi_eval : qi_L.eval (φ (a i)) = 0 := by
    have h1 := congrArg φ (hq_eval i)
    rw [Polynomial.hom_eval₂, map_zero] at h1
    rw [Polynomial.eval_map]
    have hcomp : φ.comp (MvPolynomial.aeval (R := ℚ) (fun s : S => a s.1)).toRingHom =
        (algebraMap ℚ L).comp evz := RingHom.ext hφ_evalS
    rwa [← hcomp]
  have hqi_deg : qi_L.natDegree = (q i).natDegree := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map]
    intro h0
    have hv := hlc_val i
    change v (((algebraMap ℚ L).comp evz) ((q i).coeff (q i).natDegree)) = 1 at hv
    rw [h0, map_zero] at hv
    exact zero_ne_one hv
  have hqi_lead : v qi_L.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hqi_deg, Polynomial.coeff_map]
    exact hlc_val i
  exact val_le_one_of_poly_eq_zero v hqi_eval
    (fun j => by rw [Polynomial.coeff_map]; exact hqi_val i j) hqi_lead

end

end FATE_X_98_Helpers

/--
If $K$ be a number field, $A$ be a finite-type $K$-algebra, $f : A \to A$ be an endomorphism.
If $A$ is a domain and $f$ is not of finite order, then there exists a maximal ideal $m \subset A$
such that for all $n \in \mathbb{N}_+$, $f^{-n}(m) \ne m$.
-/
theorem exists_maximal_ideal_not_in_finite_order {K A : Type} [Field K] [NumberField K] [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] {f : A →ₐ[K] A} (hf : ∀ n > 0, f ^ n ≠ 1) :
    ∃ m : Ideal A, m.IsMaximal ∧ ∀ n > 0, m.comap (f ^ n) ≠ m := by
  classical
  -- Step 1: `A` is a finite-type `ℚ`-algebra
  letI : Algebra ℚ A := ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra
  haveI : IsScalarTower ℚ K A := IsScalarTower.of_algebraMap_eq' rfl
  have hft_QK : Algebra.FiniteType ℚ K := by
    let bK := Module.finBasis ℚ K
    refine ⟨⟨Finset.univ.image bK, eq_top_iff.mpr fun x _ => ?_⟩⟩
    rw [← bK.sum_repr x]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ ?_ _
    exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem bK (Finset.mem_univ i)))
  haveI : Algebra.FiniteType ℚ A := Algebra.FiniteType.trans hft_QK inferInstance
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ A).injective
  obtain ⟨s_gen, hs_gen⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  let r := s_gen.card
  let a : Fin r → A := fun i => (s_gen.equivFin.symm i).1
  have ha_gen : Algebra.adjoin ℚ (Set.range a) = ⊤ := by
    have hrange : Set.range a = (s_gen : Set A) := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact (s_gen.equivFin.symm i).2
      · intro hx; exact ⟨s_gen.equivFin ⟨x, hx⟩, by simp [a]⟩
    rw [hrange, hs_gen]
  let πA : MvPolynomial (Fin r) ℚ →ₐ[ℚ] A := MvPolynomial.aeval a
  have hπA_surj : Function.Surjective πA := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← ha_gen, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, by simp [πA]⟩
  -- Express `f (a i) = πA (P i)` for polynomials `P : Fin r → MvPolynomial (Fin r) ℚ`
  choose P hP using fun i : Fin r => hπA_surj (f (a i))
  -- Step 2: Pick a maximal algebraically independent subset `S ⊆ Fin r`
  let Indep : Finset (Fin r) → Prop := fun T => AlgebraicIndependent ℚ (fun i : T => a i)
  have hIndep_empty : Indep ∅ := by
    intro p₁ p₂ heq
    have hC : ∀ p : MvPolynomial ↥(∅ : Finset (Fin r)) ℚ,
        p = MvPolynomial.C (MvPolynomial.constantCoeff p) := fun p => by
      ext d
      have hd : d = 0 := by ext i; exact False.elim (Finset.not_mem_empty i.1 i.2)
      subst hd; rw [MvPolynomial.coeff_C, if_pos rfl]; rfl
    rw [hC p₁, hC p₂] at heq ⊢
    simp only [MvPolynomial.aeval_C] at heq
    exact congrArg MvPolynomial.C ((algebraMap ℚ A).injective heq)
  let goodSets : Finset (Finset (Fin r)) := Finset.univ.filter Indep
  have hgood_ne : goodSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIndep_empty⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image goodSets Finset.card hgood_ne
  have hS_indep : Indep S := (Finset.mem_filter.mp hS_mem).2
  let t : S → A := fun s => a s.1
  let evalS : MvPolynomial S ℚ →ₐ[ℚ] A := MvPolynomial.aeval t
  have hevalS_inj : Function.Injective evalS := hS_indep
  -- Step 3: For each `i : Fin r`, find a nonzero polynomial `q i : Polynomial (MvPolynomial S ℚ)` vanishing at `a i`
  have hq_exists : ∀ i : Fin r, ∃ q : Polynomial (MvPolynomial S ℚ),
      q ≠ 0 ∧ Polynomial.eval₂ evalS.toRingHom (a i) q = 0 := by
    intro i
    by_cases hi : i ∈ S
    · refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.X ⟨i, hi⟩), ?_, ?_⟩
      · intro h0
        have := congrArg (fun p => Polynomial.coeff p 1) h0
        simp at this
      · simp [evalS, t]
    · have hnot : ¬ Indep (insert i S) := by
        intro hind
        have hmem : insert i S ∈ goodSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩
        have hle := hS_max (insert i S) hmem
        rw [Finset.card_insert_of_not_mem hi] at hle
        omega
      have hnot_inj : ¬ Function.Injective (MvPolynomial.aeval (R := ℚ) (fun j : ↥(insert i S) => a j.1)) := hnot
      rw [injective_iff_map_eq_zero] at hnot_inj
      push_neg at hnot_inj
      rcases hnot_inj with ⟨Q, hQ_zero, hQ_ne⟩
      -- Identify `insert i S ≃ Option S` sending `⟨i, _⟩ ↦ none`, `⟨s, _⟩ ↦ some s`
      let e_ins : ↥(insert i S) ≃ Option S :=
        { toFun := fun j => if hj : j.1 = i then none else some ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩
          invFun := fun o => match o with
            | none => ⟨i, Finset.mem_insert_self i S⟩
            | some s => ⟨s.1, Finset.mem_insert_of_mem s.2⟩
          left_inv := fun j => by
            by_cases hj : j.1 = i
            · simp [hj]; exact Subtype.ext hj.symm
            · simp [hj]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some s =>
              have hne : s.1 ≠ i := fun h => hi (h ▸ s.2)
              simp [hne] }
      let q : Polynomial (MvPolynomial S ℚ) :=
        MvPolynomial.optionEquivLeft ℚ S (MvPolynomial.rename e_ins Q)
      refine ⟨q, ?_, ?_⟩
      · intro h0
        apply hQ_ne
        have h1 : MvPolynomial.rename e_ins Q = 0 :=
          (MvPolynomial.optionEquivLeft ℚ S).injective (by rw [map_zero]; exact h0)
        exact (MvPolynomial.renameEquiv ℚ e_ins).injective (by rw [map_zero]; exact h1)
      · have heval_eq : ∀ R : MvPolynomial (Option S) ℚ,
            Polynomial.eval₂ evalS.toRingHom (a i) (MvPolynomial.optionEquivLeft ℚ S R) =
              MvPolynomial.aeval (fun o : Option S => match o with | none => a i | some s => a s.1) R := by
          intro R
          induction R using MvPolynomial.induction_on with
          | h_C c => simp [MvPolynomial.optionEquivLeft, evalS]
          | h_add u v hu hv => simp only [map_add, Polynomial.eval₂_add, hu, hv]
          | h_X u o hu =>
            cases o with
            | none =>
              simp only [map_mul, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_mul,
                Polynomial.eval₂_X, MvPolynomial.aeval_X, hu]
            | some s =>
              simp only [map_mul, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_mul,
                Polynomial.eval₂_C, MvPolynomial.aeval_X, hu]
              simp [evalS, t]
        rw [heval_eq]
        have hren : MvPolynomial.aeval (fun o : Option S => match o with | none => a i | some s => a s.1)
            (MvPolynomial.rename e_ins Q) = MvPolynomial.aeval (fun j : ↥(insert i S) => a j.1) Q := by
          rw [MvPolynomial.aeval_rename]
          congr 1; ext j
          by_cases hj : j.1 = i
          · simp [e_ins, hj]
          · simp [e_ins, hj]
        rw [hren]
        exact hQ_zero
  choose q hq_ne hq_eval using hq_exists
  -- Step 4: Set `H = ∏ i, q_i.leadingCoeff`, localize at `H`, show `A₀` is finite over `R₀` of rank ≤ `N₀`
  let H : MvPolynomial S ℚ := ∏ i : Fin r, (q i).leadingCoeff
  have hH_ne : H ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.leadingCoeff_ne_zero.mpr (hq_ne i)
  let H_A : A := evalS H
  have hHA_ne : H_A ≠ 0 := fun h0 => hH_ne (hevalS_inj (by rw [map_zero]; exact h0))
  let R₀ := Localization.Away H
  let A₀ := Localization.Away H_A
  -- Ring hom `ιRA : R₀ →+* A₀` extending `evalS`
  have hH_unit : IsUnit (algebraMap A A₀ (evalS H)) := IsLocalization.Away.algebraMap_isUnit H_A
  let ιRA : R₀ →+* A₀ :=
    IsLocalization.Away.lift (S := R₀) (g := (algebraMap A A₀).comp evalS.toRingHom) H hH_unit
  letI : Algebra R₀ A₀ := ιRA.toAlgebra
  have hιRA_mk : ∀ u : MvPolynomial S ℚ,
      algebraMap R₀ A₀ (algebraMap (MvPolynomial S ℚ) R₀ u) = algebraMap A A₀ (evalS u) := fun u =>
    IsLocalization.Away.lift_eq H hH_unit u
  -- Show `A₀` is spanned over `R₀` by the `N₀ := ∏ i, ((q i).natDegree + 1)` monomials
  let N₀ : ℕ := ∏ i : Fin r, ((q i).natDegree + 1)
  have hN₀_pos : 1 ≤ N₀ := Finset.prod_pos fun i _ => Nat.succ_pos _
  let monoms : (∀ i : Fin r, Fin ((q i).natDegree + 1)) → A₀ :=
    fun e => ∏ i : Fin r, (algebraMap A A₀ (a i)) ^ (e i).1
  let spanM : Submodule R₀ A₀ := Submodule.span R₀ (Set.range monoms)
  have hspan_top : spanM = ⊤ :=
    localization_span_monoms_eq_top a hπA_surj S q hq_eval H rfl
  haveI hA₀_fin : Module.Finite R₀ A₀ :=
    ⟨⟨Finset.univ.image monoms, by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_top⟩⟩
  haveI hA₀_int : Algebra.IsIntegral R₀ A₀ := Algebra.IsIntegral.of_finite R₀ A₀
  -- Step 5: Pick `z₀ : S → ℤ` with `H(z₀) ≠ 0`, clear denominators, and pick a large prime `p`
  obtain ⟨z₀, _, hz₀_ne⟩ := exists_nonroot_in_shifted_lattice H hH_ne (fun _ => 0) 1 le_rfl
  let D_P : ℕ := ∏ i : Fin r, ∏ m ∈ (P i).support, ((P i).coeff m).den
  let D_q : ℕ := ∏ i : Fin r, ∏ j ∈ (q i).support, ∏ m ∈ ((q i).coeff j).support, (((q i).coeff j).coeff m).den
  let D_H : ℕ := ∏ m ∈ H.support, (H.coeff m).den
  let H_z0_num : ℕ := (MvPolynomial.eval (fun s => (z₀ s : ℚ)) H).num.natAbs
  have hHz0_pos : 0 < H_z0_num := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hz₀_ne)
  have hDP_pos : 0 < D_P := Finset.prod_pos fun i _ => Finset.prod_pos fun m _ => Rat.den_pos _
  have hDq_pos : 0 < D_q := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    Finset.prod_pos fun m _ => Rat.den_pos _
  have hDH_pos : 0 < D_H := Finset.prod_pos fun m _ => Rat.den_pos _
  let D : ℕ := D_P * D_q * D_H * H_z0_num
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (D + 1)
  have hp_not_dvd_D : ¬ p ∣ D := fun hdvd =>
    have hDpos : 0 < D := by positivity
    absurd (Nat.le_of_dvd hDpos hdvd) (by omega)
  have hp_ndvd_DP : ¬ p ∣ D_P := fun h => hp_not_dvd_D (dvd_trans h (by dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
  have hp_ndvd_Dq : ¬ p ∣ D_q := fun h => hp_not_dvd_D (dvd_trans h (by dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _))
  have hp_ndvd_DH : ¬ p ∣ D_H := fun h => hp_not_dvd_D (dvd_trans h (by dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hp_ndvd_Hz0 : ¬ p ∣ H_z0_num := fun h => hp_not_dvd_D (dvd_trans h (by dsimp [D]; exact dvd_mul_left _ _))
  -- Step 6: Compute universal period bound `M`, find `b = f^M a_b - a_b ≠ 0`, get nonzero `c₀(t) ∈ b * A`
  let C : ℕ := p ^ ((p ^ N₀ + 1) * N₀)
  let M : ℕ := (C ^ r).factorial * (C ^ (r * r)).factorial
  have hM_pos : 0 < M := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hfM_ne : f ^ M ≠ 1 := hf M hM_pos
  have hex_b : ∃ a_b : A, (f ^ M) a_b - a_b ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hfM_ne (AlgHom.ext fun x => sub_eq_zero.mp (hall x))
  obtain ⟨a_b, hb_ne⟩ := hex_b
  let b : A := (f ^ M) a_b - a_b
  obtain ⟨c₀, hc₀_ne, w_b, hwb⟩ :=
    exists_nonzero_poly_in_principal_ideal evalS hevalS_inj H hH_ne hA₀_int hb_ne
  -- Step 7: Pick `z ∈ z₀ + p • ℤ^S` with `c₀(z) ≠ 0`, and check `H(z) ≠ 0`
  obtain ⟨z, hz_congr, hc₀_z_ne⟩ := exists_nonroot_in_shifted_lattice c₀ hc₀_ne z₀ p hp_prime.one_le
  have hHz_ne : MvPolynomial.eval (fun s => (z s : ℚ)) H ≠ 0 :=
    eval_ne_zero_of_congr_mod_prime H z₀ z p D_H hp_prime hz_congr
      (fun m hm => Finset.dvd_prod_of_mem (fun l => (H.coeff l).den) hm)
      hp_ndvd_DH hp_ndvd_Hz0
  -- Steps 8–9: Build the number field `L`, `φ : A →+* L`, maximal ideal `m = ker φ`, and `φ b ≠ 0`
  obtain ⟨L, _, _, _, φ, hL_dim, hm_max, hφ_evalS⟩ :=
    exists_field_hom_from_localization a hπA_surj S hevalS_inj q hq_eval H rfl hH_ne z hHz_ne
  let m : Ideal A := RingHom.ker φ
  have hφb_ne : φ b ≠ 0 := by
    intro h0
    have h1 : φ (evalS c₀) = 0 := by rw [hwb, map_mul, h0, zero_mul]
    rw [hφ_evalS c₀] at h1
    exact hc₀_z_ne ((algebraMap ℚ L).injective (by rw [map_zero]; exact h1))
  -- Step 10: Get valuation `v` on `L` above `p`, verify `v (φ (a i)) ≤ 1` and `InValRing v (F i)`, finish!
  obtain ⟨v, e, he_pos, hvp_eq, hvint, R_res, _, _, q_res, hR_res_card, hq_res_ker⟩ :=
    exists_valuation_with_bound hL_dim hp_prime
  have hrat_val : ∀ (q_r : ℚ), ¬ p ∣ q_r.den → v (algebraMap ℚ L q_r) ≤ 1 := fun q_r hndvd => by
    have hqeq : algebraMap ℚ L q_r = (q_r.num : L) / (q_r.den : L) := by
      have h := congrArg (algebraMap ℚ L) (Rat.num_div_den q_r).symm
      simpa [map_div₀] using h
    rw [hqeq, map_div₀, val_natCast_eq_one_of_not_dvd v hp_prime he_pos hvp_eq hvint hndvd, div_one]
    exact hvint q_r.num
  let x : Fin r → L := fun i => φ (a i)
  have hx : ∀ i : Fin r, v (x i) ≤ 1 :=
    val_gens_le_one_of_localization a S q hq_eval H rfl z₀ z p hp_prime hz_congr
      (fun i j hj d hd hdvd => hp_ndvd_Dq
        (dvd_trans hdvd (dvd_trans
          (Finset.dvd_prod_of_mem (fun l => (((q i).coeff j).coeff l).den) hd)
          (dvd_trans (Finset.dvd_prod_of_mem (fun l => ∏ m ∈ ((q i).coeff l).support, (((q i).coeff l).coeff m).den) hj)
            (Finset.dvd_prod_of_mem (fun l => ∏ j' ∈ (q l).support, ∏ m ∈ ((q l).coeff j').support, (((q l).coeff j').coeff m).den) (Finset.mem_univ i))))))
      (fun d hd hdvd => hp_ndvd_DH (dvd_trans hdvd (Finset.dvd_prod_of_mem (fun l => (H.coeff l).den) hd)))
      hp_ndvd_Hz0 φ hφ_evalS v e he_pos hvp_eq hvint
  -- Map `P i` to `F i : MvPolynomial (Fin r) L` and verify `InValRing v (F i)`
  let F : Fin r → MvPolynomial (Fin r) L := fun i => (P i).map (algebraMap ℚ L)
  have hF : ∀ i, InValRing v (F i) := fun i d => by
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ (P i).support
    · exact hrat_val ((P i).coeff d) (fun hdvd => hp_ndvd_DP
        (dvd_trans hdvd (dvd_trans
          (Finset.dvd_prod_of_mem (fun l => ((P i).coeff l).den) hd)
          (Finset.dvd_prod_of_mem (fun l => ∏ m ∈ (P l).support, ((P l).coeff m).den) (Finset.mem_univ i)))))
    · rw [MvPolynomial.not_mem_support_iff.mp hd, map_zero, map_zero]; exact WithZero.zero_le 1
  have hφ_Q : ∀ c : ℚ, φ (algebraMap ℚ A c) = algebraMap ℚ L c := fun c =>
    RingHom.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ A)) (algebraMap ℚ L)) c
  let φAlg : A →ₐ[ℚ] L := { φ with commutes' := hφ_Q }
  have hF_iter : ∀ (t : ℕ) (i : Fin r), φ ((f ^ t) (a i)) = (evalG F)^[t] x i := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
      intro i
      rw [Function.iterate_succ_apply']
      have hstep : (f ^ (t + 1)) (a i) = (f ^ t) (f (a i)) := by
        rw [pow_succ, AlgHom.mul_apply]
      have hft_Q : ∀ c : ℚ, (f ^ t) (algebraMap ℚ A c) = algebraMap ℚ A c := fun c => by
        rw [IsScalarTower.algebraMap_apply ℚ K A, AlgHom.commutes]
      let ftAlg : A →ₐ[ℚ] A := { (f ^ t).toRingHom with commutes' := hft_Q }
      have hpi : (f ^ t) (πA (P i)) = MvPolynomial.aeval (fun j => (f ^ t) (a j)) (P i) := by
        change ftAlg (MvPolynomial.aeval a (P i)) = _
        have hcomp : ftAlg.comp (MvPolynomial.aeval a) = MvPolynomial.aeval (fun j => ftAlg (a j)) := by
          apply MvPolynomial.algHom_ext; intro j; simp
        exact AlgHom.congr_fun hcomp (P i)
      rw [hstep, ← hP i, hpi]
      change φAlg (MvPolynomial.aeval (fun j => (f ^ t) (a j)) (P i)) = _
      have hcomp2 : φAlg.comp (MvPolynomial.aeval (fun j => (f ^ t) (a j))) =
          MvPolynomial.aeval (fun j => φ ((f ^ t) (a j))) := by
        apply MvPolynomial.algHom_ext; intro j; simp [φAlg]
      have hcomp2_P := AlgHom.congr_fun hcomp2 (P i)
      simp only [AlgHom.comp_apply] at hcomp2_P
      rw [hcomp2_P]
      have heq_ev : MvPolynomial.aeval (fun j => φ ((f ^ t) (a j))) (P i) =
          MvPolynomial.eval (fun j => φ ((f ^ t) (a j))) (F i) := by
        dsimp [F]; rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
      rw [heq_ev]
      change MvPolynomial.eval (fun j => φ ((f ^ t) (a j))) (F i) = MvPolynomial.eval ((evalG F)^[t] x) (F i)
      exact congrArg (fun v => MvPolynomial.eval v (F i)) (funext ih)
  -- Final contradiction: `m` is maximal and non-periodic!
  refine ⟨m, hm_max, fun n hn hcomap => ?_⟩
  -- `m.comap (f ^ n) = m` induces a `ℚ`-alg endomorphism of `E := A ⧸ m`, which has finite order `k > 0`
  haveI : m.IsMaximal := hm_max
  let E := A ⧸ m
  letI : Field E := Ideal.Quotient.field m
  let eEL_ring : E →+* L := Ideal.Quotient.lift m φ (fun x hx => hx)
  let eEL : E →ₐ[ℚ] L :=
    { eEL_ring with
      commutes' := fun c =>
        RingHom.congr_fun (RingHom.ext_rat (eEL_ring.comp (algebraMap ℚ E)) (algebraMap ℚ L)) c }
  have heEL_inj : Function.Injective eEL := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  haveI : FiniteDimensional ℚ E := Module.Finite.of_injective eEL.toLinearMap heEL_inj
  let g_ring : E →+* E :=
    Ideal.Quotient.lift m ((Ideal.Quotient.mk m).comp (f ^ n).toRingHom) (fun u hu => by
      change Ideal.Quotient.mk m ((f ^ n) u) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact (SetLike.ext_iff.mp hcomap u).mpr hu)
  let g : E →ₐ[ℚ] E :=
    { g_ring with
      commutes' := fun c =>
        RingHom.congr_fun (RingHom.ext_rat (g_ring.comp (algebraMap ℚ E)) (algebraMap ℚ E)) c }
  obtain ⟨k, hk_pos, hgk⟩ := algHom_finite_order_of_finiteDimensional g
  have hgk_mk : ∀ t u, (g ^ t) (Ideal.Quotient.mk m u) = Ideal.Quotient.mk m ((f ^ (n * t)) u) := by
    intro t
    induction t with
    | zero => intro u; simp
    | succ t ih =>
      intro u
      rw [pow_succ', AlgHom.mul_apply, ih, show n * (t + 1) = n + n * t by ring, pow_add, AlgHom.mul_apply]
      rfl
  have hper : (evalG F)^[n * k] x = x := by
    ext i
    rw [← hF_iter (n * k) i]
    have h1 : Ideal.Quotient.mk m ((f ^ (n * k)) (a i)) = Ideal.Quotient.mk m (a i) := by
      rw [← hgk_mk k (a i), hgk]; rfl
    have hmem : (f ^ (n * k)) (a i) - a i ∈ m := Ideal.Quotient.eq.mp h1
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hmem)
  have hFM_x : (evalG F)^[M] x = x :=
    periodic_implies_fixed_at_bound v hp_prime he_pos hvp_eq hvint
      ⟨R_res, inferInstance, inferInstance, q_res, hR_res_card, hq_res_ker⟩
      hF hx (Nat.mul_pos hn hk_pos) hper
  -- Deduce `φ ((f ^ M) u) = φ u` for ALL `u : A`, contradicting `φ b ≠ 0`!
  have hfM_Q : ∀ c : ℚ, (f ^ M) (algebraMap ℚ A c) = algebraMap ℚ A c := fun c => by
    rw [IsScalarTower.algebraMap_apply ℚ K A, AlgHom.commutes]
  let fMAlg : A →ₐ[ℚ] A := { (f ^ M).toRingHom with commutes' := hfM_Q }
  have heq_all : φAlg.comp fMAlg = φAlg := by
    apply AlgHom.ext
    intro u
    obtain ⟨Pu, rfl⟩ := hπA_surj u
    have h1 : (φAlg.comp fMAlg).comp πA = φAlg.comp πA := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, πA, MvPolynomial.aeval_X]
      change φ ((f ^ M) (a i)) = φ (a i)
      rw [hF_iter M i, hFM_x]
    exact AlgHom.congr_fun h1 Pu
  have hcontra : φ b = 0 := by
    dsimp [b]
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun heq_all a_b
  exact hφb_ne hcontra
