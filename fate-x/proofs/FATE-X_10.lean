import Mathlib

open Polynomial

@[ext]
private structure RXY where
  f : Polynomial ℝ
  g : Polynomial ℝ

namespace RXY

private noncomputable instance : Zero RXY := ⟨⟨0, 0⟩⟩
private noncomputable instance : One RXY := ⟨⟨1, 0⟩⟩
private noncomputable instance : Add RXY := ⟨fun a b => ⟨a.f + b.f, a.g + b.g⟩⟩
private noncomputable instance : Neg RXY := ⟨fun a => ⟨-a.f, -a.g⟩⟩
private noncomputable instance : Sub RXY := ⟨fun a b => ⟨a.f - b.f, a.g - b.g⟩⟩
private noncomputable instance : Mul RXY :=
  ⟨fun a b => ⟨a.f * b.f - (Polynomial.X ^ 2 + 1) * a.g * b.g, a.f * b.g + a.g * b.f⟩⟩

@[simp] private lemma zero_f : (0 : RXY).f = 0 := rfl
@[simp] private lemma zero_g : (0 : RXY).g = 0 := rfl
@[simp] private lemma one_f : (1 : RXY).f = 1 := rfl
@[simp] private lemma one_g : (1 : RXY).g = 0 := rfl
@[simp] private lemma add_f (a b : RXY) : (a + b).f = a.f + b.f := rfl
@[simp] private lemma add_g (a b : RXY) : (a + b).g = a.g + b.g := rfl
@[simp] private lemma neg_f (a : RXY) : (-a).f = -a.f := rfl
@[simp] private lemma neg_g (a : RXY) : (-a).g = -a.g := rfl
@[simp] private lemma sub_f (a b : RXY) : (a - b).f = a.f - b.f := rfl
@[simp] private lemma sub_g (a b : RXY) : (a - b).g = a.g - b.g := rfl
@[simp] private lemma mul_f (a b : RXY) :
    (a * b).f = a.f * b.f - (Polynomial.X ^ 2 + 1) * a.g * b.g := rfl
@[simp] private lemma mul_g (a b : RXY) :
    (a * b).g = a.f * b.g + a.g * b.f := rfl

private noncomputable instance : CommRing RXY where
  nsmul n a := ⟨n • a.f, n • a.g⟩
  zsmul n a := ⟨n • a.f, n • a.g⟩
  npow := npowRec
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := by apply RXY.ext <;> simp [add_assoc]
  zero_add a := by apply RXY.ext <;> simp
  add_zero a := by apply RXY.ext <;> simp
  nsmul_zero a := by apply RXY.ext <;> simp
  nsmul_succ n a := by apply RXY.ext <;> simp [add_smul, add_comm]
  add_comm a b := by apply RXY.ext <;> simp [add_comm]
  neg_add_cancel a := by apply RXY.ext <;> simp
  sub_eq_add_neg a b := by apply RXY.ext <;> simp [sub_eq_add_neg]
  zsmul_zero' a := by apply RXY.ext <;> simp
  zsmul_succ' n a := by apply RXY.ext <;> simp [add_smul, add_comm]
  zsmul_neg' n a := by
    apply RXY.ext <;> simp only [neg_f, neg_g, zsmul_eq_mul, Int.negSucc_eq] <;> push_cast <;> ring
  mul_assoc a b c := by apply RXY.ext <;> simp <;> ring
  one_mul a := by apply RXY.ext <;> simp
  mul_one a := by apply RXY.ext <;> simp
  mul_comm a b := by apply RXY.ext <;> simp <;> ring
  left_distrib a b c := by apply RXY.ext <;> simp <;> ring
  right_distrib a b c := by apply RXY.ext <;> simp <;> ring
  zero_mul a := by apply RXY.ext <;> simp
  mul_zero a := by apply RXY.ext <;> simp
  natCast_zero := by apply RXY.ext <;> simp
  natCast_succ n := by apply RXY.ext <;> simp
  intCast_ofNat n := by
    apply RXY.ext
    · change ((n : ℤ) : Polynomial ℝ) = ((n : ℕ) : Polynomial ℝ); simp
    · rfl
  intCast_negSucc n := by
    apply RXY.ext
    · change ((Int.negSucc n : ℤ) : Polynomial ℝ) = -(((n + 1 : ℕ) : Polynomial ℝ))
      simp
    · change (0 : Polynomial ℝ) = -0; simp

private noncomputable def conj (a : RXY) : RXY := ⟨a.f, -a.g⟩
private noncomputable def norm (a : RXY) : Polynomial ℝ :=
  a.f ^ 2 + (Polynomial.X ^ 2 + 1) * a.g ^ 2

private lemma mul_conj (a : RXY) : a * a.conj = ⟨a.norm, 0⟩ := by
  apply RXY.ext <;> simp [conj, norm] <;> ring

private lemma norm_mul (a b : RXY) : (a * b).norm = a.norm * b.norm := by
  simp only [norm, mul_f, mul_g]
  ring

private lemma norm_conj (a : RXY) : a.conj.norm = a.norm := by
  simp only [norm, conj]
  ring

private lemma X_sq_add_C_natDegree (c : ℝ) :
    (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).natDegree = 2 := by
  have h1 : (Polynomial.C c : Polynomial ℝ).natDegree < (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
    simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1]
  simp

private lemma X_sq_add_C_leadingCoeff (c : ℝ) :
    (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).leadingCoeff = 1 := by
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
  · simp
  · rw [Polynomial.degree_eq_natDegree (by simp : (Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0)]
    by_cases hc : c = 0
    · subst hc; simp; exact WithBot.bot_lt_coe 2
    · rw [Polynomial.degree_eq_natDegree (by simp [hc])]
      simp

private lemma X_sq_add_C_ne_zero (c : ℝ) :
    (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ) ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [X_sq_add_C_natDegree] at this
  simp at this

private lemma X_sq_add_one_natDegree :
    (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by
  have := X_sq_add_C_natDegree 1
  simpa only [map_one] using this

private lemma X_sq_add_one_leadingCoeff :
    (Polynomial.X ^ 2 + 1 : Polynomial ℝ).leadingCoeff = 1 := by
  have := X_sq_add_C_leadingCoeff 1
  simpa only [map_one] using this

private lemma X_sq_add_one_ne_zero :
    (Polynomial.X ^ 2 + 1 : Polynomial ℝ) ≠ 0 := by
  have := X_sq_add_C_ne_zero 1
  simpa only [map_one] using this

private lemma norm_ne_zero_and_natDegree (f g : Polynomial ℝ) (h : f ≠ 0 ∨ g ≠ 0) :
    let N := f ^ 2 + (Polynomial.X ^ 2 + 1) * g ^ 2
    N ≠ 0 ∧
      N.natDegree = max (if f = 0 then 0 else 2 * f.natDegree)
                        (if g = 0 then 0 else 2 * g.natDegree + 2) := by
  dsimp only
  by_cases hf : f = 0
  · subst hf
    have hg : g ≠ 0 := h.resolve_left (by simp)
    have hQ0 : (Polynomial.X ^ 2 + 1) * g ^ 2 ≠ 0 :=
      mul_ne_zero X_sq_add_one_ne_zero (pow_ne_zero 2 hg)
    have hQdeg : ((Polynomial.X ^ 2 + 1) * g ^ 2).natDegree = 2 * g.natDegree + 2 := by
      rw [Polynomial.natDegree_mul X_sq_add_one_ne_zero (pow_ne_zero 2 hg),
          X_sq_add_one_natDegree, Polynomial.natDegree_pow]
      omega
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, ↓reduceIte, hg, Nat.zero_max]
    exact ⟨hQ0, hQdeg⟩
  · by_cases hg : g = 0
    · subst hg
      have hP0 : f ^ 2 ≠ 0 := pow_ne_zero 2 hf
      have hPdeg : (f ^ 2).natDegree = 2 * f.natDegree := Polynomial.natDegree_pow f 2
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, ↓reduceIte, hf, Nat.max_zero]
      exact ⟨hP0, hPdeg⟩
    · set P := f ^ 2
      set Q := (Polynomial.X ^ 2 + 1) * g ^ 2
      have hP0 : P ≠ 0 := pow_ne_zero 2 hf
      have hQ0 : Q ≠ 0 := mul_ne_zero X_sq_add_one_ne_zero (pow_ne_zero 2 hg)
      have hPdeg : P.natDegree = 2 * f.natDegree := Polynomial.natDegree_pow f 2
      have hQdeg : Q.natDegree = 2 * g.natDegree + 2 := by
        dsimp [Q]
        rw [Polynomial.natDegree_mul X_sq_add_one_ne_zero (pow_ne_zero 2 hg),
            X_sq_add_one_natDegree, Polynomial.natDegree_pow]
        omega
      simp only [hf, hg, ↓reduceIte]
      rcases lt_trichotomy P.natDegree Q.natDegree with hlt | heq | hgt
      · have hdeg : (P + Q).natDegree = Q.natDegree :=
          Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
        have hne : P + Q ≠ 0 := by
          intro h0
          have hc : (P + Q).coeff Q.natDegree = 0 := by rw [h0]; simp
          rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_add] at hc
          exact Polynomial.leadingCoeff_ne_zero.mpr hQ0 hc
        refine ⟨hne, ?_⟩
        rw [hdeg, ← hPdeg, ← hQdeg, max_eq_right hlt.le]
      · have hPpos : 0 < P.leadingCoeff := by
          dsimp [P]
          rw [Polynomial.leadingCoeff_pow]
          exact sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
        have hQpos : 0 < Q.leadingCoeff := by
          dsimp [Q]
          rw [Polynomial.leadingCoeff_mul, X_sq_add_one_leadingCoeff, one_mul,
              Polynomial.leadingCoeff_pow]
          exact sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg)
        have hcoeff_pos : 0 < (P + Q).coeff P.natDegree := by
          rw [Polynomial.coeff_add]
          have hcP : P.coeff P.natDegree = P.leadingCoeff := rfl
          have hcQ : Q.coeff P.natDegree = Q.leadingCoeff := by rw [heq]; rfl
          linarith
        have hcoeff_ne : (P + Q).coeff P.natDegree ≠ 0 := ne_of_gt hcoeff_pos
        have hne : P + Q ≠ 0 := fun h0 => hcoeff_ne (by rw [h0]; simp)
        have hle : (P + Q).natDegree ≤ P.natDegree := by
          calc (P + Q).natDegree ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_add_le P Q
            _ = P.natDegree := by rw [heq, max_self]
        have hge : P.natDegree ≤ (P + Q).natDegree :=
          Polynomial.le_natDegree_of_ne_zero hcoeff_ne
        refine ⟨hne, ?_⟩
        have hdeg : (P + Q).natDegree = P.natDegree := le_antisymm hle hge
        rw [hdeg, ← hPdeg, ← hQdeg, heq, max_self]
      · have hdeg : (P + Q).natDegree = P.natDegree :=
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt
        have hne : P + Q ≠ 0 := by
          intro h0
          have hc : (P + Q).coeff P.natDegree = 0 := by rw [h0]; simp
          rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, add_zero] at hc
          exact Polynomial.leadingCoeff_ne_zero.mpr hP0 hc
        refine ⟨hne, ?_⟩
        rw [hdeg, ← hPdeg, ← hQdeg, max_eq_left hgt.le]

private lemma norm_eq_zero_iff (a : RXY) : a.norm = 0 ↔ a = 0 := by
  constructor
  · intro h0
    by_contra ha
    have hfg : a.f ≠ 0 ∨ a.g ≠ 0 := by
      by_contra h
      push_neg at h
      exact ha (by apply RXY.ext <;> simp [h.1, h.2])
    exact (norm_ne_zero_and_natDegree a.f a.g hfg).1 h0
  · rintro rfl; simp [norm]

private lemma norm_ne_zero_of_ne_zero {a : RXY} (ha : a ≠ 0) : a.norm ≠ 0 :=
  fun h => ha ((norm_eq_zero_iff a).mp h)

private lemma isUnit_of_norm_natDegree_zero {a : RXY} (ha : a ≠ 0) (hd : a.norm.natDegree = 0) :
    IsUnit a := by
  have hfg : a.f ≠ 0 ∨ a.g ≠ 0 := by
    by_contra h
    push_neg at h
    exact ha (by apply RXY.ext <;> simp [h.1, h.2])
  have hdeg := (norm_ne_zero_and_natDegree a.f a.g hfg).2
  change a.norm.natDegree = _ at hdeg
  rw [hd] at hdeg
  have hg0 : a.g = 0 := by
    by_contra hg
    simp only [hg, ↓reduceIte] at hdeg
    omega
  have hf0 : a.f ≠ 0 := hfg.resolve_right (not_not.mpr hg0)
  simp only [hf0, hg0, ↓reduceIte, Nat.max_zero] at hdeg
  have hfdeg : a.f.natDegree = 0 := by omega
  set c : ℝ := a.f.coeff 0
  have hfc : a.f = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hfdeg
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hfc
    exact hf0 hfc
  refine isUnit_iff_exists_inv.mpr ⟨⟨Polynomial.C c⁻¹, 0⟩, ?_⟩
  apply RXY.ext
  · simp only [mul_f, hg0, mul_zero, sub_zero, one_f]
    rw [hfc, ← map_mul, mul_inv_cancel₀ hc0, map_one]
  · simp [hg0]

private lemma natDegree_mod_lt_of_ne_zero (f D : Polynomial ℝ) (hD : D ≠ 0) (hr : f % D ≠ 0) :
    (f % D).natDegree < D.natDegree := by
  have hlt : (f % D).degree < D.degree := EuclideanDomain.mod_lt f hD
  rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hD] at hlt
  exact_mod_cast hlt

private lemma dedekind_hasse (a b : RXY) (hb : b ≠ 0) (hndvd : ¬ b ∣ a) :
    ∃ s t : RXY, s * a + t * b ≠ 0 ∧ (s * a + t * b).norm.natDegree < b.norm.natDegree := by
  set D := b.norm
  have hD0 : D ≠ 0 := norm_ne_zero_of_ne_zero hb
  have hDdeg : 1 ≤ D.natDegree := by
    by_contra h
    have h0 : D.natDegree = 0 := by omega
    have hu : IsUnit b := isUnit_of_norm_natDegree_zero hb h0
    exact hndvd hu.dvd
  set p := a * b.conj
  set q1 := p.f / D
  set q2 := p.g / D
  set r1 := p.f % D
  set r2 := p.g % D
  have hdiv1 : q1 * D + r1 = p.f := by
    simpa [q1, r1, mul_comm] using EuclideanDomain.div_add_mod p.f D
  have hdiv2 : q2 * D + r2 = p.g := by
    simpa [q2, r2, mul_comm] using EuclideanDomain.div_add_mod p.g D
  set r : RXY := a - ⟨q1, q2⟩ * b
  have hr0 : r ≠ 0 := by
    intro h0
    apply hndvd
    refine ⟨⟨q1, q2⟩, ?_⟩
    have : a - ⟨q1, q2⟩ * b = 0 := h0
    linear_combination this
  have hr_conj : r * b.conj = ⟨r1, r2⟩ := by
    have h1 : r * b.conj = p - ⟨q1, q2⟩ * ⟨D, 0⟩ := by
      dsimp [r, p]
      rw [sub_mul, mul_assoc, mul_conj]
    rw [h1]
    apply RXY.ext
    · simp only [sub_f, mul_f, mul_zero, sub_zero]
      linear_combination -hdiv1
    · simp only [sub_g, mul_g, mul_zero, zero_add]
      linear_combination -hdiv2
  by_cases hlt1 : r.norm.natDegree < D.natDegree
  · refine ⟨1, -⟨q1, q2⟩, ?_, ?_⟩
    · have : (1 : RXY) * a + (-⟨q1, q2⟩) * b = r := by dsimp [r]; ring
      rw [this]; exact hr0
    · have : (1 : RXY) * a + (-⟨q1, q2⟩) * b = r := by dsimp [r]; ring
      rw [this]; exact hlt1
  · push_neg at hlt1
    have hr12_ne : r1 ≠ 0 ∨ r2 ≠ 0 := by
      by_contra h
      push_neg at h
      have hrc0 : r * b.conj = 0 := by rw [hr_conj]; apply RXY.ext <;> simp [h.1, h.2]
      have hn0 : r.norm * D = 0 := by
        have := congrArg norm hrc0
        rw [norm_mul, norm_conj] at this
        simpa [norm] using this
      exact (mul_ne_zero (norm_ne_zero_of_ne_zero hr0) hD0) hn0
    have hrnorm_mul : r.norm * D = r1 ^ 2 + (Polynomial.X ^ 2 + 1) * r2 ^ 2 := by
      have := congrArg norm hr_conj
      rw [norm_mul, norm_conj] at this
      exact this
    have hdeg_eq : r.norm.natDegree + D.natDegree =
        max (if r1 = 0 then 0 else 2 * r1.natDegree)
            (if r2 = 0 then 0 else 2 * r2.natDegree + 2) := by
      rw [← Polynomial.natDegree_mul (norm_ne_zero_of_ne_zero hr0) hD0, hrnorm_mul]
      exact (norm_ne_zero_and_natDegree r1 r2 hr12_ne).2
    have hr1_bd : (if r1 = 0 then 0 else 2 * r1.natDegree) < 2 * D.natDegree := by
      split_ifs with hr10
      · omega
      · have hlt : r1.natDegree < D.natDegree := natDegree_mod_lt_of_ne_zero p.f D hD0 hr10
        omega
    have hr2_ne : r2 ≠ 0 := by
      intro hr20
      simp only [hr20, ↓reduceIte, Nat.max_zero] at hdeg_eq
      omega
    have hr2_lt : r2.natDegree < D.natDegree := natDegree_mod_lt_of_ne_zero p.g D hD0 hr2_ne
    have hr2_deg : r2.natDegree = D.natDegree - 1 := by
      simp only [hr2_ne, ↓reduceIte] at hdeg_eq
      omega
    set d := D.natDegree - 1
    set c1 : ℝ := r1.coeff d
    set c2 : ℝ := r2.coeff d
    have hc2_ne : c2 ≠ 0 := by
      have hlead : c2 = r2.leadingCoeff := by
        change r2.coeff d = r2.leadingCoeff
        rw [← hr2_deg]; rfl
      rw [hlead]
      exact Polynomial.leadingCoeff_ne_zero.mpr hr2_ne
    set lam : ℝ := -c1 / c2
    set v' : Polynomial ℝ := r1 + Polynomial.C lam * r2
    have hv'_bd : v' = 0 ∨ v'.natDegree + 1 < D.natDegree := by
      by_cases hv0 : v' = 0
      · left; exact hv0
      · right
        have hlt_d : v'.natDegree < d := by
          by_contra hge
          push_neg at hge
          have hcoeff_ne : v'.coeff v'.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv0
          rcases eq_or_lt_of_le hge with heq | hgt
          · rw [← heq] at hcoeff_ne
            apply hcoeff_ne
            dsimp [v', lam, c1, c2]
            rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
            field_simp [hc2_ne]
          · apply hcoeff_ne
            change (r1 + Polynomial.C lam * r2).coeff v'.natDegree = 0
            rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
            have h1 : r1.coeff v'.natDegree = 0 := by
              by_cases hr10 : r1 = 0
              · simp [hr10]
              · apply Polynomial.coeff_eq_zero_of_natDegree_lt
                have hlt : r1.natDegree < D.natDegree := natDegree_mod_lt_of_ne_zero p.f D hD0 hr10
                omega
            have h2 : r2.coeff v'.natDegree = 0 := by
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              omega
            simp [h1, h2]
        omega
    set num := Polynomial.C lam * r1 - (Polynomial.X ^ 2 + 1) * r2
    set q' := num / D
    set u' := num % D
    have hdiv' : q' * D + u' = num := by
      simpa [q', u', mul_comm] using EuclideanDomain.div_add_mod num D
    set w : RXY := ⟨Polynomial.C lam, 1⟩ * r - ⟨q', 0⟩ * b
    have hw_lin : w = ⟨Polynomial.C lam, 1⟩ * a +
        (-(⟨Polynomial.C lam, 1⟩ * ⟨q1, q2⟩) - ⟨q', 0⟩) * b := by
      dsimp [w, r]; ring
    have hw_conj : w * b.conj = ⟨u', v'⟩ := by
      have h1 : w * b.conj = ⟨Polynomial.C lam, 1⟩ * (r * b.conj) - ⟨q', 0⟩ * (b * b.conj) := by
        dsimp [w]; ring
      rw [h1, hr_conj, mul_conj]
      apply RXY.ext
      · simp only [sub_f, mul_f, mul_zero, sub_zero, mul_one]
        dsimp [num] at hdiv'
        linear_combination -hdiv'
      · simp only [sub_g, mul_g, mul_zero, zero_add, one_mul]
        dsimp [v']
        ring
    by_cases hw0 : w ≠ 0
    · refine ⟨⟨Polynomial.C lam, 1⟩, -(⟨Polynomial.C lam, 1⟩ * ⟨q1, q2⟩) - ⟨q', 0⟩, ?_, ?_⟩
      · rw [← hw_lin]; exact hw0
      · rw [← hw_lin]
        have huv_ne : u' ≠ 0 ∨ v' ≠ 0 := by
          by_contra h
          push_neg at h
          have hwc0 : w * b.conj = 0 := by rw [hw_conj]; apply RXY.ext <;> simp [h.1, h.2]
          have hn0 : w.norm * D = 0 := by
            have := congrArg norm hwc0
            rw [norm_mul, norm_conj] at this
            simpa [norm] using this
          exact (mul_ne_zero (norm_ne_zero_of_ne_zero hw0) hD0) hn0
        have hwnorm_mul : w.norm * D = u' ^ 2 + (Polynomial.X ^ 2 + 1) * v' ^ 2 := by
          have := congrArg norm hw_conj
          rw [norm_mul, norm_conj] at this
          exact this
        have hwdeg : w.norm.natDegree + D.natDegree =
            max (if u' = 0 then 0 else 2 * u'.natDegree)
                (if v' = 0 then 0 else 2 * v'.natDegree + 2) := by
          rw [← Polynomial.natDegree_mul (norm_ne_zero_of_ne_zero hw0) hD0, hwnorm_mul]
          exact (norm_ne_zero_and_natDegree u' v' huv_ne).2
        have hu'_bd : (if u' = 0 then 0 else 2 * u'.natDegree) < 2 * D.natDegree := by
          split_ifs with hu0
          · omega
          · have hlt : u'.natDegree < D.natDegree := natDegree_mod_lt_of_ne_zero num D hD0 hu0
            omega
        have hv'_bd2 : (if v' = 0 then 0 else 2 * v'.natDegree + 2) < 2 * D.natDegree := by
          split_ifs with hv0
          · omega
          · rcases hv'_bd with h | h
            · exact absurd h hv0
            · omega
        omega
    · push_neg at hw0
      have hwc0 : w * b.conj = 0 := by rw [hw0, zero_mul]
      rw [hw_conj] at hwc0
      have hu'0 : u' = 0 := congrArg RXY.f hwc0
      have hv'0 : v' = 0 := congrArg RXY.g hwc0
      have hr1_eq : r1 = -Polynomial.C lam * r2 := by
        dsimp [v'] at hv'0
        linear_combination hv'0
      set Qpoly : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C (1 + lam ^ 2)
      have hq'D : q' * D = -Qpoly * r2 := by
        have h1 : q' * D = num := by linear_combination hdiv' - hu'0
        rw [h1]
        dsimp [num, Qpoly]
        rw [hr1_eq, map_add, map_one, map_pow]
        ring
      have hquad_ne : Qpoly ≠ 0 := X_sq_add_C_ne_zero (1 + lam ^ 2)
      have hq'0 : q' ≠ 0 := by
        intro h0
        rw [h0, zero_mul, neg_mul] at hq'D
        have hprod0 : Qpoly * r2 = 0 := neg_eq_zero.mp hq'D.symm
        exact (mul_ne_zero hquad_ne hr2_ne) hprod0
      have hq'deg : q'.natDegree = 1 := by
        have h1 := congrArg Polynomial.natDegree hq'D
        rw [Polynomial.natDegree_mul hq'0 hD0, neg_mul,
            Polynomial.natDegree_neg,
            Polynomial.natDegree_mul hquad_ne hr2_ne,
            show Qpoly.natDegree = 2 from X_sq_add_C_natDegree (1 + lam ^ 2), hr2_deg] at h1
        omega
      set L := Qpoly / q'
      set rem := Qpoly % q'
      have hdivQ : q' * L + rem = Qpoly := by
        simpa [L, rem, mul_comm] using EuclideanDomain.div_add_mod Qpoly q'
      have hrem_deg : rem.natDegree = 0 := by
        by_cases hrem0 : rem = 0
        · simp [hrem0]
        · have hlt : rem.natDegree < q'.natDegree := natDegree_mod_lt_of_ne_zero Qpoly q' hq'0 hrem0
          omega
      set c0 : ℝ := rem.coeff 0
      have hrem_eq : rem = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hrem_deg
      have hc0_ne : c0 ≠ 0 := by
        have hq'c1 : q'.coeff 1 ≠ 0 := by
          have : q'.coeff 1 = q'.leadingCoeff := by rw [← hq'deg]; rfl
          rw [this]
          exact Polynomial.leadingCoeff_ne_zero.mpr hq'0
        set x0 : ℝ := -(q'.coeff 0) / (q'.coeff 1)
        have hq'eq : q' = Polynomial.C (q'.coeff 1) * Polynomial.X + Polynomial.C (q'.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
              Polynomial.coeff_C, Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
              mul_zero, add_zero]
            have hne : k + 2 ≠ 1 := by omega
            simp [hne]
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            omega
        have hq'eval : q'.eval x0 = 0 := by
          rw [hq'eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          dsimp [x0]
          field_simp [hq'c1]
          ring
        have heval := congrArg (Polynomial.eval x0) hdivQ
        rw [hrem_eq] at heval
        simp only [Qpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, hq'eval, zero_mul, zero_add] at heval
        nlinarith [sq_nonneg x0, sq_nonneg lam]
      set z : RXY := ⟨Polynomial.C lam, -1⟩ * b - ⟨L, 0⟩ * r
      have hz_lin : z = (-⟨L, 0⟩) * a + (⟨Polynomial.C lam, -1⟩ + ⟨L, 0⟩ * ⟨q1, q2⟩) * b := by
        dsimp [z, r]; ring
      have hwr : ⟨Polynomial.C lam, 1⟩ * r = ⟨q', 0⟩ * b := by
        have : ⟨Polynomial.C lam, 1⟩ * r - ⟨q', 0⟩ * b = 0 := hw0
        linear_combination this
      have hconj_prod : (⟨Polynomial.C lam, -1⟩ : RXY) * ⟨Polynomial.C lam, 1⟩ = ⟨Qpoly, 0⟩ := by
        apply RXY.ext
        · simp only [mul_f, Qpoly, map_add, map_one, map_pow]; ring
        · simp only [mul_g]; ring
      have hmagic : ⟨q', 0⟩ * z = ⟨Polynomial.C c0, 0⟩ * r := by
        calc ⟨q', 0⟩ * z
            = ⟨Polynomial.C lam, -1⟩ * (⟨q', 0⟩ * b) - (⟨q', 0⟩ * ⟨L, 0⟩) * r := by
                dsimp [z]; ring
          _ = (⟨Polynomial.C lam, -1⟩ * ⟨Polynomial.C lam, 1⟩) * r - ⟨q' * L, 0⟩ * r := by
                rw [← hwr]
                have hqL : (⟨q', 0⟩ : RXY) * ⟨L, 0⟩ = ⟨q' * L, 0⟩ := by apply RXY.ext <;> simp
                rw [hqL]; ring
          _ = (⟨Qpoly, 0⟩ - ⟨q' * L, 0⟩) * r := by rw [hconj_prod]; ring
          _ = ⟨Polynomial.C c0, 0⟩ * r := by
                congr 1
                apply RXY.ext
                · simp only [sub_f]
                  rw [← hrem_eq]
                  linear_combination -hdivQ
                · simp
      have hCne : (Polynomial.C (c0 ^ 2) : Polynomial ℝ) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hc0_ne)
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmagic
        have hn0 : (⟨Polynomial.C c0, 0⟩ * r).norm = 0 := by rw [← hmagic]; simp [norm]
        rw [norm_mul] at hn0
        have hc0_norm : (⟨Polynomial.C c0, 0⟩ : RXY).norm = Polynomial.C (c0 ^ 2) := by
          simp [norm, map_pow]
        rw [hc0_norm] at hn0
        exact mul_ne_zero hCne (norm_ne_zero_of_ne_zero hr0) hn0
      have hr_deg_eq : r.norm.natDegree = D.natDegree := by
        have hr_norm_mul2 : r.norm * D = Qpoly * r2 ^ 2 := by
          rw [hrnorm_mul, hr1_eq]
          dsimp [Qpoly]
          rw [map_add, map_one, map_pow]
          ring
        have h1 := congrArg Polynomial.natDegree hr_norm_mul2
        rw [Polynomial.natDegree_mul (norm_ne_zero_of_ne_zero hr0) hD0,
            Polynomial.natDegree_mul hquad_ne (pow_ne_zero 2 hr2_ne),
            show Qpoly.natDegree = 2 from X_sq_add_C_natDegree (1 + lam ^ 2),
            Polynomial.natDegree_pow, hr2_deg] at h1
        omega
      have hz_deg_lt : z.norm.natDegree < D.natDegree := by
        have hnm := congrArg norm hmagic
        rw [norm_mul, norm_mul] at hnm
        have hq_norm : (⟨q', 0⟩ : RXY).norm = q' ^ 2 := by simp [norm]
        have hc_norm : (⟨Polynomial.C c0, 0⟩ : RXY).norm = Polynomial.C (c0 ^ 2) := by
          simp [norm, map_pow]
        rw [hq_norm, hc_norm] at hnm
        have h1 := congrArg Polynomial.natDegree hnm
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 hq'0) (norm_ne_zero_of_ne_zero hz0),
            Polynomial.natDegree_mul hCne (norm_ne_zero_of_ne_zero hr0),
            Polynomial.natDegree_pow, hq'deg, Polynomial.natDegree_C, hr_deg_eq] at h1
        omega
      refine ⟨-⟨L, 0⟩, ⟨Polynomial.C lam, -1⟩ + ⟨L, 0⟩ * ⟨q1, q2⟩, ?_, ?_⟩
      · rw [← hz_lin]; exact hz0
      · rw [← hz_lin]; exact hz_deg_lt

private instance isPrincipalIdealRing : IsPrincipalIdealRing RXY := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hbot : I = ⊥
  · subst hbot
    exact ⟨0, (Submodule.span_singleton_eq_bot.mpr rfl).symm⟩
  · have hex : ∃ n : ℕ, ∃ b : RXY, b ∈ I ∧ b ≠ 0 ∧ b.norm.natDegree = n := by
      have hne : ∃ b : RXY, b ∈ I ∧ b ≠ 0 := by
        by_contra h
        push_neg at h
        apply hbot
        ext x
        simp only [Ideal.mem_bot]
        exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
      rcases hne with ⟨b, hbI, hb0⟩
      exact ⟨b.norm.natDegree, b, hbI, hb0, rfl⟩
    obtain ⟨b, hbI, hb0, hbn⟩ := Nat.find_spec hex
    refine ⟨b, ?_⟩
    apply le_antisymm
    · intro a haI
      rw [Submodule.mem_span_singleton]
      by_contra hndvd
      have hndvd' : ¬ b ∣ a := by
        rintro ⟨q, rfl⟩
        exact hndvd ⟨q, mul_comm q b⟩
      obtain ⟨s, t, hz0, hzn⟩ := dedekind_hasse a b hb0 hndvd'
      have hzI : s * a + t * b ∈ I := I.add_mem (I.mul_mem_left s haI) (I.mul_mem_left t hbI)
      have hlt : (s * a + t * b).norm.natDegree < Nat.find hex := by rw [← hbn]; exact hzn
      exact Nat.find_min hex hlt ⟨s * a + t * b, hzI, hz0, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hbI

end RXY

private noncomputable def I_quot : Ideal (MvPolynomial (Fin 2) ℝ) :=
  Ideal.span {(.X 0 ^ 2 + .X 1 ^ 2 + .C 1 : (MvPolynomial (Fin 2) ℝ))}

private noncomputable def mk_quot : MvPolynomial (Fin 2) ℝ →+* (MvPolynomial (Fin 2) ℝ ⧸ I_quot) :=
  Ideal.Quotient.mk I_quot

private noncomputable def xA_quot : MvPolynomial (Fin 2) ℝ ⧸ I_quot := mk_quot (MvPolynomial.X 0)
private noncomputable def yA_quot : MvPolynomial (Fin 2) ℝ ⧸ I_quot := mk_quot (MvPolynomial.X 1)

private noncomputable def embX_quot : Polynomial ℝ →+* (MvPolynomial (Fin 2) ℝ ⧸ I_quot) :=
  Polynomial.eval₂RingHom (mk_quot.comp MvPolynomial.C) xA_quot

private lemma yA_quot_sq : yA_quot ^ 2 = -(xA_quot ^ 2 + 1) := by
  have h0 : mk_quot (.X 0 ^ 2 + .X 1 ^ 2 + .C 1) = 0 := by
    rw [mk_quot, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  simp only [map_add, map_pow, map_one] at h0
  change xA_quot ^ 2 + yA_quot ^ 2 + 1 = 0 at h0
  linear_combination h0

private noncomputable def rxyToQuot : RXY →+* (MvPolynomial (Fin 2) ℝ ⧸ I_quot) where
  toFun a := embX_quot a.f + embX_quot a.g * yA_quot
  map_one' := by simp [embX_quot]
  map_zero' := by simp [embX_quot]
  map_add' a b := by
    simp only [RXY.add_f, RXY.add_g, map_add]
    ring
  map_mul' a b := by
    simp only [RXY.mul_f, RXY.mul_g, map_sub, map_mul, map_add, map_pow, map_one]
    have hX : embX_quot Polynomial.X = xA_quot := Polynomial.eval₂_X _ _
    rw [hX]
    linear_combination -(embX_quot a.g * embX_quot b.g) * yA_quot_sq

private lemma rxyToQuot_surjective : Function.Surjective rxyToQuot := by
  intro z
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  change ∃ a, rxyToQuot a = mk_quot q
  induction q using MvPolynomial.induction_on with
  | h_C r =>
    refine ⟨⟨Polynomial.C r, 0⟩, ?_⟩
    simp [rxyToQuot, embX_quot]
  | h_add p q hp hq =>
    rcases hp with ⟨a, ha⟩
    rcases hq with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [map_add, ha, hb, map_add]
  | h_X p i hp =>
    rcases hp with ⟨a, ha⟩
    fin_cases i
    · refine ⟨a * ⟨Polynomial.X, 0⟩, ?_⟩
      rw [map_mul, ha, map_mul]
      congr 1
      simp [rxyToQuot, embX_quot, xA_quot]
    · refine ⟨a * ⟨0, 1⟩, ?_⟩
      rw [map_mul, ha, map_mul]
      congr 1
      simp [rxyToQuot, embX_quot, yA_quot]

/--
Let \( A = \mathbb{R}[X, Y]/(X^2 + Y^2 + 1) \). Then it is a principal ideal domain. -/
theorem isPrincipalIdealRing_quot_X_pow_two_plus_Y_pow_two_plus_one :
    IsPrincipalIdealRing ((MvPolynomial (Fin 2) ℝ) ⧸
    Ideal.span {(.X 0 ^ 2 + .X 1 ^ 2 + .C 1 : (MvPolynomial (Fin 2) ℝ))}) := by
  exact IsPrincipalIdealRing.of_surjective rxyToQuot rxyToQuot_surjective
