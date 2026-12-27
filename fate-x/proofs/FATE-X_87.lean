import Mathlib

open Polynomial

private abbrev P1 : Type := Polynomial ℚ
private abbrev P2 : Type := Polynomial P1

private noncomputable def px : P2 := Polynomial.C Polynomial.X
private noncomputable def py : P2 := Polynomial.X
private noncomputable def pc (q : ℚ) : P2 := Polynomial.C (Polynomial.C q)

private noncomputable def Δ1 : P2 := px * py + 1
private noncomputable def Δ2 : P2 := px ^ 2 * py + 1
private noncomputable def Δ0 : P2 := px ^ 2 * py

@[ext]
private structure QuadExt (Δ : P2) : Type where
  p : P2
  q : P2

namespace QuadExt

variable {Δ : P2}

private noncomputable instance : Zero (QuadExt Δ) := ⟨⟨0, 0⟩⟩
private noncomputable instance : One (QuadExt Δ) := ⟨⟨1, 0⟩⟩
private noncomputable instance : Add (QuadExt Δ) := ⟨fun a b => ⟨a.p + b.p, a.q + b.q⟩⟩
private noncomputable instance : Neg (QuadExt Δ) := ⟨fun a => ⟨-a.p, -a.q⟩⟩
private noncomputable instance : Sub (QuadExt Δ) := ⟨fun a b => ⟨a.p - b.p, a.q - b.q⟩⟩
private noncomputable instance : Mul (QuadExt Δ) :=
  ⟨fun a b => ⟨a.p * b.p + Δ * a.q * b.q, a.p * b.q + a.q * b.p⟩⟩

@[simp] private lemma zero_p : (0 : QuadExt Δ).p = 0 := rfl
@[simp] private lemma zero_q : (0 : QuadExt Δ).q = 0 := rfl
@[simp] private lemma one_p : (1 : QuadExt Δ).p = 1 := rfl
@[simp] private lemma one_q : (1 : QuadExt Δ).q = 0 := rfl
@[simp] private lemma add_p (a b : QuadExt Δ) : (a + b).p = a.p + b.p := rfl
@[simp] private lemma add_q (a b : QuadExt Δ) : (a + b).q = a.q + b.q := rfl
@[simp] private lemma neg_p (a : QuadExt Δ) : (-a).p = -a.p := rfl
@[simp] private lemma neg_q (a : QuadExt Δ) : (-a).q = -a.q := rfl
@[simp] private lemma sub_p (a b : QuadExt Δ) : (a - b).p = a.p - b.p := rfl
@[simp] private lemma sub_q (a b : QuadExt Δ) : (a - b).q = a.q - b.q := rfl
@[simp] private lemma mul_p (a b : QuadExt Δ) :
    (a * b).p = a.p * b.p + Δ * a.q * b.q := rfl
@[simp] private lemma mul_q (a b : QuadExt Δ) :
    (a * b).q = a.p * b.q + a.q * b.p := rfl

private noncomputable instance : CommRing (QuadExt Δ) where
  nsmul n a := ⟨n • a.p, n • a.q⟩
  zsmul n a := ⟨n • a.p, n • a.q⟩
  npow := npowRec
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := by apply QuadExt.ext <;> simp [add_assoc]
  zero_add a := by apply QuadExt.ext <;> simp
  add_zero a := by apply QuadExt.ext <;> simp
  nsmul_zero a := by apply QuadExt.ext <;> simp
  nsmul_succ n a := by apply QuadExt.ext <;> simp [add_smul, add_comm]
  add_comm a b := by apply QuadExt.ext <;> simp [add_comm]
  neg_add_cancel a := by apply QuadExt.ext <;> simp
  sub_eq_add_neg a b := by apply QuadExt.ext <;> simp [sub_eq_add_neg]
  zsmul_zero' a := by apply QuadExt.ext <;> simp
  zsmul_succ' n a := by
    apply QuadExt.ext <;> simp only [add_p, add_q, zsmul_eq_mul] <;> push_cast <;> ring
  zsmul_neg' n a := by
    apply QuadExt.ext <;> simp only [neg_p, neg_q, zsmul_eq_mul, Int.negSucc_eq] <;> push_cast <;> ring
  mul_assoc a b c := by apply QuadExt.ext <;> simp <;> ring
  one_mul a := by apply QuadExt.ext <;> simp
  mul_one a := by apply QuadExt.ext <;> simp
  mul_comm a b := by apply QuadExt.ext <;> simp <;> ring
  left_distrib a b c := by apply QuadExt.ext <;> simp <;> ring
  right_distrib a b c := by apply QuadExt.ext <;> simp <;> ring
  zero_mul a := by apply QuadExt.ext <;> simp
  mul_zero a := by apply QuadExt.ext <;> simp
  natCast_zero := by apply QuadExt.ext <;> simp
  natCast_succ n := by apply QuadExt.ext <;> simp
  intCast_ofNat n := by
    apply QuadExt.ext
    · change ((n : ℤ) : P2) = ((n : ℕ) : P2); simp
    · rfl
  intCast_negSucc n := by
    apply QuadExt.ext
    · change ((Int.negSucc n : ℤ) : P2) = -(((n + 1 : ℕ) : P2)); simp
    · change (0 : P2) = -0; simp

@[simp] private lemma natCast_p (n : ℕ) : ((n : QuadExt Δ)).p = (n : P2) := rfl
@[simp] private lemma natCast_q (n : ℕ) : ((n : QuadExt Δ)).q = 0 := rfl

private instance : CharZero (QuadExt Δ) := by
  refine ⟨fun m n h => ?_⟩
  have hp : (m : P2) = (n : P2) := congrArg QuadExt.p h
  exact Nat.cast_injective hp

private noncomputable def qMap (Δ : P2) : ℚ →+* QuadExt Δ where
  toFun r := ⟨pc r, 0⟩
  map_one' := by apply QuadExt.ext <;> simp [pc]
  map_mul' r s := by apply QuadExt.ext <;> simp [pc]
  map_zero' := by apply QuadExt.ext <;> simp [pc]
  map_add' r s := by apply QuadExt.ext <;> simp [pc]

private noncomputable def xEl : QuadExt Δ := ⟨px, 0⟩
private noncomputable def yEl : QuadExt Δ := ⟨py, 0⟩
private noncomputable def zEl : QuadExt Δ := ⟨0, 1⟩

private lemma zEl_sq (Δ : P2) : (zEl : QuadExt Δ) ^ 2 = ⟨Δ, 0⟩ := by
  rw [sq]
  apply QuadExt.ext <;> simp [zEl]

private noncomputable def liftP2 {T : Type*} [CommRing T] (fq : ℚ →+* T) (tx ty : T) : P2 →+* T :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom fq tx) ty

@[simp] private lemma liftP2_pc {T : Type*} [CommRing T] (fq : ℚ →+* T) (tx ty : T) (r : ℚ) :
    liftP2 fq tx ty (pc r) = fq r := by
  simp [liftP2, pc]

@[simp] private lemma liftP2_px {T : Type*} [CommRing T] (fq : ℚ →+* T) (tx ty : T) :
    liftP2 fq tx ty px = tx := by
  simp [liftP2, px]

@[simp] private lemma liftP2_py {T : Type*} [CommRing T] (fq : ℚ →+* T) (tx ty : T) :
    liftP2 fq tx ty py = ty := by
  simp [liftP2, py]

private noncomputable def lift {T : Type*} [CommRing T] (Δ : P2) (fq : ℚ →+* T)
    (tx ty tz : T) (hrel : tz ^ 2 = liftP2 fq tx ty Δ) : QuadExt Δ →+* T where
  toFun a := liftP2 fq tx ty a.p + liftP2 fq tx ty a.q * tz
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [add_p, add_q, map_add]; ring
  map_mul' a b := by
    simp only [mul_p, mul_q, map_add, map_mul]
    linear_combination -(liftP2 fq tx ty a.q * liftP2 fq tx ty b.q) * hrel

@[simp] private lemma lift_qMap {T : Type*} [CommRing T] (Δ : P2) (fq : ℚ →+* T)
    (tx ty tz : T) (hrel : tz ^ 2 = liftP2 fq tx ty Δ) (r : ℚ) :
    lift Δ fq tx ty tz hrel (qMap Δ r) = fq r := by
  simp [lift, qMap]

@[simp] private lemma lift_xEl {T : Type*} [CommRing T] (Δ : P2) (fq : ℚ →+* T)
    (tx ty tz : T) (hrel : tz ^ 2 = liftP2 fq tx ty Δ) :
    lift Δ fq tx ty tz hrel xEl = tx := by
  simp [lift, xEl]

@[simp] private lemma lift_yEl {T : Type*} [CommRing T] (Δ : P2) (fq : ℚ →+* T)
    (tx ty tz : T) (hrel : tz ^ 2 = liftP2 fq tx ty Δ) :
    lift Δ fq tx ty tz hrel yEl = ty := by
  simp [lift, yEl]

@[simp] private lemma lift_zEl {T : Type*} [CommRing T] (Δ : P2) (fq : ℚ →+* T)
    (tx ty tz : T) (hrel : tz ^ 2 = liftP2 fq tx ty Δ) :
    lift Δ fq tx ty tz hrel zEl = tz := by
  simp [lift, zEl]

private lemma xEl_pow (k : ℕ) : (xEl : QuadExt Δ) ^ k = ⟨px ^ k, 0⟩ := by
  induction k with
  | zero => apply QuadExt.ext <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    apply QuadExt.ext <;> simp [xEl]

private lemma yEl_pow (k : ℕ) : (yEl : QuadExt Δ) ^ k = ⟨py ^ k, 0⟩ := by
  induction k with
  | zero => apply QuadExt.ext <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    apply QuadExt.ext <;> simp [yEl]

private lemma ringHom_ext {T : Type*} [CommRing T] {Δ : P2} (f g : QuadExt Δ →+* T)
    (hq : ∀ r : ℚ, f (qMap Δ r) = g (qMap Δ r))
    (hx : f xEl = g xEl) (hy : f yEl = g yEl) (hz : f zEl = g zEl) : f = g := by
  have hC_eq : ∀ a : P1, f ⟨Polynomial.C a, 0⟩ = g ⟨Polynomial.C a, 0⟩ := by
    intro a
    induction a using Polynomial.induction_on' with
    | h_add a1 a2 h1 h2 =>
      have hadd : (⟨Polynomial.C (a1 + a2), 0⟩ : QuadExt Δ) =
          ⟨Polynomial.C a1, 0⟩ + ⟨Polynomial.C a2, 0⟩ := by apply QuadExt.ext <;> simp
      rw [hadd, map_add, map_add, h1, h2]
    | h_monomial m r =>
      have hmon1 : (⟨Polynomial.C (Polynomial.monomial m r), 0⟩ : QuadExt Δ) = qMap Δ r * xEl ^ m := by
        rw [xEl_pow]
        apply QuadExt.ext
        · simp only [mul_p, qMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_zero, add_zero,
            pc, px, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
        · simp [qMap]
      rw [hmon1, map_mul, map_mul, map_pow, map_pow, hq, hx]
  have hp_eq : ∀ p : P2, f ⟨p, 0⟩ = g ⟨p, 0⟩ := by
    intro p
    induction p using Polynomial.induction_on' with
    | h_add p1 p2 h1 h2 =>
      have hadd : (⟨p1 + p2, 0⟩ : QuadExt Δ) = ⟨p1, 0⟩ + ⟨p2, 0⟩ := by apply QuadExt.ext <;> simp
      rw [hadd, map_add, map_add, h1, h2]
    | h_monomial n a =>
      have hmon : (⟨Polynomial.monomial n a, 0⟩ : QuadExt Δ) = ⟨Polynomial.C a, 0⟩ * yEl ^ n := by
        rw [yEl_pow]
        apply QuadExt.ext <;> simp [py, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, map_mul, map_mul, map_pow, map_pow, hC_eq a, hy]
  ext a
  have ha : a = ⟨a.p, 0⟩ + ⟨a.q, 0⟩ * zEl := by apply QuadExt.ext <;> simp [zEl]
  rw [ha, map_add, map_add, map_mul, map_mul, hp_eq a.p, hp_eq a.q, hz]

end QuadExt

private abbrev R1 : Type := QuadExt Δ1
private abbrev R2 : Type := QuadExt Δ2
private abbrev B0 : Type := QuadExt Δ0

private lemma R1_z_sq : (QuadExt.zEl : R1) ^ 2 = QuadExt.xEl * QuadExt.yEl + 1 := by
  rw [QuadExt.zEl_sq]
  apply QuadExt.ext <;> simp [Δ1, QuadExt.xEl, QuadExt.yEl]

private lemma R2_z_sq : (QuadExt.zEl : R2) ^ 2 = QuadExt.xEl ^ 2 * QuadExt.yEl + 1 := by
  rw [QuadExt.zEl_sq]
  apply QuadExt.ext <;> simp [Δ2, QuadExt.xEl, QuadExt.yEl, sq]

private lemma B0_z_sq : (QuadExt.zEl : B0) ^ 2 = QuadExt.xEl ^ 2 * QuadExt.yEl := by
  rw [QuadExt.zEl_sq]
  apply QuadExt.ext <;> simp [Δ0, QuadExt.xEl, QuadExt.yEl, sq]

/-! ### Part 1: Explicit isomorphism R1[T] ≃+* R2[w] -/

private noncomputable def phiR1ToPolyR2 : R1 →+* Polynomial R2 :=
  let fq : ℚ →+* Polynomial R2 := Polynomial.C.comp (QuadExt.qMap Δ2)
  let x2 : Polynomial R2 := Polynomial.C QuadExt.xEl
  let y2 : Polynomial R2 := Polynomial.C QuadExt.yEl
  let z2 : Polynomial R2 := Polynomial.C QuadExt.zEl
  let w : Polynomial R2 := Polynomial.X
  have hz2_sq : z2 ^ 2 = x2 ^ 2 * y2 + 1 := by
    dsimp [x2, y2, z2]
    rw [← map_pow, ← map_pow, ← map_mul, ← map_one Polynomial.C, ← map_add, R2_z_sq]
  QuadExt.lift Δ1 fq x2 (x2 * y2 - 2 * z2 * w + x2 * w ^ 2) (z2 - x2 * w) (by
    simp only [Δ1, map_add, map_mul, map_one, QuadExt.liftP2_px, QuadExt.liftP2_py]
    linear_combination hz2_sq)

private noncomputable def phiPoly : Polynomial R1 →+* Polynomial R2 :=
  let x2 : Polynomial R2 := Polynomial.C QuadExt.xEl
  let y2 : Polynomial R2 := Polynomial.C QuadExt.yEl
  let z2 : Polynomial R2 := Polynomial.C QuadExt.zEl
  let w : Polynomial R2 := Polynomial.X
  let half : Polynomial R2 := Polynomial.C (QuadExt.qMap Δ2 (1 / 2 : ℚ))
  let Timg : Polynomial R2 :=
    half * (z2 * y2 + 3 * z2 * w ^ 2 - 3 * x2 * y2 * w - x2 * w ^ 3)
  Polynomial.eval₂RingHom phiR1ToPolyR2 Timg

private noncomputable def psiR2ToPolyR1 : R2 →+* Polynomial R1 :=
  let fq : ℚ →+* Polynomial R1 := Polynomial.C.comp (QuadExt.qMap Δ1)
  let x1 : Polynomial R1 := Polynomial.C QuadExt.xEl
  let y1 : Polynomial R1 := Polynomial.C QuadExt.yEl
  let z1 : Polynomial R1 := Polynomial.C QuadExt.zEl
  let T : Polynomial R1 := Polynomial.X
  let half : Polynomial R1 := Polynomial.C (QuadExt.qMap Δ1 (1 / 2 : ℚ))
  let W : Polynomial R1 := -half * z1 * y1 + x1 * T
  have h2half : (2 : Polynomial R1) * half = 1 := by
    have h : fq ((2 : ℚ) * (1 / 2 : ℚ)) = fq 1 := congrArg fq (by norm_num)
    rw [map_mul, map_ofNat, map_one] at h
    exact h
  have hz1_sq : z1 ^ 2 = x1 * y1 + 1 := by
    dsimp [x1, y1, z1]
    rw [← map_pow, ← map_mul, ← map_one Polynomial.C, ← map_add, R1_z_sq]
  QuadExt.lift Δ2 fq x1 (-y1 ^ 2 + 2 * z1 * T + W ^ 2) (z1 + x1 * W) (by
    simp only [Δ2, map_add, map_mul, map_pow, map_one, QuadExt.liftP2_px, QuadExt.liftP2_py]
    dsimp [W]
    linear_combination (1 - x1 * y1) * hz1_sq - (x1 * y1 * z1 ^ 2) * h2half)

private noncomputable def psiPoly : Polynomial R2 →+* Polynomial R1 :=
  let x1 : Polynomial R1 := Polynomial.C QuadExt.xEl
  let y1 : Polynomial R1 := Polynomial.C QuadExt.yEl
  let z1 : Polynomial R1 := Polynomial.C QuadExt.zEl
  let T : Polynomial R1 := Polynomial.X
  let half : Polynomial R1 := Polynomial.C (QuadExt.qMap Δ1 (1 / 2 : ℚ))
  let W : Polynomial R1 := -half * z1 * y1 + x1 * T
  Polynomial.eval₂RingHom psiR2ToPolyR1 W

private lemma eq_of_mul_two_eq {A : Type*} [CommRing A] {h a b : A}
    (hh : (2 : A) * h = 1) (hab : (2 : A) * a = 2 * b) : a = b := by
  calc a = 1 * a := (one_mul a).symm
    _ = h * (2 * a) := by linear_combination -a * hh
    _ = h * (2 * b) := by rw [hab]
    _ = b := by linear_combination b * hh

private lemma psiPoly_comp_phiPoly : psiPoly.comp phiPoly = RingHom.id (Polynomial R1) := by
  let fq : ℚ →+* Polynomial R1 := Polynomial.C.comp (QuadExt.qMap Δ1)
  let x1 : Polynomial R1 := Polynomial.C QuadExt.xEl
  let y1 : Polynomial R1 := Polynomial.C QuadExt.yEl
  let z1 : Polynomial R1 := Polynomial.C QuadExt.zEl
  let T : Polynomial R1 := Polynomial.X
  let half : Polynomial R1 := Polynomial.C (QuadExt.qMap Δ1 (1 / 2 : ℚ))
  let W : Polynomial R1 := -half * z1 * y1 + x1 * T
  have h2half : (2 : Polynomial R1) * half = 1 := by
    have h : fq ((2 : ℚ) * (1 / 2 : ℚ)) = fq 1 := congrArg fq (by norm_num)
    rw [map_mul, map_ofNat, map_one] at h
    exact h
  have hz1_sq : z1 ^ 2 = x1 * y1 + 1 := by
    dsimp [x1, y1, z1]
    rw [← map_pow, ← map_mul, ← map_one Polynomial.C, ← map_add, R1_z_sq]
  have hpsi_C : ∀ a : R2, psiPoly (Polynomial.C a) = psiR2ToPolyR1 a := fun a => by
    dsimp [psiPoly, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_C _ _
  have hphi_C : ∀ a : R1, phiPoly (Polynomial.C a) = phiR1ToPolyR2 a := fun a => by
    dsimp [phiPoly, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_C _ _
  have hpsi_q : ∀ r : ℚ, psiPoly (Polynomial.C (QuadExt.qMap Δ2 r)) = Polynomial.C (QuadExt.qMap Δ1 r) := by
    intro r; rw [hpsi_C]; simp [psiR2ToPolyR1]
  have hpsi_half : psiPoly (Polynomial.C (QuadExt.qMap Δ2 (1 / 2 : ℚ))) = half := hpsi_q (1 / 2)
  have hpsi_x2 : psiPoly (Polynomial.C QuadExt.xEl) = x1 := by rw [hpsi_C]; simp [psiR2ToPolyR1, x1]
  have hpsi_y2 : psiPoly (Polynomial.C QuadExt.yEl) = -y1 ^ 2 + 2 * z1 * T + W ^ 2 := by
    rw [hpsi_C]; simp [psiR2ToPolyR1, x1, y1, z1, T, half, W]
  have hpsi_z2 : psiPoly (Polynomial.C QuadExt.zEl) = z1 + x1 * W := by
    rw [hpsi_C]; simp [psiR2ToPolyR1, x1, y1, z1, T, half, W]
  have hpsi_w : psiPoly Polynomial.X = W := by
    dsimp [psiPoly, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_X _ _
  apply Polynomial.ringHom_ext'
  · apply QuadExt.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, hphi_C]
      simp [phiR1ToPolyR2, hpsi_q]
    · simp only [RingHom.comp_apply, RingHom.id_apply, hphi_C]
      simp [phiR1ToPolyR2, hpsi_x2, x1]
    · simp only [RingHom.comp_apply, RingHom.id_apply, hphi_C]
      simp only [phiR1ToPolyR2, QuadExt.lift_yEl, map_add, map_sub, map_mul, map_pow, map_ofNat,
        hpsi_x2, hpsi_y2, hpsi_z2, hpsi_w]
      change x1 * (-y1 ^ 2 + 2 * z1 * T + W ^ 2) - 2 * (z1 + x1 * W) * W + x1 * W ^ 2 = y1
      dsimp [W]
      linear_combination y1 * hz1_sq + (z1 ^ 2 * y1) * h2half
    · simp only [RingHom.comp_apply, RingHom.id_apply, hphi_C]
      simp only [phiR1ToPolyR2, QuadExt.lift_zEl, map_sub, map_mul, hpsi_x2, hpsi_z2, hpsi_w]
      change z1 + x1 * W - x1 * W = z1
      ring
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    have hphiX : phiPoly Polynomial.X =
        Polynomial.C (QuadExt.qMap Δ2 (1 / 2 : ℚ)) *
          (Polynomial.C QuadExt.zEl * Polynomial.C QuadExt.yEl +
           3 * Polynomial.C QuadExt.zEl * Polynomial.X ^ 2 -
           3 * Polynomial.C QuadExt.xEl * Polynomial.C QuadExt.yEl * Polynomial.X -
           Polynomial.C QuadExt.xEl * Polynomial.X ^ 3) := by
      dsimp [phiPoly, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_X _ _
    rw [hphiX]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat,
      hpsi_half, hpsi_x2, hpsi_y2, hpsi_z2, hpsi_w]
    set lhs := half * ((z1 + x1 * W) * (-y1 ^ 2 + 2 * z1 * T + W ^ 2) +
      3 * (z1 + x1 * W) * W ^ 2 - 3 * x1 * (-y1 ^ 2 + 2 * z1 * T + W ^ 2) * W - x1 * W ^ 3)
    change lhs = T
    apply eq_of_mul_two_eq h2half
    apply eq_of_mul_two_eq h2half
    apply eq_of_mul_two_eq h2half
    apply eq_of_mul_two_eq h2half
    have h2W : 2 * W = -z1 * y1 + 2 * x1 * T := by
      dsimp [W]; linear_combination -(z1 * y1) * h2half
    have h16lhs : 2 * (2 * (2 * (2 * lhs))) =
        (2 * z1 + x1 * (2 * W)) * (-4 * y1 ^ 2 + 8 * z1 * T + (2 * W) ^ 2) +
        3 * (2 * z1 + x1 * (2 * W)) * (2 * W) ^ 2 -
        3 * x1 * (-4 * y1 ^ 2 + 8 * z1 * T + (2 * W) ^ 2) * (2 * W) -
        x1 * (2 * W) ^ 3 := by
      dsimp [lhs]
      linear_combination
        ((2 * z1 + 2 * x1 * W) * (-4 * y1 ^ 2 + 8 * z1 * T + 4 * W ^ 2) +
         12 * (2 * z1 + 2 * x1 * W) * W ^ 2 -
         6 * x1 * (-4 * y1 ^ 2 + 8 * z1 * T + 4 * W ^ 2) * W -
         8 * x1 * W ^ 3) * h2half
    rw [h16lhs, h2W]
    linear_combination (16 * T + 8 * y1 ^ 2 * z1 - 16 * x1 * y1 * T) * hz1_sq

private lemma phiPoly_comp_psiPoly : phiPoly.comp psiPoly = RingHom.id (Polynomial R2) := by
  let fq : ℚ →+* Polynomial R2 := Polynomial.C.comp (QuadExt.qMap Δ2)
  let x2 : Polynomial R2 := Polynomial.C QuadExt.xEl
  let y2 : Polynomial R2 := Polynomial.C QuadExt.yEl
  let z2 : Polynomial R2 := Polynomial.C QuadExt.zEl
  let w : Polynomial R2 := Polynomial.X
  let half : Polynomial R2 := Polynomial.C (QuadExt.qMap Δ2 (1 / 2 : ℚ))
  let y1 : Polynomial R2 := x2 * y2 - 2 * z2 * w + x2 * w ^ 2
  let z1 : Polynomial R2 := z2 - x2 * w
  let Timg : Polynomial R2 :=
    half * (z2 * y2 + 3 * z2 * w ^ 2 - 3 * x2 * y2 * w - x2 * w ^ 3)
  have h2half : (2 : Polynomial R2) * half = 1 := by
    have h : fq ((2 : ℚ) * (1 / 2 : ℚ)) = fq 1 := congrArg fq (by norm_num)
    rw [map_mul, map_ofNat, map_one] at h
    exact h
  have hz2_sq : z2 ^ 2 = x2 ^ 2 * y2 + 1 := by
    dsimp [x2, y2, z2]
    rw [← map_pow, ← map_pow, ← map_mul, ← map_one Polynomial.C, ← map_add, R2_z_sq]
  have hpsi_C : ∀ a : R2, psiPoly (Polynomial.C a) = psiR2ToPolyR1 a := fun a => by
    dsimp [psiPoly, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_C _ _
  have hphi_C : ∀ a : R1, phiPoly (Polynomial.C a) = phiR1ToPolyR2 a := fun a => by
    dsimp [phiPoly, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_C _ _
  have hphi_q : ∀ r : ℚ, phiPoly (Polynomial.C (QuadExt.qMap Δ1 r)) = Polynomial.C (QuadExt.qMap Δ2 r) := by
    intro r; rw [hphi_C]; simp [phiR1ToPolyR2]
  have hphi_half : phiPoly (Polynomial.C (QuadExt.qMap Δ1 (1 / 2 : ℚ))) = half := hphi_q (1 / 2)
  have hphi_x1 : phiPoly (Polynomial.C QuadExt.xEl) = x2 := by rw [hphi_C]; simp [phiR1ToPolyR2, x2]
  have hphi_y1 : phiPoly (Polynomial.C QuadExt.yEl) = y1 := by
    rw [hphi_C]; simp [phiR1ToPolyR2, x2, y2, z2, w, y1]
  have hphi_z1 : phiPoly (Polynomial.C QuadExt.zEl) = z1 := by
    rw [hphi_C]; simp [phiR1ToPolyR2, x2, z2, w, z1]
  have hphi_T : phiPoly Polynomial.X = Timg := by
    dsimp [phiPoly, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_X _ _
  have h2T : 2 * Timg = z2 * y2 + 3 * z2 * w ^ 2 - 3 * x2 * y2 * w - x2 * w ^ 3 := by
    dsimp [Timg]
    linear_combination (z2 * y2 + 3 * z2 * w ^ 2 - 3 * x2 * y2 * w - x2 * w ^ 3) * h2half
  have hW_eq : -half * z1 * y1 + x2 * Timg = w := by
    apply eq_of_mul_two_eq h2half
    have h1 : 2 * (-half * z1 * y1 + x2 * Timg) = -z1 * y1 + x2 * (2 * Timg) := by
      linear_combination -(z1 * y1) * h2half
    rw [h1, h2T]
    dsimp [y1, z1]
    linear_combination (2 * w) * hz2_sq
  apply Polynomial.ringHom_ext'
  · apply QuadExt.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, hpsi_C]
      simp [psiR2ToPolyR1, hphi_q]
    · simp only [RingHom.comp_apply, RingHom.id_apply, hpsi_C]
      simp [psiR2ToPolyR1, hphi_x1, x2]
    · simp only [RingHom.comp_apply, RingHom.id_apply, hpsi_C]
      simp only [psiR2ToPolyR1, QuadExt.lift_yEl, map_add, map_sub, map_neg, map_mul, map_pow,
        map_ofNat, hphi_half, hphi_x1, hphi_y1, hphi_z1, hphi_T]
      change -y1 ^ 2 + 2 * z1 * Timg + (-half * z1 * y1 + x2 * Timg) ^ 2 = y2
      rw [hW_eq]
      apply eq_of_mul_two_eq h2half
      apply eq_of_mul_two_eq h2half
      have h4 : 2 * (2 * (-y1 ^ 2 + 2 * z1 * Timg + w ^ 2)) =
          -4 * y1 ^ 2 + 4 * z1 * (2 * Timg) + 4 * w ^ 2 := by ring
      rw [h4, h2T]
      dsimp [y1, z1]
      linear_combination (-4 * w ^ 2 + 4 * y2) * hz2_sq
    · simp only [RingHom.comp_apply, RingHom.id_apply, hpsi_C]
      simp only [psiR2ToPolyR1, QuadExt.lift_zEl, map_add, map_neg, map_mul,
        hphi_half, hphi_x1, hphi_y1, hphi_z1, hphi_T]
      change z1 + x2 * (-half * z1 * y1 + x2 * Timg) = z2
      rw [hW_eq]
      dsimp [z1]; ring
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    have hpsiX : psiPoly Polynomial.X =
        -Polynomial.C (QuadExt.qMap Δ1 (1 / 2 : ℚ)) * Polynomial.C QuadExt.zEl *
          Polynomial.C QuadExt.yEl + Polynomial.C QuadExt.xEl * Polynomial.X := by
      dsimp [psiPoly, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_X _ _
    rw [hpsiX]
    simp only [map_add, map_neg, map_mul, hphi_half, hphi_x1, hphi_y1, hphi_z1, hphi_T]
    exact hW_eq

private noncomputable def polyR1EquivPolyR2 : Polynomial R1 ≃+* Polynomial R2 where
  toFun := phiPoly
  invFun := psiPoly
  left_inv x := RingHom.congr_fun psiPoly_comp_phiPoly x
  right_inv x := RingHom.congr_fun phiPoly_comp_psiPoly x
  map_mul' := map_mul phiPoly
  map_add' := map_add phiPoly

/-! ### Part 2: Locally Nilpotent Derivations and Makar-Limanov Invariant -/

private structure LND (A : Type*) [CommRing A] where
  toFun : A → A
  map_add' : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul' : ∀ a b, toFun (a * b) = a * toFun b + toFun a * b
  locally_nilpotent' : ∀ a, ∃ n : ℕ, toFun^[n] a = 0

namespace LND

variable {A : Type*} [CommRing A]

private lemma map_zero (D : LND A) : D.toFun 0 = 0 := by
  have h := D.map_add' 0 0
  rw [add_zero] at h
  have h2 : D.toFun 0 + 0 = D.toFun 0 + D.toFun 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private lemma map_one (D : LND A) : D.toFun 1 = 0 := by
  have h := D.map_mul' 1 1
  simp only [mul_one, one_mul] at h
  have h2 : D.toFun 1 + 0 = D.toFun 1 + D.toFun 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private lemma map_neg (D : LND A) (a : A) : D.toFun (-a) = -D.toFun a := by
  have h := D.map_add' a (-a)
  rw [add_neg_cancel, D.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma map_sub (D : LND A) (a b : A) : D.toFun (a - b) = D.toFun a - D.toFun b := by
  rw [sub_eq_add_neg, D.map_add', D.map_neg, sub_eq_add_neg]

private lemma map_natCast (D : LND A) (n : ℕ) : D.toFun (n : A) = 0 := by
  induction n with
  | zero => simpa using D.map_zero
  | succ n ih => rw [Nat.cast_succ, D.map_add', ih, D.map_one, add_zero]

private lemma map_natCast_mul (D : LND A) (n : ℕ) (a : A) :
    D.toFun ((n : A) * a) = (n : A) * D.toFun a := by
  rw [D.map_mul', D.map_natCast, zero_mul, add_zero]

private lemma map_intCast (D : LND A) (n : ℤ) : D.toFun (n : A) = 0 := by
  cases n with
  | ofNat m => simpa using D.map_natCast m
  | negSucc m =>
    rw [Int.cast_negSucc, D.map_neg, D.map_natCast, neg_zero]

private lemma map_pow (D : LND A) (a : A) :
    ∀ n : ℕ, D.toFun (a ^ n) = (n : A) * a ^ (n - 1) * D.toFun a
  | 0 => by simp [D.map_one]
  | n + 1 => by
    rw [pow_succ, D.map_mul', map_pow D a n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ]
      ring

private lemma map_sum (D : LND A) {ι : Type*} (s : Finset ι) (f : ι → A) :
    D.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, D.toFun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_zero]
  | @insert x s hx ih => rw [Finset.sum_insert hx, D.map_add', ih, Finset.sum_insert hx]

private lemma iter_add (D : LND A) (n : ℕ) (a b : A) :
    D.toFun^[n] (a + b) = D.toFun^[n] a + D.toFun^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, D.map_add']

private lemma iter_zero (D : LND A) (n : ℕ) : D.toFun^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, D.map_zero]

private lemma iter_mul (D : LND A) (a b : A) : ∀ n : ℕ,
    D.toFun^[n] (a * b) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : A) * D.toFun^[i] a * D.toFun^[n - i] b
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', iter_mul D a b n, D.map_sum]
    have hstep : ∀ i ∈ Finset.range (n + 1),
        D.toFun ((n.choose i : A) * D.toFun^[i] a * D.toFun^[n - i] b) =
        (n.choose i : A) * D.toFun^[i] a * D.toFun^[n - i + 1] b +
        (n.choose i : A) * D.toFun^[i + 1] a * D.toFun^[n - i] b := by
      intro i _
      rw [mul_assoc, D.map_natCast_mul, D.map_mul']
      simp only [Function.iterate_succ_apply']
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => (n.choose i : A) * D.toFun^[i] a * D.toFun^[n - i + 1] b)]
    rw [Finset.sum_range_succ (fun i => (n.choose i : A) * D.toFun^[i + 1] a * D.toFun^[n - i] b)]
    rw [Finset.sum_range_succ' (fun i => ((n + 1).choose i : A) * D.toFun^[i] a * D.toFun^[n + 1 - i] b)]
    rw [Finset.sum_range_succ (fun i => ((n + 1).choose (i + 1) : A) * D.toFun^[i + 1] a * D.toFun^[n + 1 - (i + 1)] b)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.add_sub_add_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq]
    have hmid :
        (∑ k ∈ Finset.range n, (n.choose (k + 1) : A) * D.toFun^[k + 1] a * D.toFun^[n - (k + 1) + 1] b) +
        (∑ k ∈ Finset.range n, (n.choose k : A) * D.toFun^[k + 1] a * D.toFun^[n - k] b) =
        ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : A) * D.toFun^[k + 1] a * D.toFun^[n - k] b := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub : n - (k + 1) + 1 = n - k := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    linear_combination hmid

private lemma map_qMap {Δ : P2} (D : LND (QuadExt Δ)) (r : ℚ) :
    D.toFun (QuadExt.qMap Δ r) = 0 := by
  have h1 : (r.den : QuadExt Δ) * QuadExt.qMap Δ r = (r.num : QuadExt Δ) := by
    have hne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hrat : (r.den : ℚ) * r = (r.num : ℚ) := by
      conv_lhs => arg 2; rw [← Rat.num_div_den r]
      exact mul_div_cancel₀ _ hne
    have hmap := congrArg (QuadExt.qMap Δ) hrat
    rw [map_mul, _root_.map_natCast, _root_.map_intCast] at hmap
    exact hmap
  have h2 := congrArg D.toFun h1
  rw [D.map_natCast_mul, D.map_intCast] at h2
  have hinv : QuadExt.qMap Δ (r.den : ℚ)⁻¹ * (r.den : QuadExt Δ) = 1 := by
    have hne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hrat : (r.den : ℚ)⁻¹ * (r.den : ℚ) = 1 := inv_mul_cancel₀ hne
    have hmap := congrArg (QuadExt.qMap Δ) hrat
    rw [map_mul, _root_.map_natCast, _root_.map_one] at hmap
    exact hmap
  calc D.toFun (QuadExt.qMap Δ r)
      = 1 * D.toFun (QuadExt.qMap Δ r) := (one_mul _).symm
    _ = QuadExt.qMap Δ (r.den : ℚ)⁻¹ * ((r.den : QuadExt Δ) * D.toFun (QuadExt.qMap Δ r)) := by
        rw [← mul_assoc, hinv]
    _ = 0 := by rw [h2, mul_zero]

private lemma map_qMap_mul {Δ : P2} (D : LND (QuadExt Δ)) (r : ℚ) (a : QuadExt Δ) :
    D.toFun (QuadExt.qMap Δ r * a) = QuadExt.qMap Δ r * D.toFun a := by
  rw [D.map_mul', D.map_qMap, zero_mul, add_zero]

open Classical in
private noncomputable def ldeg (D : LND A) (a : A) : ℕ :=
  Nat.find (D.locally_nilpotent' a) - 1

private lemma iter_eq_zero_of_gt_ldeg (D : LND A) {a : A} (ha : a ≠ 0) {k : ℕ}
    (hk : D.ldeg a < k) : D.toFun^[k] a = 0 := by
  classical
  have hpos : 1 ≤ Nat.find (D.locally_nilpotent' a) := by
    by_contra h0
    have hz : Nat.find (D.locally_nilpotent' a) = 0 := by omega
    have hspec := Nat.find_spec (D.locally_nilpotent' a)
    rw [hz] at hspec
    exact ha hspec
  have hge : Nat.find (D.locally_nilpotent' a) ≤ k := by dsimp [ldeg] at hk; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [add_comm, Function.iterate_add_apply, Nat.find_spec (D.locally_nilpotent' a), D.iter_zero]

private lemma iter_ldeg_ne_zero (D : LND A) {a : A} (ha : a ≠ 0) :
    D.toFun^[D.ldeg a] a ≠ 0 := by
  classical
  have hpos : 1 ≤ Nat.find (D.locally_nilpotent' a) := by
    by_contra h0
    have hz : Nat.find (D.locally_nilpotent' a) = 0 := by omega
    have hspec := Nat.find_spec (D.locally_nilpotent' a)
    rw [hz] at hspec
    exact ha hspec
  have hlt : D.ldeg a < Nat.find (D.locally_nilpotent' a) := by dsimp [ldeg]; omega
  exact Nat.find_min (D.locally_nilpotent' a) hlt

private lemma ldeg_eq_zero_iff (D : LND A) {a : A} (ha : a ≠ 0) :
    D.ldeg a = 0 ↔ D.toFun a = 0 := by
  classical
  constructor
  · intro h0
    have h1 := D.iter_eq_zero_of_gt_ldeg ha (show D.ldeg a < 1 by omega)
    simpa using h1
  · intro h0
    have hle : Nat.find (D.locally_nilpotent' a) ≤ 1 := Nat.find_min' _ (by simpa using h0)
    dsimp [ldeg]; omega

private lemma ldeg_deriv (D : LND A) {a : A} (hda : D.toFun a ≠ 0) :
    D.ldeg (D.toFun a) + 1 = D.ldeg a := by
  classical
  have ha : a ≠ 0 := fun h0 => hda (by rw [h0, D.map_zero])
  have hpos_a : 1 ≤ D.ldeg a := by
    by_contra h0
    have : D.ldeg a = 0 := by omega
    exact hda ((D.ldeg_eq_zero_iff ha).mp this)
  have hda_zero : D.toFun^[D.ldeg a] (D.toFun a) = 0 := by
    rw [← Function.iterate_succ_apply]
    exact D.iter_eq_zero_of_gt_ldeg ha (Nat.lt_succ_self _)
  have hfind_le : Nat.find (D.locally_nilpotent' (D.toFun a)) ≤ D.ldeg a :=
    Nat.find_min' _ hda_zero
  have hfind_ge : D.ldeg a ≤ Nat.find (D.locally_nilpotent' (D.toFun a)) := by
    by_contra hlt
    push_neg at hlt
    have hspec := Nat.find_spec (D.locally_nilpotent' (D.toFun a))
    rw [← Function.iterate_succ_apply] at hspec
    have hmin := Nat.find_min' (D.locally_nilpotent' a) hspec
    simp only [Nat.succ_eq_add_one] at hmin
    dsimp [ldeg] at hlt hpos_a
    omega
  have heq : Nat.find (D.locally_nilpotent' (D.toFun a)) = D.ldeg a := le_antisymm hfind_le hfind_ge
  dsimp [ldeg] at heq hpos_a ⊢
  omega

private lemma ldeg_mul [IsDomain A] [CharZero A] (D : LND A) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    D.ldeg (a * b) = D.ldeg a + D.ldeg b := by
  classical
  set m := D.ldeg a
  set k := D.ldeg b
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hzero : D.toFun^[m + k + 1] (a * b) = 0 := by
    rw [D.iter_mul]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases him : m < i
    · rw [D.iter_eq_zero_of_gt_ldeg ha him, mul_zero, zero_mul]
    · have hik : k < m + k + 1 - i := by omega
      rw [D.iter_eq_zero_of_gt_ldeg hb hik, mul_zero]
  have hne : D.toFun^[m + k] (a * b) ≠ 0 := by
    rw [D.iter_mul]
    have hsum : ∑ i ∈ Finset.range (m + k + 1),
        ((m + k).choose i : A) * D.toFun^[i] a * D.toFun^[m + k - i] b =
        ((m + k).choose m : A) * D.toFun^[m] a * D.toFun^[k] b := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro i _ him
        by_cases hgt : m < i
        · rw [D.iter_eq_zero_of_gt_ldeg ha hgt, mul_zero, zero_mul]
        · have hgt2 : k < m + k - i := by omega
          rw [D.iter_eq_zero_of_gt_ldeg hb hgt2, mul_zero]
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    rw [hsum]
    have hc : ((m + k).choose m : A) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right m k))
    exact mul_ne_zero (mul_ne_zero hc (D.iter_ldeg_ne_zero ha)) (D.iter_ldeg_ne_zero hb)
  have hle : Nat.find (D.locally_nilpotent' (a * b)) ≤ m + k + 1 := Nat.find_min' _ hzero
  have hgt : m + k < Nat.find (D.locally_nilpotent' (a * b)) := by
    by_contra hle2
    push_neg at hle2
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle2
    have : D.toFun^[m + k] (a * b) = 0 := by
      rw [ht, add_comm, Function.iterate_add_apply, Nat.find_spec (D.locally_nilpotent' (a * b)),
          D.iter_zero]
    exact hne this
  have hfind : Nat.find (D.locally_nilpotent' (a * b)) = m + k + 1 := by omega
  dsimp [ldeg]; omega

private lemma eq_zero_of_mul_dvd [IsDomain A] [CharZero A] (D : LND A) {a b : A}
    (_ha : a ≠ 0) (hb : b ≠ 0) (hdeg : D.ldeg b = D.ldeg a) (hdvd : b ∣ D.toFun a) :
    D.toFun a = 0 := by
  by_contra hda
  rcases hdvd with ⟨c, hc⟩
  have hc0 : c ≠ 0 := fun h0 => hda (by rw [hc, h0, mul_zero])
  have h1 := D.ldeg_deriv hda
  have h2 : D.ldeg (D.toFun a) = D.ldeg b + D.ldeg c := by
    rw [hc, D.ldeg_mul hb hc0]
  omega

private lemma eq_zero_of_dvd [IsDomain A] [CharZero A] (D : LND A) {a : A}
    (ha : a ≠ 0) (hdvd : a ∣ D.toFun a) : D.toFun a = 0 :=
  D.eq_zero_of_mul_dvd ha ha rfl hdvd

private def conj {B : Type*} [CommRing B] (e : A ≃+* B) (D : LND A) : LND B where
  toFun b := e (D.toFun (e.symm b))
  map_add' x y := by simp [D.map_add']
  map_mul' x y := by simp [D.map_mul']
  locally_nilpotent' b := by
    obtain ⟨n, hn⟩ := D.locally_nilpotent' (e.symm b)
    refine ⟨n, ?_⟩
    have hiter : ∀ k : ℕ, (fun x => e (D.toFun (e.symm x)))^[k] b = e (D.toFun^[k] (e.symm b)) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp
    rw [hiter, hn, _root_.map_zero]

end LND

private def InML (A : Type*) [CommRing A] (a : A) : Prop :=
  ∀ D : LND A, D.toFun a = 0

private def HasNonUnitInML (A : Type*) [CommRing A] : Prop :=
  ∃ a : A, a ≠ 0 ∧ ¬ IsUnit a ∧ InML A a

private lemma hasNonUnitInML_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (h : HasNonUnitInML A) : HasNonUnitInML B := by
  rcases h with ⟨a, ha0, hnu, hml⟩
  refine ⟨e a, fun h0 => ha0 (e.injective (h0.trans (map_zero e).symm)), ?_, ?_⟩
  · intro hu
    exact hnu (by simpa using hu.map e.symm.toRingHom)
  · intro D
    have h0 := hml (D.conj e.symm)
    change e.symm (D.toFun (e a)) = 0 at h0
    exact e.symm.injective (h0.trans (map_zero e.symm).symm)

/-! ### Part 3: R1 has no nonzero non-unit in ML(R1) -/

private noncomputable def wR1 (a : R1) : ℕ :=
  max (if a.p = 0 then 0 else 2 * a.p.natDegree + 1)
      (if a.q = 0 then 0 else 2 * a.q.natDegree + 2)

private lemma wR1_eq_zero_iff (a : R1) : wR1 a = 0 ↔ a = 0 := by
  dsimp [wR1]
  constructor
  · intro h
    have hp : a.p = 0 := by
      by_contra hp0; simp [hp0] at h
    have hq : a.q = 0 := by
      by_contra hq0; simp [hq0] at h
    apply QuadExt.ext <;> simp [hp, hq]
  · rintro rfl; simp

private noncomputable def D1Fun (a : R1) : R1 :=
  ⟨2 * Δ1 * Polynomial.derivative a.q + px * a.q, 2 * Polynomial.derivative a.p⟩

private lemma Δ1_deriv : Polynomial.derivative Δ1 = px := by
  dsimp [Δ1, px, py]
  simp [Polynomial.derivative_add, Polynomial.derivative_mul]

private lemma wR1_D1Fun_lt {a : R1} (ha : a ≠ 0) : wR1 (D1Fun a) < wR1 a := by
  have hwa : 0 < wR1 a := Nat.pos_of_ne_zero (fun h => ha ((wR1_eq_zero_iff a).mp h))
  change max (if (D1Fun a).p = 0 then 0 else 2 * (D1Fun a).p.natDegree + 1)
             (if (D1Fun a).q = 0 then 0 else 2 * (D1Fun a).q.natDegree + 2) < wR1 a
  dsimp only [D1Fun]
  apply max_lt
  · split_ifs with h1
    · exact hwa
    · have hq0 : a.q ≠ 0 := by
        intro h0; apply h1; simp [h0]
      have hΔ1_deg : Δ1.natDegree ≤ 1 := by
        dsimp [Δ1, px, py]
        calc (Polynomial.C Polynomial.X * Polynomial.X + 1).natDegree
            ≤ max (Polynomial.C Polynomial.X * Polynomial.X).natDegree (1 : P2).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max ((Polynomial.C Polynomial.X : P2).natDegree + (Polynomial.X : P2).natDegree) 0 := by
              simp [Polynomial.natDegree_mul_le]
          _ ≤ 1 := by simp
      have hterm1 : (2 * Δ1 * Polynomial.derivative a.q).natDegree ≤ a.q.natDegree := by
        by_cases hdq : Polynomial.derivative a.q = 0
        · simp [hdq]
        · calc (2 * Δ1 * Polynomial.derivative a.q).natDegree
              ≤ (2 * Δ1).natDegree + (Polynomial.derivative a.q).natDegree := Polynomial.natDegree_mul_le
            _ ≤ (2 : P2).natDegree + Δ1.natDegree + (a.q.natDegree - 1) := by
                have := Polynomial.natDegree_mul_le (p := (2 : P2)) (q := Δ1)
                have := Polynomial.natDegree_derivative_le a.q
                omega
            _ ≤ a.q.natDegree := by
                have h2d : (2 : P2).natDegree = 0 := Polynomial.natDegree_ofNat 2
                have hqpos : 1 ≤ a.q.natDegree := by
                  by_contra h0
                  have hqdeg0 : a.q.natDegree = 0 := by omega
                  have : a.q = Polynomial.C (a.q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg0
                  rw [this, Polynomial.derivative_C] at hdq
                  exact hdq rfl
                omega
      have hterm2 : (px * a.q).natDegree ≤ a.q.natDegree := by
        calc (px * a.q).natDegree ≤ px.natDegree + a.q.natDegree := Polynomial.natDegree_mul_le
          _ = a.q.natDegree := by simp [px]
      have hsum : (2 * Δ1 * Polynomial.derivative a.q + px * a.q).natDegree ≤ a.q.natDegree :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le hterm1 hterm2)
      have hle : 2 * a.q.natDegree + 2 ≤ wR1 a := by
        dsimp [wR1]; simp only [hq0, ↓reduceIte]; exact le_max_right _ _
      omega
  · split_ifs with h2
    · exact hwa
    · have hp0 : a.p ≠ 0 := by
        intro h0; apply h2; simp [h0]
      have hdp : Polynomial.derivative a.p ≠ 0 := by
        intro h0; apply h2; simp [h0]
      have hppos : 1 ≤ a.p.natDegree := by
        by_contra h0
        have hpdeg0 : a.p.natDegree = 0 := by omega
        have : a.p = Polynomial.C (a.p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpdeg0
        rw [this, Polynomial.derivative_C] at hdp
        exact hdp rfl
      have hdeg : (2 * Polynomial.derivative a.p).natDegree ≤ a.p.natDegree - 1 := by
        calc (2 * Polynomial.derivative a.p).natDegree
            ≤ (2 : P2).natDegree + (Polynomial.derivative a.p).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + (a.p.natDegree - 1) := by
              have h2d : (2 : P2).natDegree = 0 := Polynomial.natDegree_ofNat 2
              have := Polynomial.natDegree_derivative_le a.p
              omega
          _ = a.p.natDegree - 1 := by omega
      have hle : 2 * a.p.natDegree + 1 ≤ wR1 a := by
        dsimp [wR1]; simp only [hp0, ↓reduceIte]; exact le_max_left _ _
      omega

private noncomputable def D1 : LND R1 where
  toFun := D1Fun
  map_add' a b := by
    apply QuadExt.ext <;> simp [D1Fun, Polynomial.derivative_add] <;> ring
  map_mul' a b := by
    apply QuadExt.ext
    · simp only [D1Fun, QuadExt.mul_p, QuadExt.mul_q, QuadExt.add_p,
        Polynomial.derivative_add, Polynomial.derivative_mul, Δ1_deriv]
      ring
    · simp only [D1Fun, QuadExt.mul_p, QuadExt.mul_q, QuadExt.add_q,
        Polynomial.derivative_add, Polynomial.derivative_mul, Δ1_deriv]
      ring
  locally_nilpotent' a := by
    suffices ∀ n : ℕ, ∀ x : R1, wR1 x ≤ n → D1Fun^[n] x = 0 from ⟨wR1 a, this (wR1 a) a le_rfl⟩
    intro n
    induction n with
    | zero =>
      intro x hx
      have h0 : wR1 x = 0 := by omega
      exact (wR1_eq_zero_iff x).mp h0
    | succ n ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        have hzero : ∀ k : ℕ, D1Fun^[k] 0 = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk]
            apply QuadExt.ext <;> simp [D1Fun]
        exact hzero (n + 1)
      · rw [Function.iterate_succ_apply]
        apply ih
        have hlt := wR1_D1Fun_lt hx0
        omega

private lemma D1_eq_zero_imp {a : R1} (h : D1.toFun a = 0) :
    a.q = 0 ∧ a.p.natDegree = 0 := by
  have hp0 : 2 * Polynomial.derivative a.p = 0 := congrArg QuadExt.q h
  have hq0 : 2 * Δ1 * Polynomial.derivative a.q + px * a.q = 0 := congrArg QuadExt.p h
  have hdp0 : Polynomial.derivative a.p = 0 := (mul_eq_zero.mp hp0).resolve_left (by norm_num)
  have hpdeg : a.p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hdp0
  have haq : a.q = 0 := by
    by_contra hqne
    set d := a.q.natDegree
    have hc := congrArg (fun f : P2 => f.coeff d) hq0
    have hcoeff_eq : (2 * Δ1 * Polynomial.derivative a.q + px * a.q).coeff d =
        ((2 * d + 1 : ℕ) : P1) * Polynomial.X * a.q.leadingCoeff := by
      have hrew : 2 * Δ1 * Polynomial.derivative a.q + px * a.q =
          Polynomial.C (2 * Polynomial.X) * (Polynomial.X * Polynomial.derivative a.q) +
          2 * Polynomial.derivative a.q + Polynomial.C Polynomial.X * a.q := by
        dsimp [Δ1, px, py]; rw [map_mul, map_ofNat]; ring
      rw [hrew, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul]
      have hc1 : (Polynomial.X * Polynomial.derivative a.q).coeff d = (d : P1) * a.q.coeff d := by
        cases d with
        | zero => simp
        | succ m =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          simp [mul_comm]
      have hc2 : (2 * Polynomial.derivative a.q).coeff d = 0 := by
        rw [show (2 : P2) = Polynomial.C (2 : P1) from (map_ofNat Polynomial.C 2).symm,
            Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
        have hgt : a.q.natDegree < d + 1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, mul_zero]
      rw [hc1, hc2, add_zero]
      have hlead : a.q.coeff d = a.q.leadingCoeff := rfl
      rw [hlead]
      push_cast
      ring
    dsimp only at hc
    rw [hcoeff_eq, Polynomial.coeff_zero] at hc
    have h1 : ((2 * d + 1 : ℕ) : P1) ≠ 0 := by exact_mod_cast (by omega : 2 * d + 1 ≠ 0)
    have h2 : (Polynomial.X : P1) ≠ 0 := Polynomial.X_ne_zero
    have h3 : a.q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
    exact mul_ne_zero (mul_ne_zero h1 h2) h3 hc
  exact ⟨haq, hpdeg⟩

private noncomputable def swapXYHom : R1 →+* R1 :=
  QuadExt.lift Δ1 (QuadExt.qMap Δ1) QuadExt.yEl QuadExt.xEl QuadExt.zEl (by
    simp only [Δ1, map_add, map_mul, map_one, QuadExt.liftP2_px, QuadExt.liftP2_py]
    rw [R1_z_sq, mul_comm])

private lemma swapXYHom_comp_self : swapXYHom.comp swapXYHom = RingHom.id R1 := by
  apply QuadExt.ringHom_ext <;> simp [swapXYHom]

private noncomputable def swapXY : R1 ≃+* R1 where
  toFun := swapXYHom
  invFun := swapXYHom
  left_inv x := RingHom.congr_fun swapXYHom_comp_self x
  right_inv x := RingHom.congr_fun swapXYHom_comp_self x
  map_mul' := map_mul swapXYHom
  map_add' := map_add swapXYHom

private noncomputable def liftY : P1 →+* P2 :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C : ℚ →+* P2) Polynomial.X

private lemma swapXY_C_eq (f : P1) :
    swapXY ⟨Polynomial.C f, 0⟩ = ⟨liftY f, 0⟩ := by
  induction f using Polynomial.induction_on' with
  | h_add f1 f2 h1 h2 =>
    have hadd : (⟨Polynomial.C (f1 + f2), 0⟩ : R1) = ⟨Polynomial.C f1, 0⟩ + ⟨Polynomial.C f2, 0⟩ := by
      apply QuadExt.ext <;> simp
    rw [hadd, map_add, h1, h2, map_add]
    apply QuadExt.ext <;> simp
  | h_monomial n r =>
    have hmon : (⟨Polynomial.C (Polynomial.monomial n r), 0⟩ : R1) =
        QuadExt.qMap Δ1 r * QuadExt.xEl ^ n := by
      rw [QuadExt.xEl_pow]
      apply QuadExt.ext
      · simp only [QuadExt.mul_p, QuadExt.qMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          mul_zero, add_zero, pc, px, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
      · simp [QuadExt.qMap]
    rw [hmon, map_mul, map_pow]
    change swapXYHom (QuadExt.qMap Δ1 r) * (swapXYHom QuadExt.xEl) ^ n = _
    rw [swapXYHom, QuadExt.lift_qMap, QuadExt.lift_xEl, QuadExt.yEl_pow]
    have hlift : liftY (Polynomial.monomial n r) = pc r * py ^ n := by
      dsimp [liftY, Polynomial.eval₂RingHom]
      rw [Polynomial.eval₂_monomial]
      rfl
    rw [hlift]
    apply QuadExt.ext
    · simp only [QuadExt.mul_p, QuadExt.qMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        mul_zero, add_zero]
    · simp [QuadExt.qMap]

private lemma liftY_coeff (f : P1) (k : ℕ) : (liftY f).coeff k = Polynomial.C (f.coeff k) := by
  induction f using Polynomial.induction_on' with
  | h_add f1 f2 ih1 ih2 => simp [map_add, ih1, ih2]
  | h_monomial n r =>
    have hlift : liftY (Polynomial.monomial n r) = Polynomial.C (Polynomial.C r) * Polynomial.X ^ n := by
      dsimp [liftY, Polynomial.eval₂RingHom]
      rw [Polynomial.eval₂_monomial]
      rfl
    rw [hlift, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · have h' : n ≠ k := fun heq => h heq.symm
      simp [h, h']

private lemma not_hasNonUnitInML_R1 : ¬ HasNonUnitInML R1 := by
  rintro ⟨a, ha0, hnu, hml⟩
  have h1 := D1_eq_zero_imp (hml D1)
  have h2 := D1_eq_zero_imp (by
    have h := hml (D1.conj swapXY)
    change swapXY (D1.toFun (swapXY.symm a)) = 0 at h
    have hsymm : swapXY.symm a = swapXY a := rfl
    rw [hsymm] at h
    exact swapXY.injective (h.trans (map_zero swapXY).symm))
  set f : P1 := a.p.coeff 0
  have hap : a.p = Polynomial.C f := Polynomial.eq_C_of_natDegree_eq_zero h1.2
  have ha_eq : a = ⟨Polynomial.C f, 0⟩ := by apply QuadExt.ext <;> simp [hap, h1.1]
  have hsw : swapXY a = ⟨liftY f, 0⟩ := by
    rw [ha_eq]; exact swapXY_C_eq f
  have hdeg0 : (liftY f).natDegree = 0 := by
    have := h2.2
    rw [hsw] at this
    exact this
  have hfdeg : f.natDegree = 0 := by
    by_contra hne
    have hlt : 0 < f.natDegree := Nat.pos_of_ne_zero hne
    have h0 : (liftY f).coeff f.natDegree = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [liftY_coeff] at h0
    have hl0 : f.leadingCoeff = 0 := Polynomial.C_eq_zero.mp h0
    have hf0 : f = 0 := Polynomial.leadingCoeff_eq_zero.mp hl0
    rw [hf0] at hne
    exact hne (by simp)
  set c : ℚ := f.coeff 0
  have hfC : f = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hfdeg
  have haC : a = QuadExt.qMap Δ1 c := by
    rw [ha_eq, hfC]; apply QuadExt.ext <;> simp [QuadExt.qMap, pc]
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at haC; exact ha0 haC
  apply hnu
  refine isUnit_iff_exists_inv.mpr ⟨QuadExt.qMap Δ1 c⁻¹, ?_⟩
  rw [haC, ← map_mul, mul_inv_cancel₀ hc0, map_one]

/-! ### Part 4: B0 is a domain, homogenization of LNDs from R2 to B0, and x ∈ ML(R2) -/

private noncomputable def evenSub : P2 →+* P2 :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

private lemma evenSub_coeff_even (p : P2) (k : ℕ) : (evenSub p).coeff (2 * k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | h_add p1 p2 h1 h2 => simp [map_add, h1, h2]
  | h_monomial n a =>
    have hm : evenSub (Polynomial.monomial n a) = Polynomial.C a * Polynomial.X ^ (2 * n) := by
      dsimp [evenSub, Polynomial.eval₂RingHom]
      rw [Polynomial.eval₂_monomial, ← pow_mul]
    rw [hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = k
    · subst h; simp
    · have h2 : 2 * k ≠ 2 * n := by omega
      simp [h, h2]

private lemma evenSub_coeff_odd (p : P2) (k : ℕ) : (evenSub p).coeff (2 * k + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | h_add p1 p2 h1 h2 => simp [map_add, h1, h2]
  | h_monomial n a =>
    have hm : evenSub (Polynomial.monomial n a) = Polynomial.C a * Polynomial.X ^ (2 * n) := by
      dsimp [evenSub, Polynomial.eval₂RingHom]
      rw [Polynomial.eval₂_monomial, ← pow_mul]
    rw [hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have h2 : 2 * k + 1 ≠ 2 * n := by omega
    simp [h2]

private noncomputable def embB0 : B0 →+* P2 where
  toFun a := evenSub a.p + evenSub a.q * px * Polynomial.X
  map_one' := by simp [evenSub]
  map_zero' := by simp [evenSub]
  map_add' a b := by simp only [QuadExt.add_p, QuadExt.add_q, map_add]; ring
  map_mul' a b := by
    have hΔ0 : evenSub Δ0 = (px * Polynomial.X) ^ 2 := by
      dsimp [Δ0, px, py]
      rw [map_mul, map_pow]
      have h1 : evenSub (Polynomial.C Polynomial.X) = Polynomial.C Polynomial.X := by
        dsimp [evenSub, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_C _ _
      have h2 : evenSub Polynomial.X = Polynomial.X ^ 2 := by
        dsimp [evenSub, Polynomial.eval₂RingHom]; exact Polynomial.eval₂_X _ _
      rw [h1, h2]; ring
    simp only [QuadExt.mul_p, QuadExt.mul_q, map_add, map_mul, hΔ0]
    ring

private lemma embB0_injective : Function.Injective embB0 := by
  intro a b hab
  have hdiff : embB0 (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hp : (a - b).p = 0 := by
    apply Polynomial.ext; intro k
    have hc := congrArg (fun f : P2 => f.coeff (2 * k)) hdiff
    dsimp only at hc
    simp only [embB0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Polynomial.coeff_add,
      Polynomial.coeff_zero, evenSub_coeff_even] at hc
    have hodd : (evenSub (a - b).q * px * Polynomial.X).coeff (2 * k) = 0 := by
      cases k with
      | zero => simp [Polynomial.coeff_mul_X]
      | succ m =>
        have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h1, Polynomial.coeff_mul_X, show evenSub (a - b).q * px = px * evenSub (a - b).q by ring,
            px, Polynomial.coeff_C_mul, evenSub_coeff_odd, mul_zero]
    rw [hodd, add_zero] at hc
    simpa using hc
  have hq : (a - b).q = 0 := by
    apply Polynomial.ext; intro k
    have hc := congrArg (fun f : P2 => f.coeff (2 * k + 1)) hdiff
    dsimp only at hc
    simp only [embB0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Polynomial.coeff_add,
      Polynomial.coeff_zero, evenSub_coeff_odd, zero_add] at hc
    rw [Polynomial.coeff_mul_X, show evenSub (a - b).q * px = px * evenSub (a - b).q by ring,
        px, Polynomial.coeff_C_mul, evenSub_coeff_even] at hc
    simpa using (mul_eq_zero.mp hc).resolve_left Polynomial.X_ne_zero
  have hab0 : a - b = 0 := by apply QuadExt.ext <;> simp [hp, hq]
  exact sub_eq_zero.mp hab0

private instance B0_isDomain : IsDomain B0 :=
  Function.Injective.isDomain embB0 embB0_injective

private noncomputable def degW2 {Δ : P2} (a : QuadExt Δ) : ℕ :=
  max (if a.p = 0 then 0 else 2 * a.p.natDegree)
      (if a.q = 0 then 0 else 2 * a.q.natDegree + 1)

private noncomputable def homPart {Δ₁ Δ₂ : P2} (k : ℕ) (a : QuadExt Δ₁) : QuadExt Δ₂ :=
  if k % 2 = 0 then ⟨Polynomial.monomial (k / 2) (a.p.coeff (k / 2)), 0⟩
  else ⟨0, Polynomial.monomial (k / 2) (a.q.coeff (k / 2))⟩

private noncomputable def homPartZ {Δ₁ Δ₂ : P2} (k : ℤ) (a : QuadExt Δ₁) : QuadExt Δ₂ :=
  if 0 ≤ k then homPart k.toNat a else 0

private lemma degW2_homPart_le {Δ₁ Δ₂ : P2} (k : ℕ) (a : QuadExt Δ₁) :
    degW2 (homPart k a : QuadExt Δ₂) ≤ k := by
  dsimp [homPart]
  split_ifs with hev
  · change max (if _ = 0 then 0 else _) (if (0 : P2) = 0 then 0 else _) ≤ k
    simp only [↓reduceIte, Nat.max_zero]
    split_ifs with h0
    · exact Nat.zero_le _
    · have h1 : (Polynomial.monomial (k / 2) (a.p.coeff (k / 2))).natDegree ≤ k / 2 :=
        Polynomial.natDegree_monomial_le _
      omega
  · change max (if (0 : P2) = 0 then 0 else _) (if _ = 0 then 0 else _) ≤ k
    simp only [↓reduceIte, Nat.zero_max]
    split_ifs with h0
    · exact Nat.zero_le _
    · have h1 : (Polynomial.monomial (k / 2) (a.q.coeff (k / 2))).natDegree ≤ k / 2 :=
        Polynomial.natDegree_monomial_le _
      omega

private lemma homPart_zero {Δ₁ Δ₂ : P2} (k : ℕ) : (homPart k (0 : QuadExt Δ₁) : QuadExt Δ₂) = 0 := by
  dsimp [homPart]; split_ifs <;> (apply QuadExt.ext <;> simp)

private lemma homPart_add {Δ₁ Δ₂ : P2} (k : ℕ) (a b : QuadExt Δ₁) :
    (homPart k (a + b) : QuadExt Δ₂) = homPart k a + homPart k b := by
  dsimp [homPart]
  split_ifs <;> (apply QuadExt.ext <;> simp [Polynomial.monomial_add])

private lemma homPartZ_zero {Δ₁ Δ₂ : P2} (k : ℤ) : (homPartZ k (0 : QuadExt Δ₁) : QuadExt Δ₂) = 0 := by
  dsimp [homPartZ]; split_ifs <;> simp [homPart_zero]

private lemma homPartZ_add {Δ₁ Δ₂ : P2} (k : ℤ) (a b : QuadExt Δ₁) :
    (homPartZ k (a + b) : QuadExt Δ₂) = homPartZ k a + homPartZ k b := by
  dsimp [homPartZ]; split_ifs <;> simp [homPart_add]

private lemma homPart_eq_zero_of_gt {Δ₁ Δ₂ : P2} {a : QuadExt Δ₁} {k : ℕ}
    (hk : degW2 a < k) : (homPart k a : QuadExt Δ₂) = 0 := by
  dsimp [homPart]
  split_ifs with hev
  · apply QuadExt.ext
    · simp only [QuadExt.zero_p, Polynomial.monomial_eq_zero_iff]
      by_cases hp : a.p = 0
      · simp [hp]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have : 2 * a.p.natDegree ≤ degW2 a := by dsimp [degW2]; simp only [hp, ↓reduceIte]; exact le_max_left _ _
        omega
    · simp
  · apply QuadExt.ext
    · simp
    · simp only [QuadExt.zero_q, Polynomial.monomial_eq_zero_iff]
      by_cases hq : a.q = 0
      · simp [hq]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have : 2 * a.q.natDegree + 1 ≤ degW2 a := by dsimp [degW2]; simp only [hq, ↓reduceIte]; exact le_max_right _ _
        omega

private lemma homPart_degW2_ne_zero {Δ₁ Δ₂ : P2} {a : QuadExt Δ₁} (ha : a ≠ 0) :
    (homPart (degW2 a) a : QuadExt Δ₂) ≠ 0 := by
  have hpq : a.p ≠ 0 ∨ a.q ≠ 0 := by
    by_contra h; push_neg at h; exact ha (by apply QuadExt.ext <;> simp [h.1, h.2])
  dsimp [degW2]
  by_cases hp : a.p = 0
  · have hq : a.q ≠ 0 := hpq.resolve_left (not_not.mpr hp)
    simp only [hp, hq, ↓reduceIte, Nat.zero_max, homPart]
    have hodd : (2 * a.q.natDegree + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * a.q.natDegree + 1) / 2 = a.q.natDegree := by omega
    rw [if_neg hodd, hdiv]
    intro h0
    have hq0 : Polynomial.monomial a.q.natDegree (a.q.coeff a.q.natDegree) = 0 := congrArg QuadExt.q h0
    rw [Polynomial.monomial_eq_zero_iff] at hq0
    exact Polynomial.leadingCoeff_ne_zero.mpr hq hq0
  · by_cases hq : a.q = 0
    · simp only [hp, hq, ↓reduceIte, Nat.max_zero, homPart]
      have hev : (2 * a.p.natDegree) % 2 = 0 := by omega
      have hdiv : (2 * a.p.natDegree) / 2 = a.p.natDegree := by omega
      rw [if_pos hev, hdiv]
      intro h0
      have hp0 : Polynomial.monomial a.p.natDegree (a.p.coeff a.p.natDegree) = 0 := congrArg QuadExt.p h0
      rw [Polynomial.monomial_eq_zero_iff] at hp0
      exact Polynomial.leadingCoeff_ne_zero.mpr hp hp0
    · simp only [hp, hq, ↓reduceIte]
      by_cases hlt : 2 * a.p.natDegree < 2 * a.q.natDegree + 1
      · rw [max_eq_right hlt.le]
        dsimp [homPart]
        have hodd : (2 * a.q.natDegree + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * a.q.natDegree + 1) / 2 = a.q.natDegree := by omega
        rw [if_neg hodd, hdiv]
        intro h0
        have hq0 : Polynomial.monomial a.q.natDegree (a.q.coeff a.q.natDegree) = 0 := congrArg QuadExt.q h0
        rw [Polynomial.monomial_eq_zero_iff] at hq0
        exact Polynomial.leadingCoeff_ne_zero.mpr hq hq0
      · rw [max_eq_left (by omega)]
        dsimp [homPart]
        have hev : (2 * a.p.natDegree) % 2 = 0 := by omega
        have hdiv : (2 * a.p.natDegree) / 2 = a.p.natDegree := by omega
        rw [if_pos hev, hdiv]
        intro h0
        have hp0 : Polynomial.monomial a.p.natDegree (a.p.coeff a.p.natDegree) = 0 := congrArg QuadExt.p h0
        rw [Polynomial.monomial_eq_zero_iff] at hp0
        exact Polynomial.leadingCoeff_ne_zero.mpr hp hp0

private lemma sum_homPart {Δ : P2} (a : QuadExt Δ) {N : ℕ} (hN : degW2 a ≤ N) :
    ∑ k ∈ Finset.range (N + 1), (homPart k a : QuadExt Δ) = a := by
  have hp_sum : (∑ k ∈ Finset.range (N + 1), (homPart k a : QuadExt Δ)).p = a.p := by
    have hproj : ∀ s : Finset ℕ, (∑ k ∈ s, (homPart k a : QuadExt Δ)).p =
        ∑ k ∈ s, (homPart k a : QuadExt Δ).p := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih => rw [Finset.sum_insert hx, QuadExt.add_p, ih, Finset.sum_insert hx]
    rw [hproj]
    apply Polynomial.ext; intro d
    rw [Polynomial.finset_sum_coeff]
    by_cases hd : 2 * d ≤ N
    · rw [Finset.sum_eq_single (2 * d)]
      · dsimp [homPart]
        have hev : (2 * d) % 2 = 0 := by omega
        have hdiv : (2 * d) / 2 = d := by omega
        rw [if_pos hev, hdiv]; simp
      · intro k _ hne
        dsimp [homPart]
        split_ifs with hev
        · simp only [Polynomial.coeff_monomial]
          rw [if_neg (by omega)]
        · simp
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [Finset.sum_eq_zero]
      · by_cases hp0 : a.p = 0
        · simp [hp0]
        · have : 2 * a.p.natDegree ≤ degW2 a := by
            dsimp [degW2]; simp only [hp0, ↓reduceIte]; exact le_max_left _ _
          have hlt : a.p.natDegree < d := by omega
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm
      · intro k hk
        have hkn : k < N + 1 := Finset.mem_range.mp hk
        dsimp [homPart]
        split_ifs with hev
        · simp only [Polynomial.coeff_monomial]
          rw [if_neg (by omega)]
        · simp
  have hq_sum : (∑ k ∈ Finset.range (N + 1), (homPart k a : QuadExt Δ)).q = a.q := by
    have hproj : ∀ s : Finset ℕ, (∑ k ∈ s, (homPart k a : QuadExt Δ)).q =
        ∑ k ∈ s, (homPart k a : QuadExt Δ).q := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih => rw [Finset.sum_insert hx, QuadExt.add_q, ih, Finset.sum_insert hx]
    rw [hproj]
    apply Polynomial.ext; intro d
    rw [Polynomial.finset_sum_coeff]
    by_cases hd : 2 * d + 1 ≤ N
    · rw [Finset.sum_eq_single (2 * d + 1)]
      · dsimp [homPart]
        have hodd : (2 * d + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * d + 1) / 2 = d := by omega
        rw [if_neg hodd, hdiv]; simp
      · intro k _ hne
        dsimp [homPart]
        split_ifs with hev
        · simp
        · simp only [Polynomial.coeff_monomial]
          rw [if_neg (by omega)]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [Finset.sum_eq_zero]
      · by_cases hq0 : a.q = 0
        · simp [hq0]
        · have : 2 * a.q.natDegree + 1 ≤ degW2 a := by
            dsimp [degW2]; simp only [hq0, ↓reduceIte]; exact le_max_right _ _
          have hlt : a.q.natDegree < d := by omega
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm
      · intro k hk
        have hkn : k < N + 1 := Finset.mem_range.mp hk
        dsimp [homPart]
        split_ifs with hev
        · simp
        · simp only [Polynomial.coeff_monomial]
          rw [if_neg (by omega)]
  apply QuadExt.ext <;> assumption

private lemma degW2_add_le {Δ : P2} (a b : QuadExt Δ) :
    degW2 (a + b) ≤ max (degW2 a) (degW2 b) := by
  change max (if a.p + b.p = 0 then 0 else 2 * (a.p + b.p).natDegree)
             (if a.q + b.q = 0 then 0 else 2 * (a.q + b.q).natDegree + 1) ≤ max (degW2 a) (degW2 b)
  apply max_le
  · split_ifs with h
    · exact Nat.zero_le _
    · have hle := Polynomial.natDegree_add_le a.p b.p
      by_cases ha : a.p = 0
      · have hb : b.p ≠ 0 := by intro hb0; apply h; simp [ha, hb0]
        have h2 : 2 * b.p.natDegree ≤ degW2 b := by dsimp [degW2]; simp only [hb, ↓reduceIte]; exact le_max_left _ _
        rw [ha, zero_add]; exact le_trans h2 (le_max_right _ _)
      · by_cases hb : b.p = 0
        · have h1 : 2 * a.p.natDegree ≤ degW2 a := by dsimp [degW2]; simp only [ha, ↓reduceIte]; exact le_max_left _ _
          rw [hb, add_zero]; exact le_trans h1 (le_max_left _ _)
        · have h1 : 2 * a.p.natDegree ≤ degW2 a := by dsimp [degW2]; simp only [ha, ↓reduceIte]; exact le_max_left _ _
          have h2 : 2 * b.p.natDegree ≤ degW2 b := by dsimp [degW2]; simp only [hb, ↓reduceIte]; exact le_max_left _ _
          omega
  · split_ifs with h
    · exact Nat.zero_le _
    · have hle := Polynomial.natDegree_add_le a.q b.q
      by_cases ha : a.q = 0
      · have hb : b.q ≠ 0 := by intro hb0; apply h; simp [ha, hb0]
        have h2 : 2 * b.q.natDegree + 1 ≤ degW2 b := by dsimp [degW2]; simp only [hb, ↓reduceIte]; exact le_max_right _ _
        rw [ha, zero_add]; exact le_trans h2 (le_max_right _ _)
      · by_cases hb : b.q = 0
        · have h1 : 2 * a.q.natDegree + 1 ≤ degW2 a := by dsimp [degW2]; simp only [ha, ↓reduceIte]; exact le_max_right _ _
          rw [hb, add_zero]; exact le_trans h1 (le_max_left _ _)
        · have h1 : 2 * a.q.natDegree + 1 ≤ degW2 a := by dsimp [degW2]; simp only [ha, ↓reduceIte]; exact le_max_right _ _
          have h2 : 2 * b.q.natDegree + 1 ≤ degW2 b := by dsimp [degW2]; simp only [hb, ↓reduceIte]; exact le_max_right _ _
          omega

private lemma degW2_mul_le_R2 (a b : R2) : degW2 (a * b) ≤ degW2 a + degW2 b := by
  have hΔ2_deg : Δ2.natDegree ≤ 1 := by
    dsimp [Δ2, px, py]
    calc (Polynomial.C Polynomial.X ^ 2 * Polynomial.X + 1).natDegree
        ≤ max (Polynomial.C Polynomial.X ^ 2 * Polynomial.X).natDegree (1 : P2).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ 1 := by
          simp only [Polynomial.natDegree_one, Nat.max_zero]
          calc (Polynomial.C Polynomial.X ^ 2 * Polynomial.X).natDegree
              ≤ (Polynomial.C Polynomial.X ^ 2 : P2).natDegree + (Polynomial.X : P2).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 2 * (Polynomial.C Polynomial.X : P2).natDegree + 1 := by
                have := Polynomial.natDegree_pow_le (p := (Polynomial.C Polynomial.X : P2)) (n := 2)
                simp only [Polynomial.natDegree_X]; omega
            _ = 1 := by simp
  have hap_le : a.p ≠ 0 → 2 * a.p.natDegree ≤ degW2 a := fun h => by
    dsimp [degW2]; simp only [h, ↓reduceIte]; exact le_max_left _ _
  have haq_le : a.q ≠ 0 → 2 * a.q.natDegree + 1 ≤ degW2 a := fun h => by
    dsimp [degW2]; simp only [h, ↓reduceIte]; exact le_max_right _ _
  have hbp_le : b.p ≠ 0 → 2 * b.p.natDegree ≤ degW2 b := fun h => by
    dsimp [degW2]; simp only [h, ↓reduceIte]; exact le_max_left _ _
  have hbq_le : b.q ≠ 0 → 2 * b.q.natDegree + 1 ≤ degW2 b := fun h => by
    dsimp [degW2]; simp only [h, ↓reduceIte]; exact le_max_right _ _
  change max (if a.p * b.p + Δ2 * a.q * b.q = 0 then 0 else 2 * (a.p * b.p + Δ2 * a.q * b.q).natDegree)
             (if a.p * b.q + a.q * b.p = 0 then 0 else 2 * (a.p * b.q + a.q * b.p).natDegree + 1) ≤
             degW2 a + degW2 b
  apply max_le
  · split_ifs with hp
    · exact Nat.zero_le _
    · have hadd := Polynomial.natDegree_add_le (a.p * b.p) (Δ2 * a.q * b.q)
      have h1 : 2 * (a.p * b.p).natDegree ≤ degW2 a + degW2 b := by
        by_cases hap : a.p = 0
        · simp [hap]
        · by_cases hbp : b.p = 0
          · simp [hbp]
          · have hm := Polynomial.natDegree_mul_le (p := a.p) (q := b.p)
            have := hap_le hap; have := hbp_le hbp; omega
      have h2 : 2 * (Δ2 * a.q * b.q).natDegree ≤ degW2 a + degW2 b := by
        by_cases haq : a.q = 0
        · simp [haq]
        · by_cases hbq : b.q = 0
          · simp [hbq]
          · have hm1 := Polynomial.natDegree_mul_le (p := Δ2 * a.q) (q := b.q)
            have hm2 := Polynomial.natDegree_mul_le (p := Δ2) (q := a.q)
            have := haq_le haq; have := hbq_le hbq; omega
      omega
  · split_ifs with hq
    · exact Nat.zero_le _
    · have hadd := Polynomial.natDegree_add_le (a.p * b.q) (a.q * b.p)
      have h1 : a.p * b.q = 0 ∨ 2 * (a.p * b.q).natDegree + 1 ≤ degW2 a + degW2 b := by
        by_cases hap : a.p = 0
        · left; simp [hap]
        · by_cases hbq : b.q = 0
          · left; simp [hbq]
          · right
            have hm := Polynomial.natDegree_mul_le (p := a.p) (q := b.q)
            have := hap_le hap; have := hbq_le hbq; omega
      have h2 : a.q * b.p = 0 ∨ 2 * (a.q * b.p).natDegree + 1 ≤ degW2 a + degW2 b := by
        by_cases haq : a.q = 0
        · left; simp [haq]
        · by_cases hbp : b.p = 0
          · left; simp [hbp]
          · right
            have hm := Polynomial.natDegree_mul_le (p := a.q) (q := b.p)
            have := haq_le haq; have := hbp_le hbp; omega
      rcases h1 with h10 | h1b <;> rcases h2 with h20 | h2b
      · exfalso; apply hq; simp [h10, h20]
      · rw [h10, zero_add]; exact h2b
      · rw [h20, add_zero]; exact h1b
      · omega

private lemma homPart_mul_R2_top (a b : R2) (m n : ℕ) (ha : degW2 a ≤ m) (hb : degW2 b ≤ n) :
    (homPart (m + n) (a * b) : B0) = (homPart m a : B0) * (homPart n b : B0) := by
  have hp_gt : ∀ (x : R2) (k d : ℕ), degW2 x ≤ k → k < 2 * d → x.p.coeff d = 0 := by
    intro x k d hx hd
    by_cases hp0 : x.p = 0
    · simp [hp0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have : 2 * x.p.natDegree ≤ degW2 x := by dsimp [degW2]; simp only [hp0, ↓reduceIte]; exact le_max_left _ _
      omega
  have hq_gt : ∀ (x : R2) (k d : ℕ), degW2 x ≤ k → k < 2 * d + 1 → x.q.coeff d = 0 := by
    intro x k d hx hd
    by_cases hq0 : x.q = 0
    · simp [hq0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have : 2 * x.q.natDegree + 1 ≤ degW2 x := by dsimp [degW2]; simp only [hq0, ↓reduceIte]; exact le_max_right _ _
      omega
  have hmul_coeff_zero : ∀ (f g : P2) (d1 d2 d : ℕ),
      (∀ i, d1 < i → f.coeff i = 0) → (∀ j, d2 < j → g.coeff j = 0) →
      d1 + d2 < d → (f * g).coeff d = 0 := by
    intro f g d1 d2 d hf hg hlt
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hsum := Finset.mem_antidiagonal.mp hij
    by_cases hi : d1 < ij.1
    · rw [hf _ hi, zero_mul]
    · rw [hg _ (by omega), mul_zero]
  have hmul_coeff_eq : ∀ (f g : P2) (d1 d2 : ℕ),
      (∀ i, d1 < i → f.coeff i = 0) → (∀ j, d2 < j → g.coeff j = 0) →
      (f * g).coeff (d1 + d2) = f.coeff d1 * g.coeff d2 := by
    intro f g d1 d2 hf hg
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (d1, d2)]
    · intro ij hij hne
      have hsum := Finset.mem_antidiagonal.mp hij
      by_cases hi : d1 < ij.1
      · rw [hf _ hi, zero_mul]
      · have hj : d2 < ij.2 := by
          by_contra hjle; apply hne; ext <;> omega
        rw [hg _ hj, mul_zero]
    · intro hmem
      have hmem' : (d1, d2) ∈ Finset.antidiagonal (d1 + d2) := Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem' hmem
  rcases Nat.even_or_odd' m with ⟨d1, rfl | rfl⟩ <;> rcases Nat.even_or_odd' n with ⟨d2, rfl | rfl⟩
  · -- m = 2*d1, n = 2*d2
    have hsum_ev : (2 * d1 + 2 * d2) % 2 = 0 := by omega
    have hsum_div : (2 * d1 + 2 * d2) / 2 = d1 + d2 := by omega
    dsimp [homPart]
    rw [if_pos hsum_ev, if_pos (by omega : 2 * d1 % 2 = 0), if_pos (by omega : 2 * d2 % 2 = 0),
        hsum_div, show 2 * d1 / 2 = d1 by omega, show 2 * d2 / 2 = d2 by omega]
    apply QuadExt.ext
    · simp only [QuadExt.mul_p, Polynomial.monomial_mul_monomial, mul_zero, add_zero, Polynomial.coeff_add]
      congr 1
      have h1 := hmul_coeff_eq a.p b.p d1 d2 (fun i hi => hp_gt a _ i ha (by omega))
        (fun j hj => hp_gt b _ j hb (by omega))
      have h2 : (Δ2 * a.q * b.q).coeff (d1 + d2) = 0 := by
        rw [show Δ2 * a.q * b.q = Polynomial.C (Polynomial.X ^ 2) * (Polynomial.X * (a.q * b.q)) + a.q * b.q by
          dsimp [Δ2, px, py]; rw [map_pow]; ring]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
        have hq1 : ∀ i, d1 ≤ i → a.q.coeff i = 0 := fun i hi => hq_gt a _ i ha (by omega)
        have hq2 : ∀ j, d2 ≤ j → b.q.coeff j = 0 := fun j hj => hq_gt b _ j hb (by omega)
        have hqmul : ∀ s, d1 + d2 - 1 ≤ s → (a.q * b.q).coeff s = 0 := by
          intro s hs
          rw [Polynomial.coeff_mul]
          apply Finset.sum_eq_zero
          intro ij hij
          have hsum := Finset.mem_antidiagonal.mp hij
          by_cases hi : d1 ≤ ij.1
          · rw [hq1 _ hi, zero_mul]
          · rw [hq2 _ (by omega), mul_zero]
        have hc1 : (Polynomial.X * (a.q * b.q)).coeff (d1 + d2) = 0 := by
          cases hdd : d1 + d2 with
          | zero => simp
          | succ r => rw [Polynomial.coeff_X_mul]; exact hqmul r (by omega)
        have hc2 : (a.q * b.q).coeff (d1 + d2) = 0 := hqmul (d1 + d2) (by omega)
        rw [hc1, hc2, mul_zero, add_zero]
      rw [h1, h2, add_zero]
    · simp
  · -- m = 2*d1, n = 2*d2 + 1
    have hsum_odd : (2 * d1 + (2 * d2 + 1)) % 2 ≠ 0 := by omega
    have hsum_div : (2 * d1 + (2 * d2 + 1)) / 2 = d1 + d2 := by omega
    dsimp [homPart]
    rw [if_neg hsum_odd, if_pos (by omega : 2 * d1 % 2 = 0), if_neg (by omega : (2 * d2 + 1) % 2 ≠ 0),
        hsum_div, show 2 * d1 / 2 = d1 by omega, show (2 * d2 + 1) / 2 = d2 by omega]
    apply QuadExt.ext
    · simp
    · simp only [QuadExt.mul_q, Polynomial.monomial_mul_monomial, mul_zero, zero_mul, add_zero, Polynomial.coeff_add]
      congr 1
      have h1 := hmul_coeff_eq a.p b.q d1 d2 (fun i hi => hp_gt a _ i ha (by omega))
        (fun j hj => hq_gt b _ j hb (by omega))
      have h2 : (a.q * b.p).coeff (d1 + d2) = 0 := by
        rw [Polynomial.coeff_mul]
        apply Finset.sum_eq_zero
        intro ij hij
        have hsum := Finset.mem_antidiagonal.mp hij
        by_cases hi : d1 ≤ ij.1
        · rw [hq_gt a _ ij.1 ha (by omega), zero_mul]
        · rw [hp_gt b _ ij.2 hb (by omega), mul_zero]
      rw [h1, h2, add_zero]
  · -- m = 2*d1 + 1, n = 2*d2
    have hsum_odd : (2 * d1 + 1 + 2 * d2) % 2 ≠ 0 := by omega
    have hsum_div : (2 * d1 + 1 + 2 * d2) / 2 = d1 + d2 := by omega
    dsimp [homPart]
    rw [if_neg hsum_odd, if_neg (by omega : (2 * d1 + 1) % 2 ≠ 0), if_pos (by omega : 2 * d2 % 2 = 0),
        hsum_div, show (2 * d1 + 1) / 2 = d1 by omega, show 2 * d2 / 2 = d2 by omega]
    apply QuadExt.ext
    · simp
    · simp only [QuadExt.mul_q, Polynomial.monomial_mul_monomial, mul_zero, zero_mul, zero_add, Polynomial.coeff_add]
      congr 1
      have h1 : (a.p * b.q).coeff (d1 + d2) = 0 := by
        rw [Polynomial.coeff_mul]
        apply Finset.sum_eq_zero
        intro ij hij
        have hsum := Finset.mem_antidiagonal.mp hij
        by_cases hj : d2 ≤ ij.2
        · rw [hq_gt b _ ij.2 hb (by omega), mul_zero]
        · rw [hp_gt a _ ij.1 ha (by omega), zero_mul]
      have h2 := hmul_coeff_eq a.q b.p d1 d2 (fun i hi => hq_gt a _ i ha (by omega))
        (fun j hj => hp_gt b _ j hb (by omega))
      rw [h1, h2, zero_add]
  · -- m = 2*d1 + 1, n = 2*d2 + 1
    have hsum_ev : (2 * d1 + 1 + (2 * d2 + 1)) % 2 = 0 := by omega
    have hsum_div : (2 * d1 + 1 + (2 * d2 + 1)) / 2 = d1 + d2 + 1 := by omega
    dsimp [homPart]
    rw [if_pos hsum_ev, if_neg (by omega : (2 * d1 + 1) % 2 ≠ 0), if_neg (by omega : (2 * d2 + 1) % 2 ≠ 0),
        hsum_div, show (2 * d1 + 1) / 2 = d1 by omega, show (2 * d2 + 1) / 2 = d2 by omega]
    apply QuadExt.ext
    · simp only [QuadExt.mul_p, zero_mul, zero_add, Polynomial.coeff_add]
      have hΔ0_mul : Δ0 * Polynomial.monomial d1 (a.q.coeff d1) * Polynomial.monomial d2 (b.q.coeff d2) =
          Polynomial.monomial (d1 + d2 + 1) (Polynomial.X ^ 2 * (a.q.coeff d1 * b.q.coeff d2)) := by
        dsimp [Δ0, px, py]
        rw [mul_assoc, Polynomial.monomial_mul_monomial, ← map_pow,
            show Polynomial.C (Polynomial.X ^ 2) * Polynomial.X = Polynomial.monomial 1 (Polynomial.X ^ 2) by
              rw [← pow_one (Polynomial.X : P2), Polynomial.C_mul_X_pow_eq_monomial]]
        rw [Polynomial.monomial_mul_monomial, show 1 + (d1 + d2) = d1 + d2 + 1 by omega]
      rw [hΔ0_mul]
      congr 1
      have h1 : (a.p * b.p).coeff (d1 + d2 + 1) = 0 :=
        hmul_coeff_zero a.p b.p d1 d2 (d1 + d2 + 1)
          (fun i hi => hp_gt a _ i ha (by omega)) (fun j hj => hp_gt b _ j hb (by omega)) (by omega)
      have h2 : (Δ2 * a.q * b.q).coeff (d1 + d2 + 1) = Polynomial.X ^ 2 * (a.q.coeff d1 * b.q.coeff d2) := by
        rw [show Δ2 * a.q * b.q = Polynomial.C (Polynomial.X ^ 2) * (Polynomial.X * (a.q * b.q)) + a.q * b.q by
          dsimp [Δ2, px, py]; rw [map_pow]; ring]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        have hc1 := hmul_coeff_eq a.q b.q d1 d2
          (fun i hi => hq_gt a _ i ha (by omega)) (fun j hj => hq_gt b _ j hb (by omega))
        have hc2 := hmul_coeff_zero a.q b.q d1 d2 (d1 + d2 + 1)
          (fun i hi => hq_gt a _ i ha (by omega)) (fun j hj => hq_gt b _ j hb (by omega)) (by omega)
        rw [hc1, hc2, add_zero]
      rw [h1, h2, zero_add]
    · simp

private instance R2_isDomain : IsDomain R2 := by
  haveI : Nontrivial R2 := ⟨⟨0, 1, fun h => by have := congrArg QuadExt.p h; exact zero_ne_one this⟩⟩
  haveI : NoZeroDivisors R2 := ⟨fun {a b} hab => by
    by_contra h
    push_neg at h
    have htop : (homPart (degW2 a + degW2 b) (a * b) : B0) =
        (homPart (degW2 a) a : B0) * (homPart (degW2 b) b : B0) :=
      homPart_mul_R2_top a b (degW2 a) (degW2 b) le_rfl le_rfl
    rw [hab, homPart_zero] at htop
    exact mul_ne_zero (homPart_degW2_ne_zero h.1) (homPart_degW2_ne_zero h.2) htop.symm⟩
  exact NoZeroDivisors.to_isDomain R2

private lemma degW2_mul_R2 {a b : R2} (ha : a ≠ 0) (hb : b ≠ 0) :
    degW2 (a * b) = degW2 a + degW2 b := by
  apply le_antisymm (degW2_mul_le_R2 a b)
  by_contra hlt
  push_neg at hlt
  have h0 : (homPart (degW2 a + degW2 b) (a * b) : B0) = 0 := homPart_eq_zero_of_gt hlt
  rw [homPart_mul_R2_top a b (degW2 a) (degW2 b) le_rfl le_rfl] at h0
  exact mul_ne_zero (homPart_degW2_ne_zero ha) (homPart_degW2_ne_zero hb) h0

private noncomputable def castR2 (b : B0) : R2 := ⟨b.p, b.q⟩
private noncomputable def castB0 (a : R2) : B0 := ⟨a.p, a.q⟩

private lemma degW2_castR2 (b : B0) : degW2 (castR2 b) = degW2 b := rfl

private lemma homPart_castR2_self (b : B0) (k : ℕ) :
    (homPart k (castR2 b) : B0) = homPart k b := rfl

private lemma degW2_x2 : degW2 (QuadExt.xEl : R2) = 0 := by
  dsimp [degW2, QuadExt.xEl, px]
  have hpx : (Polynomial.C Polynomial.X : P2) ≠ 0 := Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
  simp [hpx]

private lemma degW2_y2 : degW2 (QuadExt.yEl : R2) = 2 := by
  dsimp [degW2, QuadExt.yEl, py]
  simp [Polynomial.X_ne_zero]

private lemma degW2_z2 : degW2 (QuadExt.zEl : R2) = 1 := by
  dsimp [degW2, QuadExt.zEl]
  simp

private lemma degW2_qMap {r : ℚ} : degW2 (QuadExt.qMap Δ2 r) = 0 := by
  dsimp [degW2, QuadExt.qMap, pc]
  split_ifs <;> simp

private lemma deriv_deg_bound (D : LND R2) (M : ℤ)
    (hx : D.toFun QuadExt.xEl = 0 ∨ (degW2 (D.toFun QuadExt.xEl) : ℤ) ≤ M)
    (hy : D.toFun QuadExt.yEl = 0 ∨ (degW2 (D.toFun QuadExt.yEl) : ℤ) ≤ 2 + M)
    (hz : D.toFun QuadExt.zEl = 0 ∨ (degW2 (D.toFun QuadExt.zEl) : ℤ) ≤ 1 + M) :
    ∀ a : R2, D.toFun a = 0 ∨ (degW2 (D.toFun a) : ℤ) ≤ (degW2 a : ℤ) + M := by
  have hbound_add : ∀ u v : R2, ∀ K : ℤ,
      (D.toFun u = 0 ∨ (degW2 (D.toFun u) : ℤ) ≤ K) →
      (D.toFun v = 0 ∨ (degW2 (D.toFun v) : ℤ) ≤ K) →
      (D.toFun (u + v) = 0 ∨ (degW2 (D.toFun (u + v)) : ℤ) ≤ K) := by
    intro u v K hu hv
    rw [D.map_add']
    rcases hu with hu0 | hub <;> rcases hv with hv0 | hvb
    · left; rw [hu0, hv0, add_zero]
    · right; rw [hu0, zero_add]; exact hvb
    · right; rw [hv0, add_zero]; exact hub
    · right
      have hle : (degW2 (D.toFun u + D.toFun v) : ℤ) ≤ max (degW2 (D.toFun u) : ℤ) (degW2 (D.toFun v) : ℤ) := by
        exact_mod_cast degW2_add_le (D.toFun u) (D.toFun v)
      exact le_trans hle (max_le hub hvb)
  have hbound_xpow : ∀ m : ℕ, D.toFun (QuadExt.xEl ^ m) = 0 ∨
      (degW2 (D.toFun (QuadExt.xEl ^ m)) : ℤ) ≤ M := by
    intro m
    rw [D.map_pow]
    rcases hx with hx0 | hxb
    · left; rw [hx0, mul_zero]
    · by_cases h0 : ((m : R2) * QuadExt.xEl ^ (m - 1) * D.toFun QuadExt.xEl) = 0
      · left; exact h0
      · right
        have hm1 : degW2 ((m : R2) * QuadExt.xEl ^ (m - 1)) = 0 := by
          have : (m : R2) * QuadExt.xEl ^ (m - 1) = ⟨Polynomial.C ((m : P1) * Polynomial.X ^ (m - 1)), 0⟩ := by
            rw [QuadExt.xEl_pow]; apply QuadExt.ext <;> simp [px, map_mul, map_pow, map_natCast]
          rw [this]
          change max (if _ = 0 then 0 else 2 * (Polynomial.C ((m : P1) * Polynomial.X ^ (m - 1))).natDegree)
                     (if (0 : P2) = 0 then 0 else _) = 0
          simp only [Polynomial.natDegree_C, mul_zero, ↓reduceIte, ite_self, Nat.max_self]
        have hle := degW2_mul_le_R2 ((m : R2) * QuadExt.xEl ^ (m - 1)) (D.toFun QuadExt.xEl)
        rw [hm1, zero_add] at hle
        exact le_trans (by exact_mod_cast hle) hxb
  have hbound_C : ∀ f : P1, D.toFun ⟨Polynomial.C f, 0⟩ = 0 ∨
      (degW2 (D.toFun ⟨Polynomial.C f, 0⟩) : ℤ) ≤ M := by
    intro f
    induction f using Polynomial.induction_on' with
    | h_add f1 f2 h1 h2 =>
      have hadd : (⟨Polynomial.C (f1 + f2), 0⟩ : R2) = ⟨Polynomial.C f1, 0⟩ + ⟨Polynomial.C f2, 0⟩ := by
        apply QuadExt.ext <;> simp
      rw [hadd]; exact hbound_add _ _ M h1 h2
    | h_monomial m r =>
      have hmon : (⟨Polynomial.C (Polynomial.monomial m r), 0⟩ : R2) =
          QuadExt.qMap Δ2 r * QuadExt.xEl ^ m := by
        rw [QuadExt.xEl_pow]
        apply QuadExt.ext
        · simp only [QuadExt.mul_p, QuadExt.qMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            mul_zero, add_zero, pc, px, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
        · simp [QuadExt.qMap]
      rw [hmon, D.map_qMap_mul]
      rcases hbound_xpow m with h0 | hb
      · left; rw [h0, mul_zero]
      · right
        have hle := degW2_mul_le_R2 (QuadExt.qMap Δ2 r) (D.toFun (QuadExt.xEl ^ m))
        rw [degW2_qMap, zero_add] at hle
        exact le_trans (by exact_mod_cast hle) hb
  have hbound_ypow : ∀ n : ℕ, D.toFun (QuadExt.yEl ^ n) = 0 ∨
      (degW2 (D.toFun (QuadExt.yEl ^ n)) : ℤ) ≤ (2 * n : ℤ) + M := by
    intro n
    rw [D.map_pow]
    rcases hy with hy0 | hyb
    · left; rw [hy0, mul_zero]
    · cases n with
      | zero => left; simp
      | succ k =>
        right
        have hle := degW2_mul_le_R2 (((k + 1 : ℕ) : R2) * QuadExt.yEl ^ k) (D.toFun QuadExt.yEl)
        have hdegk : degW2 (((k + 1 : ℕ) : R2) * QuadExt.yEl ^ k) ≤ 2 * k := by
          have heq : (((k + 1 : ℕ) : R2) * QuadExt.yEl ^ k) = ⟨((k + 1 : ℕ) : P2) * py ^ k, 0⟩ := by
            rw [QuadExt.yEl_pow]; apply QuadExt.ext <;> simp
          rw [heq]; dsimp [degW2]
          split_ifs with h0
          · simp
          · simp only [Nat.max_zero]
            have h1 : (((k + 1 : ℕ) : P2) * py ^ k).natDegree ≤ k := by
              calc (((k + 1 : ℕ) : P2) * py ^ k).natDegree
                  ≤ (((k + 1 : ℕ) : P2)).natDegree + (py ^ k).natDegree := Polynomial.natDegree_mul_le
                _ ≤ 0 + k := by
                    have hnc : (((k + 1 : ℕ) : P2)).natDegree = 0 := by
                      rw [show ((k + 1 : ℕ) : P2) = Polynomial.C ((k + 1 : ℕ) : P1) by simp]
                      exact Polynomial.natDegree_C _
                    have hpy : (py ^ k).natDegree ≤ k := by
                      dsimp [py]; rw [Polynomial.natDegree_X_pow]
                    omega
                _ = k := by omega
            omega
        have hle' : (degW2 ((((k + 1 : ℕ) : R2) * QuadExt.yEl ^ k) * D.toFun QuadExt.yEl) : ℤ) ≤
            (2 * k : ℤ) + (2 + M) := by omega
        push_cast; linarith
  have hbound_p : ∀ p : P2, ∀ d : ℕ, (∀ i, d < i → p.coeff i = 0) →
      D.toFun ⟨p, 0⟩ = 0 ∨ (degW2 (D.toFun ⟨p, 0⟩) : ℤ) ≤ (2 * d : ℤ) + M := by
    intro p d hd
    have hsum : (⟨p, 0⟩ : R2) = ∑ n ∈ Finset.range (d + 1), ⟨Polynomial.C (p.coeff n), 0⟩ * QuadExt.yEl ^ n := by
      apply QuadExt.ext
      · have hproj : ∀ s : Finset ℕ, (∑ n ∈ s, (⟨Polynomial.C (p.coeff n), 0⟩ * QuadExt.yEl ^ n : R2)).p =
            ∑ n ∈ s, Polynomial.monomial n (p.coeff n) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih =>
            rw [Finset.sum_insert hx, QuadExt.add_p, ih, Finset.sum_insert hx, QuadExt.yEl_pow]
            simp [py, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hproj]
        apply Polynomial.ext; intro k
        rw [Polynomial.finset_sum_coeff]
        by_cases hk : k ≤ d
        · rw [Finset.sum_eq_single k]
          · simp
          · intro n _ hne; simp [Polynomial.coeff_monomial, hne]
          · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
        · rw [Finset.sum_eq_zero, hd k (by omega)]
          intro n hn
          have hnd : n < d + 1 := Finset.mem_range.mp hn
          simp [Polynomial.coeff_monomial, show n ≠ k by omega]
      · have hproj : ∀ s : Finset ℕ, (∑ n ∈ s, (⟨Polynomial.C (p.coeff n), 0⟩ * QuadExt.yEl ^ n : R2)).q = 0 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih => rw [Finset.sum_insert hx, QuadExt.add_q, ih, QuadExt.yEl_pow]; simp
        rw [hproj]
    rw [hsum]
    suffices ∀ s : Finset ℕ, (∀ n ∈ s, n ≤ d) →
        D.toFun (∑ n ∈ s, ⟨Polynomial.C (p.coeff n), 0⟩ * QuadExt.yEl ^ n) = 0 ∨
        (degW2 (D.toFun (∑ n ∈ s, ⟨Polynomial.C (p.coeff n), 0⟩ * QuadExt.yEl ^ n)) : ℤ) ≤ (2 * d : ℤ) + M from
      this (Finset.range (d + 1)) (fun n hn => by have := Finset.mem_range.mp hn; omega)
    intro s hs
    induction s using Finset.induction_on with
    | empty => left; simp [D.map_zero]
    | @insert n s hns ih =>
      rw [Finset.sum_insert hns]
      apply hbound_add _ _ ((2 * d : ℤ) + M)
      · rw [D.map_mul']
        have hnd : n ≤ d := hs n (Finset.mem_insert_self n s)
        have ht1 : ⟨Polynomial.C (p.coeff n), 0⟩ * D.toFun (QuadExt.yEl ^ n) = 0 ∨
            (degW2 (⟨Polynomial.C (p.coeff n), 0⟩ * D.toFun (QuadExt.yEl ^ n)) : ℤ) ≤ (2 * d : ℤ) + M := by
          rcases hbound_ypow n with h0 | hb
          · left; rw [h0, mul_zero]
          · right
            have hle := degW2_mul_le_R2 (⟨Polynomial.C (p.coeff n), 0⟩ : R2) (D.toFun (QuadExt.yEl ^ n))
            have hc0 : degW2 (⟨Polynomial.C (p.coeff n), 0⟩ : R2) = 0 := by
              dsimp [degW2]; split_ifs <;> simp
            rw [hc0, zero_add] at hle
            omega
        have ht2 : D.toFun ⟨Polynomial.C (p.coeff n), 0⟩ * QuadExt.yEl ^ n = 0 ∨
            (degW2 (D.toFun ⟨Polynomial.C (p.coeff n), 0⟩ * QuadExt.yEl ^ n) : ℤ) ≤ (2 * d : ℤ) + M := by
          rcases hbound_C (p.coeff n) with h0 | hb
          · left; rw [h0, zero_mul]
          · right
            have hle := degW2_mul_le_R2 (D.toFun ⟨Polynomial.C (p.coeff n), 0⟩) (QuadExt.yEl ^ n)
            have hyn : degW2 (QuadExt.yEl ^ n : R2) ≤ 2 * n := by
              rw [QuadExt.yEl_pow]; dsimp [degW2, py]
              split_ifs <;> simp [Polynomial.natDegree_X_pow]
            omega
        rcases ht1 with h10 | h1b <;> rcases ht2 with h20 | h2b
        · left; rw [h10, h20, add_zero]
        · right; rw [h10, zero_add]; exact h2b
        · right; rw [h20, add_zero]; exact h1b
        · right
          exact le_trans (by exact_mod_cast degW2_add_le _ _) (max_le h1b h2b)
      · exact ih (fun m hm => hs m (Finset.mem_insert_of_mem hm))
  intro a
  have ha_split : a = ⟨a.p, 0⟩ + ⟨a.q, 0⟩ * QuadExt.zEl := by apply QuadExt.ext <;> simp [QuadExt.zEl]
  suffices D.toFun (⟨a.p, 0⟩ + ⟨a.q, 0⟩ * QuadExt.zEl) = 0 ∨
      (degW2 (D.toFun (⟨a.p, 0⟩ + ⟨a.q, 0⟩ * QuadExt.zEl)) : ℤ) ≤ (degW2 a : ℤ) + M by
    rwa [← ha_split] at this
  apply hbound_add _ _ ((degW2 a : ℤ) + M)
  · by_cases hp0 : a.p = 0
    · left; rw [hp0]; exact D.map_zero
    · have hle_d : 2 * a.p.natDegree ≤ degW2 a := by
        dsimp [degW2]; simp only [hp0, ↓reduceIte]; exact le_max_left _ _
      rcases hbound_p a.p a.p.natDegree (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi) with h0 | hb
      · left; exact h0
      · right; omega
  · by_cases hq0 : a.q = 0
    · left; rw [hq0]; have : (⟨0, 0⟩ : R2) = 0 := rfl; rw [this, zero_mul, D.map_zero]
    · have hle_d : 2 * a.q.natDegree + 1 ≤ degW2 a := by
        dsimp [degW2]; simp only [hq0, ↓reduceIte]; exact le_max_right _ _
      rw [D.map_mul']
      have ht1 : ⟨a.q, 0⟩ * D.toFun QuadExt.zEl = 0 ∨
          (degW2 (⟨a.q, 0⟩ * D.toFun QuadExt.zEl) : ℤ) ≤ (degW2 a : ℤ) + M := by
        rcases hz with hz0 | hzb
        · left; rw [hz0, mul_zero]
        · right
          have hle := degW2_mul_le_R2 (⟨a.q, 0⟩ : R2) (D.toFun QuadExt.zEl)
          have hqd : degW2 (⟨a.q, 0⟩ : R2) = 2 * a.q.natDegree := by
            dsimp [degW2]; simp [hq0]
          rw [hqd] at hle; omega
      have ht2 : D.toFun ⟨a.q, 0⟩ * QuadExt.zEl = 0 ∨
          (degW2 (D.toFun ⟨a.q, 0⟩ * QuadExt.zEl) : ℤ) ≤ (degW2 a : ℤ) + M := by
        rcases hbound_p a.q a.q.natDegree (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi) with h0 | hb
        · left; rw [h0, zero_mul]
        · right
          have hle := degW2_mul_le_R2 (D.toFun ⟨a.q, 0⟩) QuadExt.zEl
          rw [degW2_z2] at hle; omega
      rcases ht1 with h10 | h1b <;> rcases ht2 with h20 | h2b
      · left; rw [h10, h20, add_zero]
      · right; rw [h10, zero_add]; exact h2b
      · right; rw [h20, add_zero]; exact h1b
      · right
        exact le_trans (by exact_mod_cast degW2_add_le _ _) (max_le h1b h2b)

private noncomputable def DbarFun (D : LND R2) (M : ℤ) (b : B0) : B0 :=
  ∑ k ∈ Finset.range (degW2 b + 1), homPartZ ((k : ℤ) + M) (D.toFun (castR2 (homPart k b)))

private lemma DbarFun_eq_of_le (D : LND R2) (M : ℤ) (b : B0) {N : ℕ} (hN : degW2 b ≤ N) :
    DbarFun D M b = ∑ k ∈ Finset.range (N + 1), homPartZ ((k : ℤ) + M) (D.toFun (castR2 (homPart k b))) := by
  dsimp [DbarFun]
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1))
  intro k _ hnot
  have hgt : degW2 b < k := by
    simp only [Finset.mem_range] at hnot; omega
  rw [homPart_eq_zero_of_gt hgt]
  have : castR2 (0 : B0) = 0 := rfl
  rw [this, D.map_zero, homPartZ_zero]

private lemma DbarFun_hom (D : LND R2) (M : ℤ) (b : B0) (k : ℕ) :
    DbarFun D M (homPart k b) = homPartZ ((k : ℤ) + M) (D.toFun (castR2 (homPart k b))) := by
  have hdeg : degW2 (homPart k b : B0) ≤ k := degW2_homPart_le k b
  rw [DbarFun_eq_of_le D M (homPart k b) hdeg]
  rw [Finset.sum_eq_single k]
  · have hhh : (homPart k (homPart k b : B0) : B0) = homPart k b := by
      dsimp [homPart]; split_ifs <;> (apply QuadExt.ext <;> simp)
    rw [hhh]
  · intro j _ hjk
    have hhj : (homPart j (homPart k b : B0) : B0) = 0 := by
      dsimp [homPart]
      split_ifs with hj hk
      · apply QuadExt.ext <;> simp [Polynomial.coeff_monomial, show k / 2 ≠ j / 2 by omega]
      · apply QuadExt.ext <;> simp
      · apply QuadExt.ext <;> simp
      · apply QuadExt.ext <;> simp [Polynomial.coeff_monomial, show k / 2 ≠ j / 2 by omega]
    rw [hhj]; have : castR2 (0 : B0) = 0 := rfl; rw [this, D.map_zero, homPartZ_zero]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

private lemma DbarFun_add (D : LND R2) (M : ℤ) (a b : B0) :
    DbarFun D M (a + b) = DbarFun D M a + DbarFun D M b := by
  set N := max (degW2 a) (degW2 b)
  rw [DbarFun_eq_of_le D M (a + b) (degW2_add_le a b),
      DbarFun_eq_of_le D M a (le_max_left _ _),
      DbarFun_eq_of_le D M b (le_max_right _ _),
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [homPart_add]
  have hcast : ∀ x y : B0, castR2 (x + y) = castR2 x + castR2 y := fun _ _ => rfl
  rw [hcast, D.map_add', homPartZ_add]

private lemma DbarFun_sum (D : LND R2) (M : ℤ) {ι : Type*} (s : Finset ι) (f : ι → B0) :
    DbarFun D M (∑ i ∈ s, f i) = ∑ i ∈ s, DbarFun D M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    dsimp [DbarFun]
    apply Finset.sum_eq_zero
    intro k _
    rw [homPart_zero]
    have : castR2 (0 : B0) = 0 := rfl
    rw [this, D.map_zero, homPartZ_zero]
  | @insert x s hx ih => rw [Finset.sum_insert hx, DbarFun_add, ih, Finset.sum_insert hx]

private lemma homPart_of_le_deg (a : R2) (m : ℕ) (hm : degW2 a ≤ m) (k : ℤ) (hk : (m : ℤ) < k) :
    (homPartZ k a : B0) = 0 := by
  dsimp [homPartZ]
  split_ifs with h0
  · apply homPart_eq_zero_of_gt
    omega
  · rfl

private lemma DbarFun_mul (D : LND R2) (M : ℤ)
    (hbd : ∀ a : R2, D.toFun a = 0 ∨ (degW2 (D.toFun a) : ℤ) ≤ (degW2 a : ℤ) + M)
    (a b : B0) :
    DbarFun D M (a * b) = a * DbarFun D M b + DbarFun D M a * b := by
  have hhom_mul : ∀ (k1 k2 : ℕ) (x y : B0),
      let hx : B0 := homPart k1 x
      let hy : B0 := homPart k2 y
      DbarFun D M (hx * hy) = hx * DbarFun D M hy + DbarFun D M hx * hy := by
    intro k1 k2 x y
    dsimp only
    set hx : B0 := homPart k1 x
    set hy : B0 := homPart k2 y
    have hdeg_x : degW2 (castR2 hx) ≤ k1 := by rw [degW2_castR2]; exact degW2_homPart_le k1 x
    have hdeg_y : degW2 (castR2 hy) ≤ k2 := by rw [degW2_castR2]; exact degW2_homPart_le k2 y
    have hprod_hom : hx * hy = homPart (k1 + k2) (hx * hy) := by
      have h1 := homPart_mul_R2_top (castR2 hx) (castR2 hy) k1 k2 hdeg_x hdeg_y
      have hhhx : (homPart k1 (castR2 hx) : B0) = hx := by
        dsimp [castR2, hx, homPart]; split_ifs <;> (apply QuadExt.ext <;> simp)
      have hhhy : (homPart k2 (castR2 hy) : B0) = hy := by
        dsimp [castR2, hy, homPart]; split_ifs <;> (apply QuadExt.ext <;> simp)
      rw [hhhx, hhhy] at h1
      have hdiff_p : (homPart (k1 + k2) (castR2 hx * castR2 hy) : B0) = homPart (k1 + k2) (hx * hy) := by
        rcases Nat.even_or_odd' k1 with ⟨d1, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k2 with ⟨d2, rfl | rfl⟩
        · dsimp [castR2, hx, hy, homPart]; apply QuadExt.ext <;> simp
        · dsimp [castR2, hx, hy, homPart]; apply QuadExt.ext <;> simp
        · dsimp [castR2, hx, hy, homPart]; apply QuadExt.ext <;> simp
        · dsimp [castR2, hx, hy, homPart]
          simp only [if_pos (by omega : (2 * d1 + 1 + (2 * d2 + 1)) % 2 = 0),
              if_neg (by omega : (2 * d1 + 1) % 2 ≠ 0),
              if_neg (by omega : (2 * d2 + 1) % 2 ≠ 0)]
          apply QuadExt.ext
          · simp only [QuadExt.mul_p, zero_mul, zero_add]
            congr 1
            have hdiv : (2 * d1 + 1 + (2 * d2 + 1)) / 2 = d1 + d2 + 1 := by omega
            have hd1 : (2 * d1 + 1) / 2 = d1 := by omega
            have hd2 : (2 * d2 + 1) / 2 = d2 := by omega
            rw [hdiv, hd1, hd2]
            have hΔ : Δ2 = Δ0 + 1 := rfl
            rw [hΔ, add_mul, one_mul, add_mul, Polynomial.monomial_mul_monomial,
                Polynomial.coeff_add, Polynomial.coeff_monomial, if_neg (by omega), add_zero]
          · simp
      rw [← hdiff_p, h1]
    conv_lhs => rw [hprod_hom]
    rw [DbarFun_hom, ← hprod_hom]
    dsimp only [hx, hy]
    rw [DbarFun_hom, DbarFun_hom]
    change homPartZ (((k1 + k2 : ℕ) : ℤ) + M) (D.toFun (castR2 (hx * hy))) =
      hx * homPartZ ((k2 : ℤ) + M) (D.toFun (castR2 hy)) +
      homPartZ ((k1 : ℤ) + M) (D.toFun (castR2 hx)) * hy
    have hdiff_eq : ∃ rem : R2, castR2 hx * castR2 hy = castR2 (hx * hy) + rem ∧
        (rem = 0 ∨ (degW2 rem : ℤ) + 2 ≤ (k1 : ℤ) + (k2 : ℤ)) := by
      rcases Nat.even_or_odd' k1 with ⟨d1, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k2 with ⟨d2, rfl | rfl⟩
      · refine ⟨0, ?_, Or.inl rfl⟩
        apply QuadExt.ext <;> simp [castR2, hx, hy, homPart, show 2 * d1 % 2 = 0 by omega, show 2 * d2 % 2 = 0 by omega]
      · refine ⟨0, ?_, Or.inl rfl⟩
        apply QuadExt.ext <;> simp [castR2, hx, hy, homPart, show 2 * d1 % 2 = 0 by omega, show (2 * d2 + 1) % 2 ≠ 0 by omega]
      · refine ⟨0, ?_, Or.inl rfl⟩
        apply QuadExt.ext <;> simp [castR2, hx, hy, homPart, show (2 * d1 + 1) % 2 ≠ 0 by omega, show 2 * d2 % 2 = 0 by omega]
      · refine ⟨⟨Polynomial.monomial (d1 + d2) (x.q.coeff d1 * y.q.coeff d2), 0⟩, ?_, ?_⟩
        · apply QuadExt.ext
          · simp only [castR2, hx, hy, homPart, if_neg (by omega : (2 * d1 + 1) % 2 ≠ 0),
              if_neg (by omega : (2 * d2 + 1) % 2 ≠ 0),
              show (2 * d1 + 1) / 2 = d1 by omega, show (2 * d2 + 1) / 2 = d2 by omega,
              QuadExt.mul_p, QuadExt.add_p, zero_mul, zero_add]
            have hΔ : Δ2 = Δ0 + 1 := rfl
            rw [hΔ, add_mul, one_mul, add_mul, Polynomial.monomial_mul_monomial]
          · simp [castR2, hx, hy, homPart, show (2 * d1 + 1) % 2 ≠ 0 by omega,
              show (2 * d2 + 1) % 2 ≠ 0 by omega]
        · right
          dsimp [degW2]; simp only [Nat.max_zero]
          split_ifs with h0
          · omega
          · have h1 : (Polynomial.monomial (d1 + d2) (x.q.coeff d1 * y.q.coeff d2)).natDegree ≤ d1 + d2 :=
              Polynomial.natDegree_monomial_le _
            omega
    rcases hdiff_eq with ⟨rem, hrem_eq, hrem_deg⟩
    have hDrem0 : (homPartZ (((k1 + k2 : ℕ) : ℤ) + M) (D.toFun rem) : B0) = 0 := by
      rcases hrem_deg with rfl | hle
      · rw [D.map_zero, homPartZ_zero]
      · rcases hbd rem with h0 | hdb
        · rw [h0, homPartZ_zero]
        · exact homPart_of_le_deg (D.toFun rem) (degW2 (D.toFun rem)) le_rfl _ (by omega)
    have hDprod : (homPartZ (((k1 + k2 : ℕ) : ℤ) + M) (D.toFun (castR2 (hx * hy))) : B0) =
        (homPartZ (((k1 + k2 : ℕ) : ℤ) + M) (D.toFun (castR2 hx * castR2 hy)) : B0) := by
      rw [hrem_eq, D.map_add', homPartZ_add, hDrem0, add_zero]
    rw [hDprod, D.map_mul', homPartZ_add]
    have hterm : ∀ (u v : B0) (ku kv : ℕ), degW2 (castR2 u) ≤ ku →
        (homPart ku (castR2 u) : B0) = u → degW2 (castR2 v) ≤ kv →
        (homPartZ (((ku + kv : ℕ) : ℤ) + M) (castR2 u * D.toFun (castR2 v)) : B0) =
          u * (homPartZ ((kv : ℤ) + M) (D.toFun (castR2 v)) : B0) := by
      intro u v ku kv hdu hu_self hdv
      rcases hbd (castR2 v) with h0 | hdb
      · rw [h0, mul_zero, homPartZ_zero, homPartZ_zero, mul_zero]
      · have hdb2 : (degW2 (D.toFun (castR2 v)) : ℤ) ≤ (kv : ℤ) + M := by omega
        by_cases hneg : (kv : ℤ) + M < 0
        · exfalso; omega
        · push_neg at hneg
          have hkvM : ((kv : ℤ) + M).toNat = (kv : ℤ) + M := Int.toNat_of_nonneg hneg
          have hsumM : ((((ku + kv : ℕ) : ℤ) + M)).toNat = ku + ((kv : ℤ) + M).toNat := by omega
          have hnonneg2 : 0 ≤ ((ku + kv : ℕ) : ℤ) + M := by omega
          dsimp [homPartZ]
          rw [if_pos hnonneg2, if_pos hneg, hsumM]
          have hdv2 : degW2 (D.toFun (castR2 v)) ≤ ((kv : ℤ) + M).toNat := by omega
          rw [homPart_mul_R2_top (castR2 u) (D.toFun (castR2 v)) ku _ hdu hdv2, hu_self]
    have hhhx : (homPart k1 (castR2 hx) : B0) = hx := by
      dsimp [castR2, hx, homPart]; split_ifs <;> (apply QuadExt.ext <;> simp)
    have hhhy : (homPart k2 (castR2 hy) : B0) = hy := by
      dsimp [castR2, hy, homPart]; split_ifs <;> (apply QuadExt.ext <;> simp)
    have h1 := hterm hx hy k1 k2 hdeg_x hhhx hdeg_y
    have h2 : (homPartZ (((k1 + k2 : ℕ) : ℤ) + M) (D.toFun (castR2 hx) * castR2 hy) : B0) =
        (homPartZ ((k1 : ℤ) + M) (D.toFun (castR2 hx)) : B0) * hy := by
      rw [mul_comm, show ((k1 + k2 : ℕ) : ℤ) = ((k2 + k1 : ℕ) : ℤ) by omega,
          hterm hy hx k2 k1 hdeg_y hhhy hdeg_x, mul_comm]
    rw [h1, h2]
  calc DbarFun D M (a * b)
      = DbarFun D M ((∑ k1 ∈ Finset.range (degW2 a + 1), homPart k1 a) *
          (∑ k2 ∈ Finset.range (degW2 b + 1), homPart k2 b)) := by
            rw [sum_homPart a le_rfl, sum_homPart b le_rfl]
    _ = ∑ k1 ∈ Finset.range (degW2 a + 1), ∑ k2 ∈ Finset.range (degW2 b + 1),
          DbarFun D M (homPart k1 a * homPart k2 b) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, DbarFun_sum]
    _ = ∑ k1 ∈ Finset.range (degW2 a + 1), ∑ k2 ∈ Finset.range (degW2 b + 1),
          (homPart k1 a * DbarFun D M (homPart k2 b) + DbarFun D M (homPart k1 a) * homPart k2 b) := by
            apply Finset.sum_congr rfl; intro k1 _; apply Finset.sum_congr rfl; intro k2 _
            exact hhom_mul k1 k2 a b
    _ = (∑ k1 ∈ Finset.range (degW2 a + 1), homPart k1 a) *
          DbarFun D M (∑ k2 ∈ Finset.range (degW2 b + 1), homPart k2 b) +
        DbarFun D M (∑ k1 ∈ Finset.range (degW2 a + 1), homPart k1 a) *
          (∑ k2 ∈ Finset.range (degW2 b + 1), homPart k2 b) := by
            simp_rw [Finset.sum_add_distrib, DbarFun_sum, Finset.sum_mul, Finset.mul_sum]
    _ = a * DbarFun D M b + DbarFun D M a * b := by
            rw [sum_homPart a le_rfl, sum_homPart b le_rfl]

private lemma DbarFun_iter_hom (D : LND R2) (M : ℤ)
    (hbd : ∀ a : R2, D.toFun a = 0 ∨ (degW2 (D.toFun a) : ℤ) ≤ (degW2 a : ℤ) + M)
    (b : B0) (k : ℕ) :
    ∀ n : ℕ, (DbarFun D M)^[n] (homPart k b) =
      homPartZ ((k : ℤ) + (n : ℤ) * M) (D.toFun^[n] (castR2 (homPart k b))) := by
  intro n
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero, homPartZ]
    rw [if_pos (Int.natCast_nonneg k)]
    simp only [Int.toNat_natCast]
    dsimp [castR2, homPart]; split_ifs <;> (apply QuadExt.ext <;> simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hdeg_iter : ∀ m : ℕ, ∀ x : R2, degW2 x ≤ k →
        D.toFun^[m] x = 0 ∨ (degW2 (D.toFun^[m] x) : ℤ) ≤ (k : ℤ) + (m : ℤ) * M := by
      intro m; induction m with
      | zero => intro x hx; right; simp; exact_mod_cast hx
      | succ m ihm =>
        intro x hx
        rw [Function.iterate_succ_apply']
        rcases ihm x hx with h0 | hbm
        · left; rw [h0, D.map_zero]
        · rcases hbd (D.toFun^[m] x) with h0 | hdb
          · left; exact h0
          · right; push_cast; linarith
    have hdeg_hk : degW2 (castR2 (homPart k b)) ≤ k := by rw [degW2_castR2]; exact degW2_homPart_le k b
    set y : R2 := D.toFun^[n] (castR2 (homPart k b))
    rcases hdeg_iter n (castR2 (homPart k b)) hdeg_hk with hy0 | hyb
    · change y = 0 at hy0
      rw [hy0, D.map_zero, homPartZ_zero, homPartZ_zero]
      have : DbarFun D M 0 = 0 := by
        have := DbarFun_sum D M (∅ : Finset ℕ) (fun _ => (0 : B0))
        simpa using this
      exact this
    · change (degW2 y : ℤ) ≤ (k : ℤ) + (n : ℤ) * M at hyb
      by_cases hkn : (k : ℤ) + (n : ℤ) * M < 0
      · exfalso; omega
      · push_neg at hkn
        set K : ℕ := ((k : ℤ) + (n : ℤ) * M).toNat
        have hK : (K : ℤ) = (k : ℤ) + (n : ℤ) * M := Int.toNat_of_nonneg hkn
        have hhom_eq : (homPartZ ((k : ℤ) + (n : ℤ) * M) y : B0) = homPart K (castB0 y) := by
          dsimp [homPartZ, castB0]; rw [if_pos hkn]; rfl
        rw [hhom_eq, DbarFun_hom]
        have hy_split : y = castR2 (homPart K (castB0 y)) + (y - castR2 (homPart K (castB0 y))) := by
          ring
        set rem : R2 := y - castR2 (homPart K (castB0 y))
        have hrem_deg : rem = 0 ∨ degW2 rem < K := by
          by_cases hrem0 : rem = 0
          · left; exact hrem0
          · right
            have hyK : degW2 y ≤ K := by omega
            have hrem_le : degW2 rem ≤ K := by
              have h1 := degW2_add_le y (-castR2 (homPart K (castB0 y)))
              have hneg_deg : degW2 (-castR2 (homPart K (castB0 y))) = degW2 (castR2 (homPart K (castB0 y))) := by
                dsimp [degW2]; simp
              have hcast_deg : degW2 (castR2 (homPart K (castB0 y))) ≤ K := by
                rw [degW2_castR2]; exact degW2_homPart_le K (castB0 y)
              have hsub : rem = y + (-castR2 (homPart K (castB0 y))) := sub_eq_add_neg _ _
              rw [hsub]; exact le_trans h1 (max_le hyK (by omega))
            have hrem_ne : degW2 rem ≠ K := by
              intro hEq
              have htop0 : (homPart K rem : B0) = 0 := by
                dsimp [rem, castR2, castB0, homPart]
                split_ifs <;> (apply QuadExt.ext <;> simp)
              rw [← hEq] at htop0
              exact homPart_degW2_ne_zero hrem0 htop0
            omega
        have hDrem0 : (homPartZ ((k : ℤ) + ((n + 1 : ℕ) : ℤ) * M) (D.toFun rem) : B0) = 0 := by
          rcases hrem_deg with hrem0 | hlt
          · rw [hrem0, D.map_zero, homPartZ_zero]
          · rcases hbd rem with h0 | hdb
            · rw [h0, homPartZ_zero]
            · have hltz : (degW2 (D.toFun rem) : ℤ) < (k : ℤ) + ((n + 1 : ℕ) : ℤ) * M := by
                have hlt' : (degW2 rem : ℤ) < (K : ℤ) := by exact_mod_cast hlt
                push_cast; linarith
              exact homPart_of_le_deg (D.toFun rem) (degW2 (D.toFun rem)) le_rfl _ hltz
        have hidx : (K : ℤ) + M = (k : ℤ) + ((n + 1 : ℕ) : ℤ) * M := by push_cast; linarith
        rw [hidx]
        conv_rhs => rw [hy_split, D.map_add', homPartZ_add, hDrem0, add_zero]

private noncomputable def makeDbar (D : LND R2) (M : ℤ)
    (hbd : ∀ a : R2, D.toFun a = 0 ∨ (degW2 (D.toFun a) : ℤ) ≤ (degW2 a : ℤ) + M) : LND B0 where
  toFun := DbarFun D M
  map_add' := DbarFun_add D M
  map_mul' := DbarFun_mul D M hbd
  locally_nilpotent' b := by
    rw [← sum_homPart b le_rfl]
    suffices ∀ s : Finset ℕ, ∃ N : ℕ, (DbarFun D M)^[N] (∑ k ∈ s, homPart k b) = 0 from
      this (Finset.range (degW2 b + 1))
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert k s hks ih =>
      rcases ih with ⟨N1, hN1⟩
      obtain ⟨N2, hN2⟩ := D.locally_nilpotent' (castR2 (homPart k b))
      refine ⟨max N1 N2, ?_⟩
      have hiter_add : ∀ n : ℕ, ∀ u v : B0,
          (DbarFun D M)^[n] (u + v) = (DbarFun D M)^[n] u + (DbarFun D M)^[n] v := by
        intro n; induction n with
        | zero => intro u v; rfl
        | succ n ihn => intro u v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ihn, DbarFun_add]
      have hiter_zero : ∀ n : ℕ, (DbarFun D M)^[n] 0 = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn =>
          rw [Function.iterate_succ_apply', ihn]
          have := DbarFun_sum D M (∅ : Finset ℕ) (fun _ => (0 : B0))
          simpa using this
      rw [Finset.sum_insert hks, hiter_add]
      have hpart1 : (DbarFun D M)^[max N1 N2] (homPart k b) = 0 := by
        rw [DbarFun_iter_hom D M hbd b k]
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_right N1 N2)
        rw [ht, Nat.add_comm N2 t, Function.iterate_add_apply, hN2, D.iter_zero, homPartZ_zero]
      have hpart2 : (DbarFun D M)^[max N1 N2] (∑ j ∈ s, homPart j b) = 0 := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_left N1 N2)
        rw [ht, Nat.add_comm N1 t, Function.iterate_add_apply, hN1, hiter_zero]
      rw [hpart1, hpart2, add_zero]

private lemma Dbar_homog_shape (D : LND R2) (M : ℤ)
    (hbd : ∀ a : R2, D.toFun a = 0 ∨ (degW2 (D.toFun a) : ℤ) ≤ (degW2 a : ℤ) + M)
    (b : B0) (k : ℕ) (hb : b = homPart k b) :
    let Dbar := makeDbar D M hbd
    Dbar.toFun b = homPartZ ((k : ℤ) + M) (D.toFun (castR2 b)) := by
  dsimp [makeDbar]
  conv_lhs => rw [hb]
  rw [DbarFun_hom, ← hb]

private lemma Dbar_ne_zero_implies_M_neg_one (D : LND R2) (M : ℤ)
    (hbd : ∀ a : R2, D.toFun a = 0 ∨ (degW2 (D.toFun a) : ℤ) ≤ (degW2 a : ℤ) + M)
    (hne : (makeDbar D M hbd).toFun QuadExt.xEl ≠ 0 ∨
           (makeDbar D M hbd).toFun QuadExt.yEl ≠ 0 ∨
           (makeDbar D M hbd).toFun QuadExt.zEl ≠ 0) :
    M = -1 ∧ (makeDbar D M hbd).toFun QuadExt.xEl = 0 ∧
      (makeDbar D M hbd).toFun QuadExt.yEl ≠ 0 := by
  set Dbar := makeDbar D M hbd
  have hx_hom : (QuadExt.xEl : B0) = homPart 0 (QuadExt.xEl : B0) := by
    apply QuadExt.ext <;> simp [homPart, QuadExt.xEl, px]
  have hy_hom : (QuadExt.yEl : B0) = homPart 2 (QuadExt.yEl : B0) := by
    apply QuadExt.ext
    · change Polynomial.X = Polynomial.monomial (2 / 2) (Polynomial.X.coeff (2 / 2))
      rw [show 2 / 2 = 1 by decide, Polynomial.coeff_X_one, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp
    · simp [homPart, QuadExt.yEl]
  have hz_hom : (QuadExt.zEl : B0) = homPart 1 (QuadExt.zEl : B0) := by
    apply QuadExt.ext <;> simp [homPart, QuadExt.zEl]
  have hDx := Dbar_homog_shape D M hbd QuadExt.xEl 0 hx_hom
  have hDy := Dbar_homog_shape D M hbd QuadExt.yEl 2 hy_hom
  have hDz := Dbar_homog_shape D M hbd QuadExt.zEl 1 hz_hom
  have hrel : 2 * (QuadExt.zEl : B0) * Dbar.toFun QuadExt.zEl =
      2 * QuadExt.xEl * Dbar.toFun QuadExt.xEl * QuadExt.yEl +
      QuadExt.xEl ^ 2 * Dbar.toFun QuadExt.yEl := by
    have h := congrArg Dbar.toFun B0_z_sq
    rw [Dbar.map_pow, Dbar.map_mul', Dbar.map_pow] at h
    simp only [Nat.cast_ofNat, Nat.add_sub_cancel, pow_one] at h
    linear_combination h
  have hx0 : (QuadExt.xEl : B0) ≠ 0 := fun h => Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp (congrArg QuadExt.p h))
  have hy0 : (QuadExt.yEl : B0) ≠ 0 := fun h => Polynomial.X_ne_zero (congrArg QuadExt.p h)
  have hz0 : (QuadExt.zEl : B0) ≠ 0 := fun h => one_ne_zero (congrArg QuadExt.q h)
  have hnot_lt_neg2 : ¬ M ≤ -3 := by
    intro hM
    have h1 : Dbar.toFun QuadExt.xEl = 0 := by rw [hDx]; dsimp [homPartZ]; rw [if_neg (by omega)]
    have h2 : Dbar.toFun QuadExt.yEl = 0 := by rw [hDy]; dsimp [homPartZ]; rw [if_neg (by omega)]
    have h3 : Dbar.toFun QuadExt.zEl = 0 := by rw [hDz]; dsimp [homPartZ]; rw [if_neg (by omega)]
    rcases hne with h | h | h <;> exact h (by assumption)
  have hnot_neg2 : M ≠ -2 := by
    intro rfl
    have h1 : Dbar.toFun QuadExt.xEl = 0 := by rw [hDx]; dsimp [homPartZ]; rw [if_neg (by omega)]
    have h3 : Dbar.toFun QuadExt.zEl = 0 := by rw [hDz]; dsimp [homPartZ]; rw [if_neg (by omega)]
    rw [h1, h3] at hrel
    have h2' : (QuadExt.xEl : B0) ^ 2 * Dbar.toFun QuadExt.yEl = 0 := by linear_combination -hrel
    have h2 : Dbar.toFun QuadExt.yEl = 0 := (mul_eq_zero.mp h2').resolve_left (pow_ne_zero 2 hx0)
    rcases hne with h | h | h <;> exact h (by assumption)
  have hnot_nonneg : ¬ 0 ≤ M := by
    intro hM
    set m : ℕ := M.toNat
    have hm : (m : ℤ) = M := Int.toNat_of_nonneg hM
    have hy_dvd : (QuadExt.yEl : B0) ∣ Dbar.toFun QuadExt.yEl := by
      rw [hDy]
      dsimp [homPartZ]
      rw [if_pos (by omega)]
      have h2m : ((2 : ℤ) + M).toNat = m + 2 := by omega
      rw [h2m]
      dsimp [homPart]
      split_ifs with hev
      · refine ⟨⟨Polynomial.monomial (m / 2) ((D.toFun (castR2 QuadExt.yEl)).p.coeff ((m + 2) / 2)), 0⟩, ?_⟩
        apply QuadExt.ext
        · simp only [QuadExt.mul_p, QuadExt.yEl, py, mul_zero, add_zero, Polynomial.X_mul_monomial]
          rw [show m / 2 + 1 = (m + 2) / 2 by omega]
        · simp [QuadExt.yEl]
      · refine ⟨⟨0, Polynomial.monomial (m / 2) ((D.toFun (castR2 QuadExt.yEl)).q.coeff ((m + 2) / 2))⟩, ?_⟩
        apply QuadExt.ext
        · simp [QuadExt.yEl]
        · simp only [QuadExt.mul_q, QuadExt.yEl, py, zero_mul, add_zero, Polynomial.X_mul_monomial]
          rw [show m / 2 + 1 = (m + 2) / 2 by omega]
    have hDy0 : Dbar.toFun QuadExt.yEl = 0 := Dbar.eq_zero_of_dvd hy0 hy_dvd
    rcases Nat.even_or_odd' m with ⟨k, hmk | hmk⟩
    · -- M = 2 * k ≥ 0
      have hDx_form : ∃ g : P1, Dbar.toFun QuadExt.xEl = ⟨Polynomial.monomial k g, 0⟩ := by
        rw [hDx]; dsimp [homPartZ]; rw [if_pos (by omega)]
        have h0m : ((0 : ℤ) + M).toNat = 2 * k := by omega
        rw [h0m]; dsimp [homPart]; rw [if_pos (by omega)]
        refine ⟨(D.toFun (castR2 QuadExt.xEl)).p.coeff k, ?_⟩
        apply QuadExt.ext
        · simp [show 2 * k / 2 = k by omega]
        · simp
      have hDz_form : ∃ h : P1, Dbar.toFun QuadExt.zEl = ⟨0, Polynomial.monomial k h⟩ := by
        rw [hDz]; dsimp [homPartZ]; rw [if_pos (by omega)]
        have h1m : ((1 : ℤ) + M).toNat = 2 * k + 1 := by omega
        rw [h1m]; dsimp [homPart]; rw [if_neg (by omega)]
        refine ⟨(D.toFun (castR2 QuadExt.zEl)).q.coeff k, ?_⟩
        apply QuadExt.ext
        · simp
        · simp [show (2 * k + 1) / 2 = k by omega]
      rcases hDx_form with ⟨g, hg⟩
      rcases hDz_form with ⟨h, hh⟩
      rw [hDy0, mul_zero, add_zero, hg, hh] at hrel
      have hp_rel := congrArg (fun a : B0 => a.p.coeff (k + 1)) hrel
      dsimp only at hp_rel
      have h2B0 : (2 : B0) = ⟨Polynomial.C (2 : P1), 0⟩ := by
        rw [show (2 : B0) = (1 : B0) + 1 from one_add_one_eq_two.symm]
        apply QuadExt.ext
        · simp only [QuadExt.add_p, QuadExt.one_p, map_ofNat]; norm_num
        · simp
      have hlhs : (2 * (QuadExt.zEl : B0) * (⟨0, Polynomial.monomial k h⟩ : B0)).p.coeff (k + 1) =
          2 * Polynomial.X ^ 2 * h := by
        have : (2 * (QuadExt.zEl : B0) * (⟨0, Polynomial.monomial k h⟩ : B0)).p =
            Polynomial.monomial (k + 1) (2 * Polynomial.X ^ 2 * h) := by
          rw [h2B0]
          simp only [QuadExt.mul_p, QuadExt.mul_q, QuadExt.zEl,
            mul_zero, zero_mul, add_zero, mul_one, zero_add]
          dsimp [Δ0, px, py]
          rw [← map_pow,
              show Polynomial.C (Polynomial.X ^ 2) * Polynomial.X * Polynomial.C 2 * Polynomial.monomial k h =
                Polynomial.C (2 * Polynomial.X ^ 2) * (Polynomial.X * Polynomial.monomial k h) by
                rw [map_mul, map_ofNat]; ring,
              Polynomial.X_mul_monomial, Polynomial.C_mul_monomial]
        rw [this, Polynomial.coeff_monomial, if_pos rfl]
      have hrhs : (2 * (QuadExt.xEl : B0) * (⟨Polynomial.monomial k g, 0⟩ : B0) * QuadExt.yEl).p.coeff (k + 1) =
          2 * Polynomial.X * g := by
        have : (2 * (QuadExt.xEl : B0) * (⟨Polynomial.monomial k g, 0⟩ : B0) * QuadExt.yEl).p =
            Polynomial.monomial (k + 1) (2 * Polynomial.X * g) := by
          rw [h2B0]
          simp only [QuadExt.mul_p, QuadExt.mul_q, QuadExt.xEl, QuadExt.yEl,
            mul_zero, zero_mul, add_zero]
          dsimp [px, py]
          rw [show Polynomial.C 2 * Polynomial.C Polynomial.X * Polynomial.monomial k g * Polynomial.X =
                Polynomial.C (2 * Polynomial.X) * (Polynomial.X * Polynomial.monomial k g) by
                rw [map_mul, map_ofNat]; ring,
              Polynomial.X_mul_monomial, Polynomial.C_mul_monomial]
        rw [this, Polynomial.coeff_monomial, if_pos rfl]
      rw [hlhs, hrhs] at hp_rel
      have hge : g = Polynomial.X * h := by
        have hdiff : 2 * Polynomial.X * (Polynomial.X * h - g) = 0 := by linear_combination hp_rel
        have h2X : (2 * Polynomial.X : P1) ≠ 0 := mul_ne_zero (by norm_num) Polynomial.X_ne_zero
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2X)).symm
      have hx_dvd : (QuadExt.xEl : B0) ∣ Dbar.toFun QuadExt.xEl := by
        rw [hg, hge]
        refine ⟨⟨Polynomial.monomial k h, 0⟩, ?_⟩
        apply QuadExt.ext
        · simp [QuadExt.xEl, px, Polynomial.C_mul_monomial]
        · simp [QuadExt.xEl]
      have hDx0 : Dbar.toFun QuadExt.xEl = 0 := Dbar.eq_zero_of_dvd hx0 hx_dvd
      rw [hDx0] at hg
      have hg0 : g = 0 := by
        have := congrArg (fun a : B0 => a.p.coeff k) hg
        simpa using this.symm
      have hh0 : h = 0 := (mul_eq_zero.mp (hge.symm.trans hg0)).resolve_left Polynomial.X_ne_zero
      have hDz0 : Dbar.toFun QuadExt.zEl = 0 := by rw [hh, hh0]; apply QuadExt.ext <;> simp
      rcases hne with h | h | h <;> exact h (by assumption)
    · -- M = 2 * k + 1 ≥ 1
      have hzdvd : (QuadExt.zEl : B0) ∣ Dbar.toFun QuadExt.xEl := by
        rw [hDx]; dsimp [homPartZ]; rw [if_pos (by omega)]
        have h0m : ((0 : ℤ) + M).toNat = 2 * k + 1 := by omega
        rw [h0m]; dsimp [homPart]; rw [if_neg (by omega)]
        refine ⟨⟨Polynomial.monomial k ((D.toFun (castR2 QuadExt.xEl)).q.coeff k), 0⟩, ?_⟩
        apply QuadExt.ext <;> simp [QuadExt.zEl, show (2 * k + 1) / 2 = k by omega]
      have hldeg_eq : Dbar.ldeg QuadExt.zEl = Dbar.ldeg QuadExt.xEl := by
        have h1 : Dbar.ldeg ((QuadExt.zEl : B0) ^ 2) = Dbar.ldeg (QuadExt.xEl ^ 2 * QuadExt.yEl) :=
          congrArg Dbar.ldeg B0_z_sq
        rw [sq, sq, Dbar.ldeg_mul hz0 hz0, Dbar.ldeg_mul (mul_ne_zero hx0 hx0) hy0,
            Dbar.ldeg_mul hx0 hx0, (Dbar.ldeg_eq_zero_iff hy0).mpr hDy0] at h1
        omega
      have hDx0 : Dbar.toFun QuadExt.xEl = 0 := Dbar.eq_zero_of_mul_dvd hx0 hz0 hldeg_eq hzdvd
      rw [hDx0, hDy0] at hrel
      have h2z : (2 * (QuadExt.zEl : B0)) * Dbar.toFun QuadExt.zEl = 0 := by linear_combination hrel
      have hDz0 : Dbar.toFun QuadExt.zEl = 0 :=
        (mul_eq_zero.mp h2z).resolve_left (mul_ne_zero (by norm_num) hz0)
      rcases hne with h | h | h <;> exact h (by assumption)
  have hM : M = -1 := by omega
  subst hM
  have hDx0 : Dbar.toFun QuadExt.xEl = 0 := by
    rw [hDx]
    change (if 0 ≤ ((0 : ℕ) : ℤ) + (-1 : ℤ) then _ else (0 : B0)) = 0
    rw [if_neg (by decide)]
  have hDy_ne : Dbar.toFun QuadExt.yEl ≠ 0 := by
    intro hDy0
    rw [hDx0, hDy0] at hrel
    have h2z : (2 * (QuadExt.zEl : B0)) * Dbar.toFun QuadExt.zEl = 0 := by linear_combination hrel
    have hDz0 : Dbar.toFun QuadExt.zEl = 0 :=
      (mul_eq_zero.mp h2z).resolve_left (mul_ne_zero (by norm_num) hz0)
    rcases hne with h | h | h <;> exact h (by assumption)
  exact ⟨rfl, hDx0, hDy_ne⟩

private lemma Dbar_map_C_eq_zero (D : LND B0) (hx : D.toFun QuadExt.xEl = 0) (f : P1) :
    D.toFun ⟨Polynomial.C f, 0⟩ = 0 := by
  induction f using Polynomial.induction_on' with
  | h_add f1 f2 h1 h2 =>
    have hadd : (⟨Polynomial.C (f1 + f2), 0⟩ : B0) = ⟨Polynomial.C f1, 0⟩ + ⟨Polynomial.C f2, 0⟩ := by
      apply QuadExt.ext <;> simp
    rw [hadd, D.map_add', h1, h2, add_zero]
  | h_monomial m r =>
    have hmon : (⟨Polynomial.C (Polynomial.monomial m r), 0⟩ : B0) =
        QuadExt.qMap Δ0 r * QuadExt.xEl ^ m := by
      rw [QuadExt.xEl_pow]
      apply QuadExt.ext
      · simp only [QuadExt.mul_p, QuadExt.qMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          mul_zero, add_zero, pc, px, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
      · simp [QuadExt.qMap]
    rw [hmon, D.map_qMap_mul, D.map_pow, hx, mul_zero, mul_zero]

private lemma D_ker_subset_Qx (D : LND R2) (hDne : ∃ a : R2, D.toFun a ≠ 0) :
    ∀ a : R2, D.toFun a = 0 → ∃ f : P1, a = ⟨Polynomial.C f, 0⟩ := by
  classical
  have hgen_ne : D.toFun QuadExt.xEl ≠ 0 ∨ D.toFun QuadExt.yEl ≠ 0 ∨ D.toFun QuadExt.zEl ≠ 0 := by
    by_contra hall
    push_neg at hall
    rcases hDne with ⟨a, ha⟩
    have hbd := deriv_deg_bound D (-10) (Or.inl hall.1) (Or.inl hall.2.1) (Or.inl hall.2.2)
    -- Better: prove directly D = 0 if D kills x, y, z
    have hC0 : ∀ f : P1, D.toFun ⟨Polynomial.C f, 0⟩ = 0 := by
      intro f
      induction f using Polynomial.induction_on' with
      | h_add f1 f2 h1 h2 =>
        have hadd : (⟨Polynomial.C (f1 + f2), 0⟩ : R2) = ⟨Polynomial.C f1, 0⟩ + ⟨Polynomial.C f2, 0⟩ := by
          apply QuadExt.ext <;> simp
        rw [hadd, D.map_add', h1, h2, add_zero]
      | h_monomial m r =>
        have hmon : (⟨Polynomial.C (Polynomial.monomial m r), 0⟩ : R2) =
            QuadExt.qMap Δ2 r * QuadExt.xEl ^ m := by
          rw [QuadExt.xEl_pow]
          apply QuadExt.ext
          · simp only [QuadExt.mul_p, QuadExt.qMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              mul_zero, add_zero, pc, px, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
          · simp [QuadExt.qMap]
        rw [hmon, D.map_qMap_mul, D.map_pow, hall.1, mul_zero, mul_zero]
    have hP0 : ∀ p : P2, D.toFun ⟨p, 0⟩ = 0 := by
      intro p
      induction p using Polynomial.induction_on' with
      | h_add p1 p2 h1 h2 =>
        have hadd : (⟨p1 + p2, 0⟩ : R2) = ⟨p1, 0⟩ + ⟨p2, 0⟩ := by apply QuadExt.ext <;> simp
        rw [hadd, D.map_add', h1, h2, add_zero]
      | h_monomial n c =>
        have hmon : (⟨Polynomial.monomial n c, 0⟩ : R2) = ⟨Polynomial.C c, 0⟩ * QuadExt.yEl ^ n := by
          rw [QuadExt.yEl_pow]; apply QuadExt.ext <;> simp [py, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hmon, D.map_mul', D.map_pow, hall.2.1, mul_zero, mul_zero, hC0, zero_mul, add_zero]
    have ha_eq : a = ⟨a.p, 0⟩ + ⟨a.q, 0⟩ * QuadExt.zEl := by apply QuadExt.ext <;> simp [QuadExt.zEl]
    rw [ha_eq, D.map_add', D.map_mul', hP0, hP0, hall.2.2] at ha
    simp at ha
  set wx : ℤ := if D.toFun QuadExt.xEl = 0 then -10 else (degW2 (D.toFun QuadExt.xEl) : ℤ)
  set wy : ℤ := if D.toFun QuadExt.yEl = 0 then -10 else (degW2 (D.toFun QuadExt.yEl) : ℤ) - 2
  set wz : ℤ := if D.toFun QuadExt.zEl = 0 then -10 else (degW2 (D.toFun QuadExt.zEl) : ℤ) - 1
  set M : ℤ := max wx (max wy wz)
  have hx_bd : D.toFun QuadExt.xEl = 0 ∨ (degW2 (D.toFun QuadExt.xEl) : ℤ) ≤ M := by
    by_cases h0 : D.toFun QuadExt.xEl = 0
    · left; exact h0
    · right; have : wx = (degW2 (D.toFun QuadExt.xEl) : ℤ) := by dsimp [wx]; rw [if_neg h0]
      dsimp [M]; omega
  have hy_bd : D.toFun QuadExt.yEl = 0 ∨ (degW2 (D.toFun QuadExt.yEl) : ℤ) ≤ 2 + M := by
    by_cases h0 : D.toFun QuadExt.yEl = 0
    · left; exact h0
    · right; have : wy = (degW2 (D.toFun QuadExt.yEl) : ℤ) - 2 := by dsimp [wy]; rw [if_neg h0]
      dsimp [M]; omega
  have hz_bd : D.toFun QuadExt.zEl = 0 ∨ (degW2 (D.toFun QuadExt.zEl) : ℤ) ≤ 1 + M := by
    by_cases h0 : D.toFun QuadExt.zEl = 0
    · left; exact h0
    · right; have : wz = (degW2 (D.toFun QuadExt.zEl) : ℤ) - 1 := by dsimp [wz]; rw [if_neg h0]
      dsimp [M]; omega
  have hbd := deriv_deg_bound D M hx_bd hy_bd hz_bd
  have hM_ge : -2 ≤ M := by
    rcases hgen_ne with hx | hy | hz
    · have : wx = (degW2 (D.toFun QuadExt.xEl) : ℤ) := by dsimp [wx]; rw [if_neg hx]
      dsimp [M]; omega
    · have : wy = (degW2 (D.toFun QuadExt.yEl) : ℤ) - 2 := by dsimp [wy]; rw [if_neg hy]
      dsimp [M]; omega
    · have : wz = (degW2 (D.toFun QuadExt.zEl) : ℤ) - 1 := by dsimp [wz]; rw [if_neg hz]
      dsimp [M]; omega
  have hDbar_ne : (makeDbar D M hbd).toFun QuadExt.xEl ≠ 0 ∨
      (makeDbar D M hbd).toFun QuadExt.yEl ≠ 0 ∨
      (makeDbar D M hbd).toFun QuadExt.zEl ≠ 0 := by
    have hx_hom : (QuadExt.xEl : B0) = homPart 0 (QuadExt.xEl : B0) := by
      apply QuadExt.ext <;> simp [homPart, QuadExt.xEl, px]
    have hy_hom : (QuadExt.yEl : B0) = homPart 2 (QuadExt.yEl : B0) := by
      apply QuadExt.ext
      · change Polynomial.X = Polynomial.monomial (2 / 2) (Polynomial.X.coeff (2 / 2))
        rw [show 2 / 2 = 1 by decide, Polynomial.coeff_X_one, ← Polynomial.C_mul_X_pow_eq_monomial]
        simp
      · simp [homPart, QuadExt.yEl]
    have hz_hom : (QuadExt.zEl : B0) = homPart 1 (QuadExt.zEl : B0) := by
      apply QuadExt.ext <;> simp [homPart, QuadExt.zEl]
    by_cases h1 : M = wx
    · left
      have hxne : D.toFun QuadExt.xEl ≠ 0 := by
        intro h0; have : wx = -10 := by dsimp [wx]; rw [if_pos h0]
        omega
      rw [Dbar_homog_shape D M hbd QuadExt.xEl 0 hx_hom]
      have hwx : wx = (degW2 (D.toFun QuadExt.xEl) : ℤ) := by dsimp [wx]; rw [if_neg hxne]
      dsimp [homPartZ]
      rw [if_pos (by omega), show ((0 : ℤ) + M).toNat = degW2 (D.toFun QuadExt.xEl) by omega]
      exact homPart_degW2_ne_zero hxne
    · by_cases h2 : M = wy
      · right; left
        have hyne : D.toFun QuadExt.yEl ≠ 0 := by
          intro h0; have : wy = -10 := by dsimp [wy]; rw [if_pos h0]
          omega
        rw [Dbar_homog_shape D M hbd QuadExt.yEl 2 hy_hom]
        have hwy : wy = (degW2 (D.toFun QuadExt.yEl) : ℤ) - 2 := by dsimp [wy]; rw [if_neg hyne]
        dsimp [homPartZ]
        rw [if_pos (by omega), show ((2 : ℤ) + M).toNat = degW2 (D.toFun QuadExt.yEl) by omega]
        exact homPart_degW2_ne_zero hyne
      · right; right
        have h3 : M = wz := by dsimp [M] at h1 h2 ⊢; omega
        have hzne : D.toFun QuadExt.zEl ≠ 0 := by
          intro h0; have : wz = -10 := by dsimp [wz]; rw [if_pos h0]
          omega
        rw [Dbar_homog_shape D M hbd QuadExt.zEl 1 hz_hom]
        have hwz : wz = (degW2 (D.toFun QuadExt.zEl) : ℤ) - 1 := by dsimp [wz]; rw [if_neg hzne]
        dsimp [homPartZ]
        rw [if_pos (by omega), show ((1 : ℤ) + M).toNat = degW2 (D.toFun QuadExt.zEl) by omega]
        exact homPart_degW2_ne_zero hzne
  obtain ⟨hM, hDx0, hDy_ne⟩ := Dbar_ne_zero_implies_M_neg_one D M hbd hDbar_ne
  set Dbar := makeDbar D M hbd
  intro a hDa
  by_cases ha0 : a = 0
  · exact ⟨0, by rw [ha0]; apply QuadExt.ext <;> simp⟩
  · have hdeg0 : degW2 a = 0 := by
      by_contra hpos
      set k := degW2 a
      have hkpos : 0 < k := Nat.pos_of_ne_zero hpos
      set top : B0 := homPart k a
      have htop_ne : top ≠ 0 := homPart_degW2_ne_zero ha0
      have htop_ker : Dbar.toFun top = 0 := by
        have htop_hom : top = homPart k top := by
          dsimp [top, homPart]; split_ifs <;> (apply QuadExt.ext <;> simp)
        rw [Dbar_homog_shape D M hbd top k htop_hom]
        have ha_split : a = castR2 top + (a - castR2 top) := by ring
        set rem : R2 := a - castR2 top
        have hrem_deg : rem = 0 ∨ degW2 rem < k := by
          by_cases hrem0 : rem = 0
          · left; exact hrem0
          · right
            have hcast_deg : degW2 (castR2 top) ≤ k := by rw [degW2_castR2]; exact degW2_homPart_le k a
            have hrem_le : degW2 rem ≤ k := by
              have h1 := degW2_add_le a (-castR2 top)
              have hneg : degW2 (-castR2 top) = degW2 (castR2 top) := by dsimp [degW2]; simp
              have hsub : rem = a + (-castR2 top) := sub_eq_add_neg _ _
              rw [hsub]; exact le_trans h1 (max_le le_rfl (by omega))
            have hrem_ne : degW2 rem ≠ k := by
              intro hEq
              have h0 : (homPart k rem : B0) = 0 := by
                dsimp [rem, castR2, top, homPart]; split_ifs <;> (apply QuadExt.ext <;> simp)
              rw [← hEq] at h0
              exact homPart_degW2_ne_zero hrem0 h0
            omega
        have hDrem0 : (homPartZ ((k : ℤ) + M) (D.toFun rem) : B0) = 0 := by
          rcases hrem_deg with hrem0 | hlt
          · rw [hrem0, D.map_zero, homPartZ_zero]
          · rcases hbd rem with h0 | hdb
            · rw [h0, homPartZ_zero]
            · exact homPart_of_le_deg (D.toFun rem) (degW2 (D.toFun rem)) le_rfl _ (by omega)
        have hDsum : D.toFun (castR2 top) = -D.toFun rem := by
          have := congrArg D.toFun ha_split
          rw [hDa, D.map_add'] at this
          exact eq_neg_of_add_eq_zero_left this.symm
        have hDneg : (homPartZ ((k : ℤ) + M) (-D.toFun rem) : B0) = 0 := by
          have hadd := homPartZ_add ((k : ℤ) + M) (D.toFun rem) (-D.toFun rem) (Δ₂ := Δ0)
          rw [add_neg_cancel, homPartZ_zero, hDrem0, zero_add] at hadd
          exact hadd.symm
        rw [hDsum, hDneg]
      have hy0 : (QuadExt.yEl : B0) ≠ 0 := fun h => Polynomial.X_ne_zero (congrArg QuadExt.p h)
      have heven_contra : ∀ (d : ℕ) (f : P1), 1 ≤ d → f ≠ 0 →
          Dbar.toFun (⟨Polynomial.C f, 0⟩ * (QuadExt.yEl : B0) ^ d) ≠ 0 := by
        intro d f hd hf
        rw [Dbar.map_mul', Dbar_map_C_eq_zero Dbar hDx0 f, zero_mul, add_zero, Dbar.map_pow]
        have hfne : (⟨Polynomial.C f, 0⟩ : B0) ≠ 0 := fun h => hf (Polynomial.C_eq_zero.mp (congrArg QuadExt.p h))
        have hdne : (d : B0) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        exact mul_ne_zero hfne (mul_ne_zero (mul_ne_zero hdne (pow_ne_zero _ hy0)) hDy_ne)
      rcases Nat.even_or_odd' k with ⟨d, hkd | hkd⟩
      · have hd1 : 1 ≤ d := by omega
        have htop_eq : top = ⟨Polynomial.C (a.p.coeff d), 0⟩ * QuadExt.yEl ^ d := by
          dsimp [top, homPart]
          rw [hkd, if_pos (by omega), show 2 * d / 2 = d by omega, QuadExt.yEl_pow]
          apply QuadExt.ext <;> simp [py, Polynomial.C_mul_X_pow_eq_monomial]
        have hfne : a.p.coeff d ≠ 0 := by
          intro h0; apply htop_ne; rw [htop_eq, h0]; apply QuadExt.ext <;> simp
        rw [htop_eq] at htop_ker
        exact heven_contra d (a.p.coeff d) hd1 hfne htop_ker
      · have htop_eq : top = ⟨Polynomial.C (a.q.coeff d), 0⟩ * QuadExt.yEl ^ d * QuadExt.zEl := by
          dsimp [top, homPart]
          rw [hkd, if_neg (by omega), show (2 * d + 1) / 2 = d by omega, QuadExt.yEl_pow]
          apply QuadExt.ext <;> simp [py, QuadExt.zEl, Polynomial.C_mul_X_pow_eq_monomial]
        have hfne : a.q.coeff d ≠ 0 := by
          intro h0; apply htop_ne; rw [htop_eq, h0]; apply QuadExt.ext <;> simp
        have hsq_ker : Dbar.toFun (top ^ 2) = 0 := by
          rw [Dbar.map_pow, htop_ker, mul_zero]
        have hsq_eq : top ^ 2 = ⟨Polynomial.C (a.q.coeff d ^ 2 * Polynomial.X ^ 2), 0⟩ *
            (QuadExt.yEl : B0) ^ (2 * d + 1) := by
          rw [htop_eq, mul_pow, mul_pow, B0_z_sq, ← pow_mul, pow_succ, QuadExt.xEl_pow]
          have h1 : (⟨Polynomial.C (a.q.coeff d), 0⟩ : B0) ^ 2 * ⟨px ^ 2, 0⟩ =
              ⟨Polynomial.C (a.q.coeff d ^ 2 * Polynomial.X ^ 2), 0⟩ := by
            rw [sq]; apply QuadExt.ext <;> simp [px, map_mul, map_pow, sq]
          calc (⟨Polynomial.C (a.q.coeff d), 0⟩ : B0) ^ 2 * (QuadExt.yEl : B0) ^ (d * 2) *
                (⟨px ^ 2, 0⟩ * QuadExt.yEl)
              = (⟨Polynomial.C (a.q.coeff d), 0⟩ ^ 2 * ⟨px ^ 2, 0⟩) *
                ((QuadExt.yEl : B0) ^ (2 * d) * QuadExt.yEl) := by
                  rw [mul_comm d 2]; ring
            _ = ⟨Polynomial.C (a.q.coeff d ^ 2 * Polynomial.X ^ 2), 0⟩ *
                ((QuadExt.yEl : B0) ^ (2 * d) * QuadExt.yEl) := by rw [h1]
        rw [hsq_eq] at hsq_ker
        have hf2ne : a.q.coeff d ^ 2 * Polynomial.X ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hfne) (pow_ne_zero 2 Polynomial.X_ne_zero)
        exact heven_contra (2 * d + 1) _ (by omega) hf2ne hsq_ker
    have hq0 : a.q = 0 := by
      by_contra hqne
      have : 2 * a.q.natDegree + 1 ≤ degW2 a := by
        dsimp [degW2]; simp only [hqne, ↓reduceIte]; exact le_max_right _ _
      omega
    have hpdeg : a.p.natDegree = 0 := by
      by_cases hp0 : a.p = 0
      · simp [hp0]
      · have : 2 * a.p.natDegree ≤ degW2 a := by
          dsimp [degW2]; simp only [hp0, ↓reduceIte]; exact le_max_left _ _
        omega
    refine ⟨a.p.coeff 0, ?_⟩
    apply QuadExt.ext
    · exact Polynomial.eq_C_of_natDegree_eq_zero hpdeg
    · exact hq0

private lemma D_map_C_P1 (D : LND R2) (f : P1) :
    D.toFun ⟨Polynomial.C f, 0⟩ = ⟨Polynomial.C (Polynomial.derivative f), 0⟩ * D.toFun QuadExt.xEl := by
  induction f using Polynomial.induction_on' with
  | h_add f1 f2 h1 h2 =>
    have hadd : (⟨Polynomial.C (f1 + f2), 0⟩ : R2) = ⟨Polynomial.C f1, 0⟩ + ⟨Polynomial.C f2, 0⟩ := by
      apply QuadExt.ext <;> simp
    have hadd' : (⟨Polynomial.C (Polynomial.derivative (f1 + f2)), 0⟩ : R2) =
        ⟨Polynomial.C (Polynomial.derivative f1), 0⟩ + ⟨Polynomial.C (Polynomial.derivative f2), 0⟩ := by
      apply QuadExt.ext <;> simp [Polynomial.derivative_add]
    rw [hadd, D.map_add', h1, h2, hadd', add_mul]
  | h_monomial m r =>
    have hmon : (⟨Polynomial.C (Polynomial.monomial m r), 0⟩ : R2) =
        QuadExt.qMap Δ2 r * QuadExt.xEl ^ m := by
      rw [QuadExt.xEl_pow]
      apply QuadExt.ext
      · simp only [QuadExt.mul_p, QuadExt.qMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          mul_zero, add_zero, pc, px, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
      · simp [QuadExt.qMap]
    rw [hmon, D.map_qMap_mul, D.map_pow, ← mul_assoc]
    congr 1
    rw [Polynomial.derivative_monomial, QuadExt.xEl_pow]
    apply QuadExt.ext
    · simp only [QuadExt.mul_p, QuadExt.qMap, QuadExt.natCast_p, QuadExt.natCast_q,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_zero, zero_mul, add_zero, pc, px]
      rw [show (m : P2) = Polynomial.C (m : P1) from (map_natCast Polynomial.C m).symm,
          ← map_pow, ← map_mul, ← map_mul]
      congr 1
      rw [show (m : P1) = Polynomial.C (m : ℚ) from (map_natCast Polynomial.C m).symm,
          ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
    · simp [QuadExt.qMap]

private lemma D_eval_poly (D : LND R2) (s : R2) (hs : D.toFun s = 1) (P : P1) :
    D.toFun (P.eval₂ (QuadExt.qMap Δ2) s) = (Polynomial.derivative P).eval₂ (QuadExt.qMap Δ2) s := by
  induction P using Polynomial.induction_on' with
  | h_add p1 p2 h1 h2 =>
    rw [Polynomial.eval₂_add, D.map_add', h1, h2, Polynomial.derivative_add, Polynomial.eval₂_add]
  | h_monomial m r =>
    rw [Polynomial.eval₂_monomial, D.map_qMap_mul, D.map_pow, hs, mul_one,
        Polynomial.derivative_monomial, Polynomial.eval₂_monomial, map_mul, map_natCast]
    ring

private noncomputable def polyIntegral (P : P1) : P1 :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial (i + 1) (P.coeff i / (i + 1 : ℚ))

private lemma derivative_polyIntegral (P : P1) : Polynomial.derivative (polyIntegral P) = P := by
  dsimp [polyIntegral]
  rw [map_sum]
  ext k
  rw [Polynomial.finset_sum_coeff]
  by_cases hk : k ≤ P.natDegree
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.coeff_monomial, if_pos rfl]
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      push_cast; field_simp [hne]
    · intro i _ hik
      rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.coeff_monomial, if_neg hik]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro i hi
      have hlt : i < P.natDegree + 1 := Finset.mem_range.mp hi
      rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.coeff_monomial, if_neg (by omega)]

private lemma xEl_inML_R2 : InML R2 QuadExt.xEl := by
  intro D
  by_contra hDx
  have hDne : ∃ a : R2, D.toFun a ≠ 0 := ⟨QuadExt.xEl, hDx⟩
  have hker_Q : ∀ a : R2, D.toFun a = 0 → ∃ r : ℚ, a = QuadExt.qMap Δ2 r := by
    intro a hDa
    obtain ⟨f, rfl⟩ := D_ker_subset_Qx D hDne a hDa
    rw [D_map_C_P1] at hDa
    have hdf0 : (⟨Polynomial.C (Polynomial.derivative f), 0⟩ : R2) = 0 :=
      (mul_eq_zero.mp hDa).resolve_right hDx
    have hdf : Polynomial.derivative f = 0 := Polynomial.C_eq_zero.mp (congrArg QuadExt.p hdf0)
    have hdeg : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hdf
    set c0 : ℚ := f.coeff 0
    refine ⟨c0, ?_⟩
    apply QuadExt.ext
    · exact congrArg Polynomial.C (Polynomial.eq_C_of_natDegree_eq_zero hdeg)
    · rfl
  have hx0 : (QuadExt.xEl : R2) ≠ 0 := fun h =>
    Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp (congrArg QuadExt.p h))
  set m := D.ldeg QuadExt.xEl
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    exact hDx ((D.ldeg_eq_zero_iff hx0).mp this)
  have hc_ne : D.toFun^[m] QuadExt.xEl ≠ 0 := D.iter_ldeg_ne_zero hx0
  have hc_ker : D.toFun (D.toFun^[m] QuadExt.xEl) = 0 := by
    rw [← Function.iterate_succ_apply' D.toFun m QuadExt.xEl]
    exact D.iter_eq_zero_of_gt_ldeg hx0 (Nat.lt_succ_self m)
  obtain ⟨q0, hq0⟩ := hker_Q _ hc_ker
  have hq0_ne : q0 ≠ 0 := fun h0 => hc_ne (by rw [hq0, h0, map_zero])
  set s : R2 := QuadExt.qMap Δ2 q0⁻¹ * D.toFun^[m - 1] QuadExt.xEl
  have hDs : D.toFun s = 1 := by
    dsimp [s]
    rw [D.map_qMap_mul, ← Function.iterate_succ_apply' D.toFun (m - 1) QuadExt.xEl,
        show (m - 1).succ = m by omega, hq0, ← map_mul, inv_mul_cancel₀ hq0_ne, map_one]
  have hsurj : ∀ a : R2, ∃ P : P1, a = P.eval₂ (QuadExt.qMap Δ2) s := by
    suffices ∀ n : ℕ, ∀ a : R2, (a = 0 ∨ D.ldeg a ≤ n) → ∃ P : P1, a = P.eval₂ (QuadExt.qMap Δ2) s by
      intro a; exact this (D.ldeg a) a (Or.inr le_rfl)
    intro n
    induction n with
    | zero =>
      intro a ha
      rcases ha with rfl | hle
      · exact ⟨0, by simp⟩
      · by_cases ha0 : a = 0
        · exact ⟨0, by simp [ha0]⟩
        · have hDa : D.toFun a = 0 := (D.ldeg_eq_zero_iff ha0).mp (by omega)
          obtain ⟨r, rfl⟩ := hker_Q a hDa
          exact ⟨Polynomial.C r, by simp⟩
    | succ n ih =>
      intro a ha
      by_cases hDa : D.toFun a = 0
      · obtain ⟨r, rfl⟩ := hker_Q a hDa
        exact ⟨Polynomial.C r, by simp⟩
      · have ha0 : a ≠ 0 := fun h0 => hDa (by rw [h0, D.map_zero])
        have hle : D.ldeg a ≤ n + 1 := ha.resolve_left ha0
        have hld : D.ldeg (D.toFun a) ≤ n := by have := D.ldeg_deriv hDa; omega
        obtain ⟨P, hP⟩ := ih (D.toFun a) (Or.inr hld)
        set Q := polyIntegral P
        have hdiff_ker : D.toFun (a - Q.eval₂ (QuadExt.qMap Δ2) s) = 0 := by
          rw [D.map_sub, D_eval_poly D s hDs Q, derivative_polyIntegral, ← hP, sub_self]
        obtain ⟨r, hr⟩ := hker_Q _ hdiff_ker
        refine ⟨Q + Polynomial.C r, ?_⟩
        rw [Polynomial.eval₂_add, Polynomial.eval₂_C]
        linear_combination hr
  let φ0 : R2 →+* P1 :=
    QuadExt.lift Δ2 Polynomial.C 0 Polynomial.X 1 (by
      simp [Δ2, QuadExt.liftP2_px, QuadExt.liftP2_py])
  have hφ0_q : ∀ r : ℚ, φ0 (QuadExt.qMap Δ2 r) = Polynomial.C r := fun r => by simp [φ0]
  have hφ0_eval : ∀ P : P1, φ0 (P.eval₂ (QuadExt.qMap Δ2) s) = P.comp (φ0 s) := by
    intro P
    induction P using Polynomial.induction_on' with
    | h_add p1 p2 h1 h2 =>
      rw [Polynomial.eval₂_add, map_add, h1, h2, Polynomial.add_comp]
    | h_monomial n r =>
      rw [Polynomial.eval₂_monomial, map_mul, map_pow, hφ0_q,
          ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp]
  obtain ⟨Px, hPx⟩ := hsurj QuadExt.xEl
  have hPx_ne : Px ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval₂_zero] at hPx; exact hx0 hPx
  have hφ0_x : φ0 QuadExt.xEl = 0 := by simp [φ0]
  have hroot : Px.comp (φ0 s) = 0 := by
    have h1 := congrArg φ0 hPx
    rw [hφ0_x, hφ0_eval] at h1
    exact h1.symm
  have hs_deg0 : (φ0 s).natDegree = 0 := by
    by_contra hne
    have hpos : 0 < (φ0 s).natDegree := Nat.pos_of_ne_zero hne
    by_cases hPx0 : Px.natDegree = 0
    · have hC : Px = Polynomial.C (Px.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hPx0
      have hc0 : Px.coeff 0 ≠ 0 := fun h => hPx_ne (by rw [hC, h, map_zero])
      rw [hC, Polynomial.C_comp] at hroot
      exact hc0 (Polynomial.C_eq_zero.mp hroot)
    · have hcomp_deg := Polynomial.natDegree_comp (p := Px) (q := φ0 s)
      rw [hroot, Polynomial.natDegree_zero] at hcomp_deg
      have hPxpos : 0 < Px.natDegree := Nat.pos_of_ne_zero hPx0
      have : 0 < Px.natDegree * (φ0 s).natDegree := Nat.mul_pos hPxpos hpos
      omega
  set r0 : ℚ := (φ0 s).coeff 0
  have hs_eq : φ0 s = Polynomial.C r0 := Polynomial.eq_C_of_natDegree_eq_zero hs_deg0
  obtain ⟨Py, hPy⟩ := hsurj QuadExt.yEl
  have hφ0_y : φ0 QuadExt.yEl = Polynomial.X := by simp [φ0]
  have hy_eq := congrArg φ0 hPy
  rw [hφ0_y, hφ0_eval, hs_eq] at hy_eq
  have hevalC : ∀ P : P1, P.comp (Polynomial.C r0) = Polynomial.C (P.eval r0) := by
    intro P
    induction P using Polynomial.induction_on' with
    | h_add p1 p2 ih1 ih2 => rw [Polynomial.add_comp, ih1, ih2, Polynomial.eval_add, map_add]
    | h_monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
  rw [hevalC Py] at hy_eq
  have hdeg := congrArg Polynomial.natDegree hy_eq
  simp at hdeg

private lemma hasNonUnitInML_R2 : HasNonUnitInML R2 := by
  refine ⟨QuadExt.xEl, ?_, ?_, xEl_inML_R2⟩
  · intro h; exact Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp (congrArg QuadExt.p h))
  · intro hu
    let ev0 : R2 →+* ℚ :=
      QuadExt.lift Δ2 (RingHom.id ℚ) 0 0 1 (by simp [Δ2, QuadExt.liftP2_px, QuadExt.liftP2_py])
    have h0 : ev0 QuadExt.xEl = 0 := by simp [ev0]
    have hu0 : IsUnit (0 : ℚ) := h0 ▸ hu.map ev0
    exact not_isUnit_zero hu0

/--
There exists two commutative rings \(R, S\), such that \(R[x]\) is isomorphic to \(S[x]\) but \(R\) is not isomorphic to \(S\).
-/
theorem exists_polynomial_ringEquiv_isEmpty_ringEquiv :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S),
    Nonempty ((Polynomial R) ≃+* (Polynomial S)) ∧ IsEmpty (R ≃+* S) := by
  refine ⟨R1, R2, inferInstance, inferInstance, ⟨polyR1EquivPolyR2⟩, ⟨fun e => ?_⟩⟩
  exact not_hasNonUnitInML_R1 (hasNonUnitInML_of_ringEquiv e.symm hasNonUnitInML_R2)
