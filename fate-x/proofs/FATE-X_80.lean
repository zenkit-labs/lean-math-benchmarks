import Mathlib

section

open CategoryTheory Abelian

variable {R : Type} [CommRing R]

instance : CategoryTheory.HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (ModuleCat R)

noncomputable def moduleDepth (N M : ModuleCat.{0} R) : ℕ∞ :=
  sSup {n : ℕ∞ | ∀ i : ℕ, i < n → Subsingleton (CategoryTheory.Abelian.Ext.{0} N M i)}

noncomputable def Ideal.depth (I : Ideal R) (M : ModuleCat.{0} R) : ℕ∞ :=
  moduleDepth (ModuleCat.of R (R ⧸ I)) M

noncomputable def IsLocalRing.depth [IsLocalRing R] (M : ModuleCat.{0} R) : ℕ∞ :=
  (IsLocalRing.maximalIdeal R).depth M

variable (R)

class IsCohenMacaulayLocalRing : Prop extends IsLocalRing R where
  depth_eq_dim : ringKrullDim R = IsLocalRing.depth (ModuleCat.of R R)

class IsCohenMacaulayRing : Prop where
  CM_localize : ∀ p : Ideal R, ∀ (_ : p.IsPrime), IsCohenMacaulayLocalRing (Localization.AtPrime p)

end

open MvPolynomial

abbrev target_ring_aux (k : Type) [Field k] :=
    (MvPolynomial (Fin 6) k) ⧸ Ideal.span ({
    X 1 * X 3 + X 2 * X 5, X 2 * X 4 + X 0 * X 5, X 0 * X 1 - X 1 * X 4 + X 2 * X 4 - X 4 * X 5,
    X 1 * X 2 + X 1 * X 3 + X 1 * X 5 + (X 5)^2, (X 2)^2 + X 2 * X 3 + X 2 * X 5 - X 3 * X 5,
    X 0 * X 2 + X 0 * X 3 + X 3 * X 4 + X 0 * X 5} : Set (MvPolynomial (Fin 6) k))

namespace FATE_X_80_Aux

open scoped Pointwise

/-! ### Part 1: Concrete Rank-4 Free Algebra `Alg4 k` over `MvPolynomial (Fin 3) k` -/

abbrev Poly3 (k : Type) [Field k] := MvPolynomial (Fin 3) k

noncomputable abbrev u3 {k : Type} [Field k] : Poly3 k := MvPolynomial.X 0
noncomputable abbrev v3 {k : Type} [Field k] : Poly3 k := MvPolynomial.X 1
noncomputable abbrev w3 {k : Type} [Field k] : Poly3 k := MvPolynomial.X 2

structure Alg4 (k : Type) [Field k] : Type where
  c0 : Poly3 k
  c1 : Poly3 k
  c2 : Poly3 k
  c3 : Poly3 k

@[ext]
private lemma Alg4.ext {k : Type} [Field k] {x y : Alg4 k}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; congr

private noncomputable def Alg4.mul {k : Type} [Field k] (x y : Alg4 k) : Alg4 k :=
  let u := u3 (k := k)
  let v := v3 (k := k)
  let w := w3 (k := k)
  { c0 := x.c0 * y.c0
          + (-u * v - u * w) * (x.c1 * y.c1)
          + (-u ^ 2) * (x.c1 * y.c2 + x.c2 * y.c1)
          + (-u * v) * (x.c2 * y.c2)
          + (u * v) * (x.c2 * y.c3 + x.c3 * y.c2)
          + (u ^ 2 + u * v) * (x.c3 * y.c3)
    c1 := x.c0 * y.c1 + x.c1 * y.c0
          + (u + v - w) * (x.c1 * y.c1)
          + (-u) * (x.c1 * y.c2 + x.c2 * y.c1)
          + u * (x.c2 * y.c2)
          + (-u) * (x.c2 * y.c3 + x.c3 * y.c2)
    c2 := x.c0 * y.c2 + x.c2 * y.c0
          + (-u) * (x.c1 * y.c1)
          + u * (x.c1 * y.c2 + x.c2 * y.c1)
          + (-u) * (x.c1 * y.c3 + x.c3 * y.c1)
          + (-u - w) * (x.c2 * y.c2)
          + w * (x.c2 * y.c3 + x.c3 * y.c2)
          + v * (x.c3 * y.c3)
    c3 := x.c0 * y.c3 + x.c3 * y.c0
          + u * (x.c1 * y.c1)
          + u * (x.c2 * y.c2)
          + (v + w) * (x.c3 * y.c3) }

noncomputable instance {k : Type} [Field k] : Zero (Alg4 k) := ⟨⟨0, 0, 0, 0⟩⟩
noncomputable instance {k : Type} [Field k] : One (Alg4 k) := ⟨⟨1, 0, 0, 0⟩⟩
noncomputable instance {k : Type} [Field k] : Add (Alg4 k) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
noncomputable instance {k : Type} [Field k] : Neg (Alg4 k) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
noncomputable instance {k : Type} [Field k] : Sub (Alg4 k) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
noncomputable instance {k : Type} [Field k] : Mul (Alg4 k) := ⟨Alg4.mul⟩

@[simp] private lemma Alg4.zero_c0 {k : Type} [Field k] : (0 : Alg4 k).c0 = 0 := rfl
@[simp] private lemma Alg4.zero_c1 {k : Type} [Field k] : (0 : Alg4 k).c1 = 0 := rfl
@[simp] private lemma Alg4.zero_c2 {k : Type} [Field k] : (0 : Alg4 k).c2 = 0 := rfl
@[simp] private lemma Alg4.zero_c3 {k : Type} [Field k] : (0 : Alg4 k).c3 = 0 := rfl
@[simp] private lemma Alg4.one_c0 {k : Type} [Field k] : (1 : Alg4 k).c0 = 1 := rfl
@[simp] private lemma Alg4.one_c1 {k : Type} [Field k] : (1 : Alg4 k).c1 = 0 := rfl
@[simp] private lemma Alg4.one_c2 {k : Type} [Field k] : (1 : Alg4 k).c2 = 0 := rfl
@[simp] private lemma Alg4.one_c3 {k : Type} [Field k] : (1 : Alg4 k).c3 = 0 := rfl
@[simp] private lemma Alg4.add_c0 {k : Type} [Field k] (x y : Alg4 k) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private lemma Alg4.add_c1 {k : Type} [Field k] (x y : Alg4 k) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] private lemma Alg4.add_c2 {k : Type} [Field k] (x y : Alg4 k) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] private lemma Alg4.add_c3 {k : Type} [Field k] (x y : Alg4 k) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] private lemma Alg4.neg_c0 {k : Type} [Field k] (x : Alg4 k) : (-x).c0 = -x.c0 := rfl
@[simp] private lemma Alg4.neg_c1 {k : Type} [Field k] (x : Alg4 k) : (-x).c1 = -x.c1 := rfl
@[simp] private lemma Alg4.neg_c2 {k : Type} [Field k] (x : Alg4 k) : (-x).c2 = -x.c2 := rfl
@[simp] private lemma Alg4.neg_c3 {k : Type} [Field k] (x : Alg4 k) : (-x).c3 = -x.c3 := rfl
@[simp] private lemma Alg4.sub_c0 {k : Type} [Field k] (x y : Alg4 k) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] private lemma Alg4.sub_c1 {k : Type} [Field k] (x y : Alg4 k) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] private lemma Alg4.sub_c2 {k : Type} [Field k] (x y : Alg4 k) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] private lemma Alg4.sub_c3 {k : Type} [Field k] (x y : Alg4 k) : (x - y).c3 = x.c3 - y.c3 := rfl
private lemma Alg4.mul_def {k : Type} [Field k] (x y : Alg4 k) : x * y = Alg4.mul x y := rfl

noncomputable instance {k : Type} [Field k] : CommRing (Alg4 k) where
  nsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2, n • x.c3⟩
  zsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2, n • x.c3⟩
  add_assoc x y z := by apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3] <;> ring
  zero_add x := by apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3, Alg4.zero_c0, Alg4.zero_c1, Alg4.zero_c2, Alg4.zero_c3] <;> ring
  add_zero x := by apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3, Alg4.zero_c0, Alg4.zero_c1, Alg4.zero_c2, Alg4.zero_c3] <;> ring
  add_comm x y := by apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3] <;> ring
  neg_add_cancel x := by apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3, Alg4.neg_c0, Alg4.neg_c1, Alg4.neg_c2, Alg4.neg_c3, Alg4.zero_c0, Alg4.zero_c1, Alg4.zero_c2, Alg4.zero_c3] <;> ring
  sub_eq_add_neg x y := by apply Alg4.ext <;> simp only [Alg4.sub_c0, Alg4.sub_c1, Alg4.sub_c2, Alg4.sub_c3, Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3, Alg4.neg_c0, Alg4.neg_c1, Alg4.neg_c2, Alg4.neg_c3] <;> ring
  mul_assoc x y z := by apply Alg4.ext <;> simp only [Alg4.mul_def, Alg4.mul] <;> ring
  one_mul x := by apply Alg4.ext <;> simp only [Alg4.mul_def, Alg4.mul, Alg4.one_c0, Alg4.one_c1, Alg4.one_c2, Alg4.one_c3] <;> ring
  mul_one x := by apply Alg4.ext <;> simp only [Alg4.mul_def, Alg4.mul, Alg4.one_c0, Alg4.one_c1, Alg4.one_c2, Alg4.one_c3] <;> ring
  mul_comm x y := by apply Alg4.ext <;> simp only [Alg4.mul_def, Alg4.mul] <;> ring
  left_distrib x y z := by apply Alg4.ext <;> simp only [Alg4.mul_def, Alg4.mul, Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3] <;> ring
  right_distrib x y z := by apply Alg4.ext <;> simp only [Alg4.mul_def, Alg4.mul, Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3] <;> ring
  zero_mul x := by apply Alg4.ext <;> simp only [Alg4.mul_def, Alg4.mul, Alg4.zero_c0, Alg4.zero_c1, Alg4.zero_c2, Alg4.zero_c3] <;> ring
  mul_zero x := by apply Alg4.ext <;> simp only [Alg4.mul_def, Alg4.mul, Alg4.zero_c0, Alg4.zero_c1, Alg4.zero_c2, Alg4.zero_c3] <;> ring
  nsmul_zero x := by apply Alg4.ext <;> simp [Alg4.zero_c0, Alg4.zero_c1, Alg4.zero_c2, Alg4.zero_c3]
  nsmul_succ n x := by apply Alg4.ext <;> simp [add_smul, add_comm]
  zsmul_zero' x := by apply Alg4.ext <;> simp [Alg4.zero_c0, Alg4.zero_c1, Alg4.zero_c2, Alg4.zero_c3]
  zsmul_succ' n x := by apply Alg4.ext <;> simp [add_smul, add_comm]
  zsmul_neg' n x := by apply Alg4.ext <;> simp [neg_smul, add_smul, add_comm] <;> ring

private noncomputable def Alg4.ofPoly {k : Type} [Field k] : Poly3 k →+* Alg4 k where
  toFun a := ⟨a, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply Alg4.ext <;> simp only [Alg4.mul_def, Alg4.mul] <;> ring
  map_zero' := rfl
  map_add' a b := by apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3] <;> ring

noncomputable instance {k : Type} [Field k] : Algebra (Poly3 k) (Alg4 k) :=
  (Alg4.ofPoly (k := k)).toAlgebra

private noncomputable def Alg4.equivFun (k : Type) [Field k] :
    Alg4 k ≃ₗ[Poly3 k] (Fin 4 → Poly3 k) where
  toFun x := ![x.c0, x.c1, x.c2, x.c3]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv x := by apply Alg4.ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by
    funext i
    simp only [Algebra.smul_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    fin_cases i
    · change (Alg4.mul ⟨a, 0, 0, 0⟩ x).c0 = a * x.c0; dsimp [Alg4.mul]; ring
    · change (Alg4.mul ⟨a, 0, 0, 0⟩ x).c1 = a * x.c1; dsimp [Alg4.mul]; ring
    · change (Alg4.mul ⟨a, 0, 0, 0⟩ x).c2 = a * x.c2; dsimp [Alg4.mul]; ring
    · change (Alg4.mul ⟨a, 0, 0, 0⟩ x).c3 = a * x.c3; dsimp [Alg4.mul]; ring

private noncomputable def Alg4.basis (k : Type) [Field k] : Basis (Fin 4) (Poly3 k) (Alg4 k) :=
  (Pi.basisFun (Poly3 k) (Fin 4)).map (Alg4.equivFun k).symm

/-! ### Part 2: Explicit `RingEquiv`: `target_ring_aux k ≃+* Alg4 k` -/

private noncomputable def I_target (k : Type) [Field k] : Ideal (MvPolynomial (Fin 6) k) :=
  Ideal.span ({
    X 1 * X 3 + X 2 * X 5, X 2 * X 4 + X 0 * X 5, X 0 * X 1 - X 1 * X 4 + X 2 * X 4 - X 4 * X 5,
    X 1 * X 2 + X 1 * X 3 + X 1 * X 5 + (X 5)^2, (X 2)^2 + X 2 * X 3 + X 2 * X 5 - X 3 * X 5,
    X 0 * X 2 + X 0 * X 3 + X 3 * X 4 + X 0 * X 5} : Set (MvPolynomial (Fin 6) k))

private abbrev TargetRing (k : Type) [Field k] : Type :=
  (MvPolynomial (Fin 6) k) ⧸ I_target k

private noncomputable def toAlg4_raw (k : Type) [Field k] : MvPolynomial (Fin 6) k →+* Alg4 k :=
  MvPolynomial.eval₂Hom
    ((Alg4.ofPoly (k := k)).comp MvPolynomial.C)
    (fun i : Fin 6 =>
      match i with
      | ⟨0, _⟩ => ⟨v3, -1, 0, 0⟩
      | ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
      | ⟨2, _⟩ => ⟨0, 0, 1, 0⟩
      | ⟨3, _⟩ => ⟨0, 0, 0, 1⟩
      | ⟨4, _⟩ => ⟨w3, 0, 0, -1⟩
      | ⟨5, _⟩ => ⟨u3, 0, 0, 0⟩)

private lemma toAlg4_raw_ker (k : Type) [Field k] :
    I_target k ≤ RingHom.ker (toAlg4_raw k) := by
  rw [I_target, Ideal.span_le]
  intro p hp
  change toAlg4_raw k p = 0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [toAlg4_raw, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X', pow_two]
    apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3,
      Alg4.sub_c0, Alg4.sub_c1, Alg4.sub_c2, Alg4.sub_c3,
      Alg4.mul_def, Alg4.mul, Alg4.zero_c0, Alg4.zero_c1, Alg4.zero_c2, Alg4.zero_c3] <;> ring

private noncomputable def toAlg4 (k : Type) [Field k] : TargetRing k →+* Alg4 k :=
  Ideal.Quotient.lift (I_target k) (toAlg4_raw k) (toAlg4_raw_ker k)

private noncomputable def poly3ToTarget (k : Type) [Field k] : Poly3 k →+* TargetRing k :=
  MvPolynomial.eval₂Hom
    ((Ideal.Quotient.mk (I_target k)).comp MvPolynomial.C)
    (fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => Ideal.Quotient.mk (I_target k) (X 5)
      | ⟨1, _⟩ => Ideal.Quotient.mk (I_target k) (X 0 + X 1)
      | ⟨2, _⟩ => Ideal.Quotient.mk (I_target k) (X 3 + X 4))

private lemma quad_rels_of_ring {T : Type} [CommRing T]
    (x0 e1 e2 e3 x4 x5 : T)
    (hf1 : e1 * e3 + e2 * x5 = 0)
    (hf2 : e2 * x4 + x0 * x5 = 0)
    (hf3 : x0 * e1 - e1 * x4 + e2 * x4 - x4 * x5 = 0)
    (hf4 : e1 * e2 + e1 * e3 + e1 * x5 + x5 ^ 2 = 0)
    (hf5 : e2 ^ 2 + e2 * e3 + e2 * x5 - e3 * x5 = 0)
    (hf6 : x0 * e2 + x0 * e3 + e3 * x4 + x0 * x5 = 0) :
    let u := x5
    let v := x0 + e1
    let w := e3 + x4
    e1 * e1 = (-u * v - u * w) + (u + v - w) * e1 + (-u) * e2 + u * e3 ∧
    e1 * e2 = (-u ^ 2) + (-u) * e1 + u * e2 ∧
    e1 * e3 = (-u) * e2 ∧
    e2 * e2 = (-u * v) + u * e1 + (-u - w) * e2 + u * e3 ∧
    e2 * e3 = (u * v) + (-u) * e1 + w * e2 ∧
    e3 * e3 = (u ^ 2 + u * v) + v * e2 + (v + w) * e3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hf1 + hf2 - hf3
  · linear_combination -hf1 + hf4
  · linear_combination hf1
  · linear_combination hf2 + hf5
  · linear_combination -hf2
  · linear_combination -hf4 - hf6

private lemma mul_compat_of_ring {T : Type} [CommRing T]
    (u v w e1 e2 e3 a0 a1 a2 a3 b0 b1 b2 b3 : T)
    (hr11 : e1 * e1 = (-u * v - u * w) + (u + v - w) * e1 + (-u) * e2 + u * e3)
    (hr12 : e1 * e2 = (-u ^ 2) + (-u) * e1 + u * e2)
    (hr13 : e1 * e3 = (-u) * e2)
    (hr22 : e2 * e2 = (-u * v) + u * e1 + (-u - w) * e2 + u * e3)
    (hr23 : e2 * e3 = (u * v) + (-u) * e1 + w * e2)
    (hr33 : e3 * e3 = (u ^ 2 + u * v) + v * e2 + (v + w) * e3) :
    (a0 * b0 + (-u * v - u * w) * (a1 * b1) + (-u ^ 2) * (a1 * b2 + a2 * b1) +
        (-u * v) * (a2 * b2) + (u * v) * (a2 * b3 + a3 * b2) + (u ^ 2 + u * v) * (a3 * b3)) +
      (a0 * b1 + a1 * b0 + (u + v - w) * (a1 * b1) + (-u) * (a1 * b2 + a2 * b1) +
        u * (a2 * b2) + (-u) * (a2 * b3 + a3 * b2)) * e1 +
      (a0 * b2 + a2 * b0 + (-u) * (a1 * b1) + u * (a1 * b2 + a2 * b1) +
        (-u) * (a1 * b3 + a3 * b1) + (-u - w) * (a2 * b2) + w * (a2 * b3 + a3 * b2) +
        v * (a3 * b3)) * e2 +
      (a0 * b3 + a3 * b0 + u * (a1 * b1) + u * (a2 * b2) + (v + w) * (a3 * b3)) * e3 =
    (a0 + a1 * e1 + a2 * e2 + a3 * e3) * (b0 + b1 * e1 + b2 * e2 + b3 * e3) := by
  linear_combination
    -(a1 * b1) * hr11
    -(a1 * b2 + a2 * b1) * hr12
    -(a1 * b3 + a3 * b1) * hr13
    -(a2 * b2) * hr22
    -(a2 * b3 + a3 * b2) * hr23
    -(a3 * b3) * hr33

private lemma mk_f1_zero (k : Type) [Field k] :
    Ideal.Quotient.mk (I_target k) (X 1) * Ideal.Quotient.mk (I_target k) (X 3) +
    Ideal.Quotient.mk (I_target k) (X 2) * Ideal.Quotient.mk (I_target k) (X 5) = 0 := by
  let q := Ideal.Quotient.mk (I_target k)
  change q (X 1) * q (X 3) + q (X 2) * q (X 5) = 0
  rw [← RingHom.map_mul q, ← RingHom.map_mul q, ← RingHom.map_add q,
      Ideal.Quotient.eq_zero_iff_mem, I_target]
  exact Ideal.subset_span (Set.mem_insert _ _)

private lemma mk_f2_zero (k : Type) [Field k] :
    Ideal.Quotient.mk (I_target k) (X 2) * Ideal.Quotient.mk (I_target k) (X 4) +
    Ideal.Quotient.mk (I_target k) (X 0) * Ideal.Quotient.mk (I_target k) (X 5) = 0 := by
  let q := Ideal.Quotient.mk (I_target k)
  change q (X 2) * q (X 4) + q (X 0) * q (X 5) = 0
  rw [← RingHom.map_mul q, ← RingHom.map_mul q, ← RingHom.map_add q,
      Ideal.Quotient.eq_zero_iff_mem, I_target]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

private lemma mk_f3_zero (k : Type) [Field k] :
    Ideal.Quotient.mk (I_target k) (X 0) * Ideal.Quotient.mk (I_target k) (X 1) -
    Ideal.Quotient.mk (I_target k) (X 1) * Ideal.Quotient.mk (I_target k) (X 4) +
    Ideal.Quotient.mk (I_target k) (X 2) * Ideal.Quotient.mk (I_target k) (X 4) -
    Ideal.Quotient.mk (I_target k) (X 4) * Ideal.Quotient.mk (I_target k) (X 5) = 0 := by
  let q := Ideal.Quotient.mk (I_target k)
  change q (X 0) * q (X 1) - q (X 1) * q (X 4) + q (X 2) * q (X 4) - q (X 4) * q (X 5) = 0
  rw [← RingHom.map_mul q, ← RingHom.map_mul q, ← RingHom.map_mul q, ← RingHom.map_mul q,
      ← RingHom.map_sub q, ← RingHom.map_add q, ← RingHom.map_sub q,
      Ideal.Quotient.eq_zero_iff_mem, I_target]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

private lemma mk_f4_zero (k : Type) [Field k] :
    Ideal.Quotient.mk (I_target k) (X 1) * Ideal.Quotient.mk (I_target k) (X 2) +
    Ideal.Quotient.mk (I_target k) (X 1) * Ideal.Quotient.mk (I_target k) (X 3) +
    Ideal.Quotient.mk (I_target k) (X 1) * Ideal.Quotient.mk (I_target k) (X 5) +
    Ideal.Quotient.mk (I_target k) (X 5) ^ 2 = 0 := by
  let q := Ideal.Quotient.mk (I_target k)
  change q (X 1) * q (X 2) + q (X 1) * q (X 3) + q (X 1) * q (X 5) + q (X 5) ^ 2 = 0
  rw [← RingHom.map_mul q, ← RingHom.map_mul q, ← RingHom.map_mul q, ← RingHom.map_pow q,
      ← RingHom.map_add q, ← RingHom.map_add q, ← RingHom.map_add q,
      Ideal.Quotient.eq_zero_iff_mem, I_target]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

private lemma mk_f5_zero (k : Type) [Field k] :
    Ideal.Quotient.mk (I_target k) (X 2) ^ 2 +
    Ideal.Quotient.mk (I_target k) (X 2) * Ideal.Quotient.mk (I_target k) (X 3) +
    Ideal.Quotient.mk (I_target k) (X 2) * Ideal.Quotient.mk (I_target k) (X 5) -
    Ideal.Quotient.mk (I_target k) (X 3) * Ideal.Quotient.mk (I_target k) (X 5) = 0 := by
  let q := Ideal.Quotient.mk (I_target k)
  change q (X 2) ^ 2 + q (X 2) * q (X 3) + q (X 2) * q (X 5) - q (X 3) * q (X 5) = 0
  rw [← RingHom.map_pow q, ← RingHom.map_mul q, ← RingHom.map_mul q, ← RingHom.map_mul q,
      ← RingHom.map_add q, ← RingHom.map_add q, ← RingHom.map_sub q,
      Ideal.Quotient.eq_zero_iff_mem, I_target]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))

private lemma mk_f6_zero (k : Type) [Field k] :
    Ideal.Quotient.mk (I_target k) (X 0) * Ideal.Quotient.mk (I_target k) (X 2) +
    Ideal.Quotient.mk (I_target k) (X 0) * Ideal.Quotient.mk (I_target k) (X 3) +
    Ideal.Quotient.mk (I_target k) (X 3) * Ideal.Quotient.mk (I_target k) (X 4) +
    Ideal.Quotient.mk (I_target k) (X 0) * Ideal.Quotient.mk (I_target k) (X 5) = 0 := by
  let q := Ideal.Quotient.mk (I_target k)
  change q (X 0) * q (X 2) + q (X 0) * q (X 3) + q (X 3) * q (X 4) + q (X 0) * q (X 5) = 0
  rw [← RingHom.map_mul q, ← RingHom.map_mul q, ← RingHom.map_mul q, ← RingHom.map_mul q,
      ← RingHom.map_add q, ← RingHom.map_add q, ← RingHom.map_add q,
      Ideal.Quotient.eq_zero_iff_mem, I_target]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))

private lemma target_quad_rels (k : Type) [Field k] :
    let q := Ideal.Quotient.mk (I_target k)
    let lift := poly3ToTarget k
    let e1 := q (X 1)
    let e2 := q (X 2)
    let e3 := q (X 3)
    let u := lift u3
    let v := lift v3
    let w := lift w3
    e1 * e1 = (-u * v - u * w) + (u + v - w) * e1 + (-u) * e2 + u * e3 ∧
    e1 * e2 = (-u ^ 2) + (-u) * e1 + u * e2 ∧
    e1 * e3 = (-u) * e2 ∧
    e2 * e2 = (-u * v) + u * e1 + (-u - w) * e2 + u * e3 ∧
    e2 * e3 = (u * v) + (-u) * e1 + w * e2 ∧
    e3 * e3 = (u ^ 2 + u * v) + v * e2 + (v + w) * e3 := by
  intro q lift e1 e2 e3 u v w
  let x0 := q (X 0)
  let x4 := q (X 4)
  let x5 := q (X 5)
  have hu : u = x5 := by
    dsimp only [u, lift, poly3ToTarget, u3, x5, q]; exact MvPolynomial.eval₂Hom_X' _ _ 0
  have hv : v = x0 + e1 := by
    dsimp only [v, lift, poly3ToTarget, v3, x0, e1, q]
    rw [MvPolynomial.eval₂Hom_X', RingHom.map_add]
  have hw : w = e3 + x4 := by
    dsimp only [w, lift, poly3ToTarget, w3, e3, x4, q]
    rw [MvPolynomial.eval₂Hom_X']
    exact RingHom.map_add _ _ _
  rw [hu, hv, hw]
  exact quad_rels_of_ring x0 e1 e2 e3 x4 x5
    (mk_f1_zero k) (mk_f2_zero k) (mk_f3_zero k) (mk_f4_zero k) (mk_f5_zero k) (mk_f6_zero k)

private noncomputable def fromAlg4 (k : Type) [Field k] : Alg4 k →+* TargetRing k where
  toFun x :=
    poly3ToTarget k x.c0 +
    poly3ToTarget k x.c1 * Ideal.Quotient.mk (I_target k) (X 1) +
    poly3ToTarget k x.c2 * Ideal.Quotient.mk (I_target k) (X 2) +
    poly3ToTarget k x.c3 * Ideal.Quotient.mk (I_target k) (X 3)
  map_one' := by
    simp only [Alg4.one_c0, Alg4.one_c1, Alg4.one_c2, Alg4.one_c3,
      RingHom.map_one, RingHom.map_zero, zero_mul, add_zero]
  map_zero' := by
    simp only [Alg4.zero_c0, Alg4.zero_c1, Alg4.zero_c2, Alg4.zero_c3,
      RingHom.map_zero, zero_mul, add_zero]
  map_add' x y := by
    simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3, RingHom.map_add]; ring
  map_mul' x y := by
    obtain ⟨hr11, hr12, hr13, hr22, hr23, hr33⟩ := target_quad_rels k
    dsimp only [Alg4.mul_def, Alg4.mul]
    simp only [RingHom.map_add, RingHom.map_sub, RingHom.map_neg, RingHom.map_mul, RingHom.map_pow]
    exact mul_compat_of_ring (poly3ToTarget k u3) (poly3ToTarget k v3) (poly3ToTarget k w3)
      (Ideal.Quotient.mk (I_target k) (X 1)) (Ideal.Quotient.mk (I_target k) (X 2))
      (Ideal.Quotient.mk (I_target k) (X 3))
      (poly3ToTarget k x.c0) (poly3ToTarget k x.c1) (poly3ToTarget k x.c2) (poly3ToTarget k x.c3)
      (poly3ToTarget k y.c0) (poly3ToTarget k y.c1) (poly3ToTarget k y.c2) (poly3ToTarget k y.c3)
      hr11 hr12 hr13 hr22 hr23 hr33

private lemma toAlg4_comp_poly3ToTarget (k : Type) [Field k] :
    (toAlg4 k).comp (poly3ToTarget k) = Alg4.ofPoly (k := k) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change toAlg4 k (poly3ToTarget k (C a)) = ⟨C a, 0, 0, 0⟩
    have hp : poly3ToTarget k (C a) = Ideal.Quotient.mk (I_target k) (C a) := by
      dsimp only [poly3ToTarget]; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    rw [hp]
    change toAlg4_raw k (C a) = ⟨C a, 0, 0, 0⟩
    dsimp only [toAlg4_raw]; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]; rfl
  · intro i
    fin_cases i
    · change toAlg4 k (poly3ToTarget k u3) = ⟨u3, 0, 0, 0⟩
      have hp : poly3ToTarget k u3 = Ideal.Quotient.mk (I_target k) (X 5) := by
        dsimp only [poly3ToTarget, u3]; exact MvPolynomial.eval₂Hom_X' _ _ 0
      rw [hp]
      change toAlg4_raw k (X 5) = ⟨u3, 0, 0, 0⟩
      dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 5
    · change toAlg4 k (poly3ToTarget k v3) = ⟨v3, 0, 0, 0⟩
      have hp : poly3ToTarget k v3 = Ideal.Quotient.mk (I_target k) (X 0 + X 1) := by
        dsimp only [poly3ToTarget, v3]; exact MvPolynomial.eval₂Hom_X' _ _ 1
      rw [hp]
      change toAlg4_raw k (X 0 + X 1) = ⟨v3, 0, 0, 0⟩
      rw [RingHom.map_add]
      have h0 : toAlg4_raw k (X 0) = ⟨v3, -1, 0, 0⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 0
      have h1 : toAlg4_raw k (X 1) = ⟨0, 1, 0, 0⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 1
      rw [h0, h1]
      apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3] <;> ring
    · change toAlg4 k (poly3ToTarget k w3) = ⟨w3, 0, 0, 0⟩
      have hp : poly3ToTarget k w3 = Ideal.Quotient.mk (I_target k) (X 3 + X 4) := by
        dsimp only [poly3ToTarget, w3]; exact MvPolynomial.eval₂Hom_X' _ _ 2
      rw [hp]
      change toAlg4_raw k (X 3 + X 4) = ⟨w3, 0, 0, 0⟩
      rw [RingHom.map_add]
      have h3 : toAlg4_raw k (X 3) = ⟨0, 0, 0, 1⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 3
      have h4 : toAlg4_raw k (X 4) = ⟨w3, 0, 0, -1⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 4
      rw [h3, h4]
      apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3] <;> ring

private lemma fromAlg4_comp_toAlg4 (k : Type) [Field k] :
    (fromAlg4 k).comp (toAlg4 k) = RingHom.id (TargetRing k) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change fromAlg4 k (toAlg4 k (Ideal.Quotient.mk (I_target k) (C a))) =
      Ideal.Quotient.mk (I_target k) (C a)
    have h1 : toAlg4 k (Ideal.Quotient.mk (I_target k) (C a)) = ⟨C a, 0, 0, 0⟩ := by
      change toAlg4_raw k (C a) = ⟨C a, 0, 0, 0⟩
      dsimp only [toAlg4_raw]; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]; rfl
    rw [h1]
    change poly3ToTarget k (C a) + poly3ToTarget k 0 * _ + poly3ToTarget k 0 * _ +
      poly3ToTarget k 0 * _ = _
    simp only [RingHom.map_zero, zero_mul, add_zero]
    dsimp only [poly3ToTarget]; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  · intro i
    change fromAlg4 k (toAlg4 k (Ideal.Quotient.mk (I_target k) (X i))) =
      Ideal.Quotient.mk (I_target k) (X i)
    have hlift : toAlg4 k (Ideal.Quotient.mk (I_target k) (X i)) = toAlg4_raw k (X i) := rfl
    rw [hlift]
    fin_cases i
    · change fromAlg4 k (toAlg4_raw k (X 0)) = Ideal.Quotient.mk (I_target k) (X 0)
      have h0 : toAlg4_raw k (X 0) = ⟨v3, -1, 0, 0⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 0
      rw [h0]
      change poly3ToTarget k v3 + poly3ToTarget k (-1) * Ideal.Quotient.mk (I_target k) (X 1) +
        poly3ToTarget k 0 * _ + poly3ToTarget k 0 * _ = _
      simp only [RingHom.map_neg, RingHom.map_one, RingHom.map_zero, zero_mul, add_zero]
      have hv : poly3ToTarget k v3 = Ideal.Quotient.mk (I_target k) (X 0 + X 1) := by
        dsimp [poly3ToTarget, v3]; exact MvPolynomial.eval₂Hom_X' _ _ 1
      rw [hv, RingHom.map_add]; ring
    · change fromAlg4 k (toAlg4_raw k (X 1)) = Ideal.Quotient.mk (I_target k) (X 1)
      have h1 : toAlg4_raw k (X 1) = ⟨0, 1, 0, 0⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 1
      rw [h1]
      change poly3ToTarget k 0 + poly3ToTarget k 1 * Ideal.Quotient.mk (I_target k) (X 1) +
        poly3ToTarget k 0 * _ + poly3ToTarget k 0 * _ = _
      simp only [RingHom.map_zero, RingHom.map_one]; ring
    · change fromAlg4 k (toAlg4_raw k (X 2)) = Ideal.Quotient.mk (I_target k) (X 2)
      have h2 : toAlg4_raw k (X 2) = ⟨0, 0, 1, 0⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 2
      rw [h2]
      change poly3ToTarget k 0 + poly3ToTarget k 0 * _ +
        poly3ToTarget k 1 * Ideal.Quotient.mk (I_target k) (X 2) + poly3ToTarget k 0 * _ = _
      simp only [RingHom.map_zero, RingHom.map_one]; ring
    · change fromAlg4 k (toAlg4_raw k (X 3)) = Ideal.Quotient.mk (I_target k) (X 3)
      have h3 : toAlg4_raw k (X 3) = ⟨0, 0, 0, 1⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 3
      rw [h3]
      change poly3ToTarget k 0 + poly3ToTarget k 0 * _ + poly3ToTarget k 0 * _ +
        poly3ToTarget k 1 * Ideal.Quotient.mk (I_target k) (X 3) = _
      simp only [RingHom.map_zero, RingHom.map_one]; ring
    · change fromAlg4 k (toAlg4_raw k (X 4)) = Ideal.Quotient.mk (I_target k) (X 4)
      have h4 : toAlg4_raw k (X 4) = ⟨w3, 0, 0, -1⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 4
      rw [h4]
      change poly3ToTarget k w3 + poly3ToTarget k 0 * _ + poly3ToTarget k 0 * _ +
        poly3ToTarget k (-1) * Ideal.Quotient.mk (I_target k) (X 3) = _
      simp only [RingHom.map_neg, RingHom.map_one, RingHom.map_zero, zero_mul, add_zero]
      have hw : poly3ToTarget k w3 = Ideal.Quotient.mk (I_target k) (X 3 + X 4) := by
        dsimp [poly3ToTarget, w3]; exact MvPolynomial.eval₂Hom_X' _ _ 2
      rw [hw, RingHom.map_add]; ring
    · change fromAlg4 k (toAlg4_raw k (X 5)) = Ideal.Quotient.mk (I_target k) (X 5)
      have h5 : toAlg4_raw k (X 5) = ⟨u3, 0, 0, 0⟩ := by
        dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 5
      rw [h5]
      change poly3ToTarget k u3 + poly3ToTarget k 0 * _ + poly3ToTarget k 0 * _ +
        poly3ToTarget k 0 * _ = _
      simp only [RingHom.map_zero, zero_mul, add_zero]
      dsimp [poly3ToTarget, u3]; exact MvPolynomial.eval₂Hom_X' _ _ 0

private lemma toAlg4_comp_fromAlg4 (k : Type) [Field k] :
    (toAlg4 k).comp (fromAlg4 k) = RingHom.id (Alg4 k) := by
  have hcomp_poly := toAlg4_comp_poly3ToTarget k
  apply RingHom.ext; intro x
  change toAlg4 k (poly3ToTarget k x.c0 +
      poly3ToTarget k x.c1 * Ideal.Quotient.mk (I_target k) (X 1) +
      poly3ToTarget k x.c2 * Ideal.Quotient.mk (I_target k) (X 2) +
      poly3ToTarget k x.c3 * Ideal.Quotient.mk (I_target k) (X 3)) = x
  rw [RingHom.map_add, RingHom.map_add, RingHom.map_add,
      RingHom.map_mul, RingHom.map_mul, RingHom.map_mul]
  have h0 : toAlg4 k (poly3ToTarget k x.c0) = ⟨x.c0, 0, 0, 0⟩ :=
    RingHom.congr_fun hcomp_poly x.c0
  have h1 : toAlg4 k (poly3ToTarget k x.c1) = ⟨x.c1, 0, 0, 0⟩ :=
    RingHom.congr_fun hcomp_poly x.c1
  have h2 : toAlg4 k (poly3ToTarget k x.c2) = ⟨x.c2, 0, 0, 0⟩ :=
    RingHom.congr_fun hcomp_poly x.c2
  have h3 : toAlg4 k (poly3ToTarget k x.c3) = ⟨x.c3, 0, 0, 0⟩ :=
    RingHom.congr_fun hcomp_poly x.c3
  have he1 : toAlg4 k (Ideal.Quotient.mk (I_target k) (X 1)) = ⟨0, 1, 0, 0⟩ := by
    change toAlg4_raw k (X 1) = ⟨0, 1, 0, 0⟩
    dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 1
  have he2 : toAlg4 k (Ideal.Quotient.mk (I_target k) (X 2)) = ⟨0, 0, 1, 0⟩ := by
    change toAlg4_raw k (X 2) = ⟨0, 0, 1, 0⟩
    dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 2
  have he3 : toAlg4 k (Ideal.Quotient.mk (I_target k) (X 3)) = ⟨0, 0, 0, 1⟩ := by
    change toAlg4_raw k (X 3) = ⟨0, 0, 0, 1⟩
    dsimp only [toAlg4_raw]; exact MvPolynomial.eval₂Hom_X' _ _ 3
  rw [h0, h1, h2, h3, he1, he2, he3]
  apply Alg4.ext <;> simp only [Alg4.add_c0, Alg4.add_c1, Alg4.add_c2, Alg4.add_c3,
    Alg4.mul_def, Alg4.mul] <;> ring

private noncomputable def targetEquivAlg4 (k : Type) [Field k] : TargetRing k ≃+* Alg4 k :=
  RingEquiv.ofHomInv (toAlg4 k) (fromAlg4 k) (fromAlg4_comp_toAlg4 k) (toAlg4_comp_fromAlg4 k)

/-! ### Part 3: `ringKrullDim (MvPolynomial (Fin n) k) = n` -/

private lemma trdeg_strict_mono_of_surj {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (hf : Function.Surjective f) (hker : RingHom.ker f.toRingHom ≠ ⊥) :
    Algebra.trdeg k B + 1 ≤ Algebra.trdeg k A := by
  classical
  obtain ⟨a, ha_ker, ha_ne⟩ : ∃ a : A, f a = 0 ∧ a ≠ 0 := by
    by_contra h
    push_neg at h
    apply hker
    ext x
    simp only [RingHom.mem_ker, Ideal.mem_bot, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact ⟨fun hx => by_contra fun hne => hne (h x hx), fun hx => by rw [hx, map_zero]⟩
  obtain ⟨s, x, hx⟩ := exists_isTranscendenceBasis' k B
  have hs_indep : AlgebraicIndependent k x := hx.1
  have hcard_s : Cardinal.mk s = Algebra.trdeg k B := hx.cardinalMk_eq_trdeg
  have hlift : ∀ j : s, ∃ y : A, f y = x j := fun j => hf (x j)
  choose lift hlift_eq using hlift
  let g : Option s → A := Option.elim' a lift
  have hcomp_eval : ∀ r : MvPolynomial (Option s) k,
      MvPolynomial.aeval g r =
        Polynomial.aeval a ((MvPolynomial.optionEquivLeft k s r).map (MvPolynomial.aeval lift).toRingHom) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]
      simp [AlgHom.toRingHom_eq_coe]
    | add p1 p2 ih1 ih2 =>
      simp only [map_add, Polynomial.map_add, ih1, ih2]
    | mul_X p1 i ih =>
      simp only [map_mul, Polynomial.map_mul, ih]
      cases i with
      | none =>
        simp [g, optionEquivLeft_X_none]
      | some j =>
        simp [g, optionEquivLeft_X_some]
  have hg_indep : AlgebraicIndependent k g := by
    rw [algebraicIndependent_iff]
    intro p hp
    let q : Polynomial (MvPolynomial s k) := MvPolynomial.optionEquivLeft k s p
    have hq_eval : Polynomial.aeval a (q.map (MvPolynomial.aeval lift).toRingHom) = 0 := by
      rw [← hcomp_eval p, hp]
    suffices hq0 : q = 0 by
      exact (MvPolynomial.optionEquivLeft k s).injective (by simpa [q] using hq0)
    by_contra hq_ne
    have hex : ∀ d : ℕ, ∀ r : Polynomial (MvPolynomial s k), r.natDegree = d → r ≠ 0 →
        Polynomial.aeval a (r.map (MvPolynomial.aeval lift).toRingHom) = 0 →
        ∃ q' : Polynomial (MvPolynomial s k), q'.coeff 0 ≠ 0 ∧
          Polynomial.aeval a (q'.map (MvPolynomial.aeval lift).toRingHom) = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro r hr_deg hr_ne hr_eval
        by_cases hc0 : r.coeff 0 = 0
        · obtain ⟨r1, hr1⟩ := Polynomial.X_dvd_iff.mpr hc0
          have hr1_ne : r1 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hr1; exact hr_ne hr1
          have hdeg : r1.natDegree < d := by
            rw [← hr_deg, hr1, Polynomial.natDegree_X_mul hr1_ne]; omega
          have hr1_eval : Polynomial.aeval a (r1.map (MvPolynomial.aeval lift).toRingHom) = 0 := by
            rw [hr1, Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X] at hr_eval
            exact (mul_eq_zero.mp hr_eval).resolve_left ha_ne
          exact ih r1.natDegree hdeg r1 rfl hr1_ne hr1_eval
        · exact ⟨r, hc0, hr_eval⟩
    obtain ⟨q', hq'0, hq'_eval⟩ := hex q.natDegree q rfl hq_ne hq_eval
    have hf0 : f (Polynomial.aeval a (q'.map (MvPolynomial.aeval lift).toRingHom)) = 0 := by
      rw [hq'_eval, map_zero]
    have hf_eval : f (Polynomial.aeval a (q'.map (MvPolynomial.aeval lift).toRingHom)) =
        MvPolynomial.aeval x (q'.coeff 0) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← AlgHom.coe_toRingHom,
          Polynomial.hom_eval₂, AlgHom.coe_toRingHom, ha_ker, Polynomial.eval₂_at_zero]
      have hcomp : f.comp (MvPolynomial.aeval lift) = MvPolynomial.aeval x := by
        ext j; simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hlift_eq]
      exact AlgHom.congr_fun hcomp (q'.coeff 0)
    rw [hf_eval] at hf0
    exact hq'0 (algebraicIndependent_iff.mp hs_indep (q'.coeff 0) hf0)
  have hle := hg_indep.cardinalMk_le_trdeg
  simp only [Cardinal.mk_option, hcard_s] at hle
  exact hle

private lemma ringKrullDim_mvPoly_eq (k : Type) [Field k] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) k) = n := by
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    suffices ∀ (m : ℕ) (p : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) k))),
        p.length = m → (m : Cardinal) + Algebra.trdeg k (MvPolynomial (Fin n) k ⧸ p.last.asIdeal) ≤ n by
      have h := this l.length l rfl
      have hn : (l.length : Cardinal) ≤ n := le_trans (le_add_right le_rfl) h
      have hn' : l.length ≤ n := by exact_mod_cast hn
      exact_mod_cast hn'
    intro m
    induction m with
    | zero =>
      intro p _
      simp only [Nat.cast_zero, zero_add]
      have h1 := trdeg_le_of_surjective
        (Ideal.Quotient.mkₐ k p.last.asIdeal) Ideal.Quotient.mk_surjective
      have h2 : Algebra.trdeg k (MvPolynomial (Fin n) k) = n := by
        rw [MvPolynomial.trdeg_of_isDomain]
        simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
      exact h1.trans h2.le
    | succ m ih =>
      intro p hp
      let p' : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) k)) := p.eraseLast
      have hp'_len : p'.length = m := by simp [p', hp]
      have hih := ih p' hp'_len
      have hlt : p'.last.asIdeal < p.last.asIdeal := by
        have hstep := p.step ⟨m, by omega⟩
        have h1 : p'.last = p ⟨m, by omega⟩ := by
          dsimp [p', RelSeries.last, RelSeries.eraseLast]; congr 1; ext; simp [hp]
        have h2 : p.last = p ⟨m + 1, by omega⟩ := by
          dsimp [RelSeries.last]; congr 1; ext; simp [hp]
        rw [h1, h2]; exact hstep
      let f : (MvPolynomial (Fin n) k ⧸ p'.last.asIdeal) →ₐ[k]
          (MvPolynomial (Fin n) k ⧸ p.last.asIdeal) :=
        Ideal.Quotient.liftₐ p'.last.asIdeal (Ideal.Quotient.mkₐ k p.last.asIdeal)
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hlt.le ha))
      have hf_surj : Function.Surjective f := fun y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk _ a, rfl⟩
      have hker : RingHom.ker f.toRingHom ≠ ⊥ := by
        obtain ⟨x, hx_mem, hx_not⟩ := SetLike.exists_of_lt hlt
        intro hbot
        have h0 : f (Ideal.Quotient.mk _ x) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem
        have hmem : Ideal.Quotient.mk p'.last.asIdeal x ∈ RingHom.ker f.toRingHom := h0
        rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
        exact hx_not hmem
      have hstep := trdeg_strict_mono_of_surj f hf_surj hker
      calc ((m + 1 : ℕ) : Cardinal) + Algebra.trdeg k (MvPolynomial (Fin n) k ⧸ p.last.asIdeal)
          = (m : Cardinal) + (Algebra.trdeg k (MvPolynomial (Fin n) k ⧸ p.last.asIdeal) + 1) := by
            push_cast; ring
        _ ≤ (m : Cardinal) + Algebra.trdeg k (MvPolynomial (Fin n) k ⧸ p'.last.asIdeal) :=
            add_le_add_left hstep _
        _ ≤ n := hih
  · have h := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := k) (Fin n)
    rw [ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact h

/-! ### Part 4: Depth via Regular Sequences (in `ModuleCat R`, no change of rings!) -/

open CategoryTheory Abelian

private lemma mul_r_smul_ext {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (r : R)
    (hM : ∀ m : M, r • m = 0) {n : ℕ} (α : Ext.{0} M N n) :
    α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R N r))) (add_zero n) = 0 := by
  have hnat : (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R M r))).comp α (zero_add n) =
      α.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R N r))) (add_zero n) := by
    letI := HasDerivedCategory.standard (ModuleCat.{0} R)
    apply Ext.homEquiv.injective
    simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
    let η : 𝟭 (ModuleCat.{0} R) ⟶ 𝟭 (ModuleCat.{0} R) :=
      { app := fun X => ModuleCat.ofHom (LinearMap.lsmul R X r)
        naturality := fun X Y f => by ext x; simp }
    let ηK : 𝟭 (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ 𝟭 (CochainComplex (ModuleCat.{0} R) ℤ) :=
      { app := fun K => { f := fun i => η.app (K.X i), comm' := fun i j _ => (η.naturality _).symm }
        naturality := fun K L f => by
          apply HomologicalComplex.hom_ext
          intro i
          exact η.naturality (f.f i) }
    let ηD : 𝟭 (DerivedCategory (ModuleCat.{0} R)) ⟶ 𝟭 (DerivedCategory (ModuleCat.{0} R)) :=
      Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
        DerivedCategory.Q DerivedCategory.Q (𝟭 _) (𝟭 _)
        (CategoryTheory.whiskerRight ηK DerivedCategory.Q)
    have hηD_app : ∀ K : CochainComplex (ModuleCat.{0} R) ℤ,
        ηD.app (DerivedCategory.Q.obj K) = DerivedCategory.Q.map (ηK.app K) := fun K => by
      simp [ηD]
    have hη_single : ∀ X : ModuleCat.{0} R,
        (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (η.app X) =
        ηD.app ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj X) := by
      intro X
      change DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (η.app X)) =
        ηD.app (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj X))
      rw [hηD_app]
      congr 1
      apply HomologicalComplex.hom_ext
      intro i
      by_cases hi : i = 0
      · subst hi
        change ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (η.app X)).f 0 =
          η.app (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj X).X 0)
        rw [HomologicalComplex.single_map_f_self]
        dsimp only [Functor.id_obj]
        have hnat0 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom ≫ η.app X =
            η.app (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj X).X 0) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom :=
          η.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom
        rw [← Category.assoc, hnat0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X i hi).eq_of_src _ _
    have hη_shift : ∀ (X : ModuleCat.{0} R) (m : ℤ),
        ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).map (η.app X))⟦m⟧' =
        ηD.app (((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj X)⟦m⟧) := by
      intro X m
      rw [hη_single]
      let K : CochainComplex (ModuleCat.{0} R) ℤ :=
        (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj X
      change (ηD.app (DerivedCategory.Q.obj K))⟦m⟧' = ηD.app ((DerivedCategory.Q.obj K)⟦m⟧)
      have hshift_eq : (ηK.app K)⟦m⟧' = ηK.app (K⟦m⟧) := by
        apply HomologicalComplex.hom_ext; intro i; rfl
      rw [← cancel_epi ((DerivedCategory.Q.commShiftIso m).hom.app K)]
      calc (DerivedCategory.Q.commShiftIso m).hom.app K ≫ (ηD.app (DerivedCategory.Q.obj K))⟦m⟧'
          = (DerivedCategory.Q.commShiftIso m).hom.app K ≫ (DerivedCategory.Q.map (ηK.app K))⟦m⟧' := by
            rw [hηD_app K]
        _ = DerivedCategory.Q.map ((ηK.app K)⟦m⟧') ≫ (DerivedCategory.Q.commShiftIso m).hom.app K :=
            ((DerivedCategory.Q.commShiftIso m).hom.naturality (ηK.app K)).symm
        _ = DerivedCategory.Q.map (ηK.app (K⟦m⟧)) ≫ (DerivedCategory.Q.commShiftIso m).hom.app K := by
            rw [hshift_eq]
        _ = ηD.app (DerivedCategory.Q.obj (K⟦m⟧)) ≫ (DerivedCategory.Q.commShiftIso m).hom.app K := by
            rw [← hηD_app (K⟦m⟧)]
        _ = (DerivedCategory.Q.commShiftIso m).hom.app K ≫ ηD.app ((DerivedCategory.Q.obj K)⟦m⟧) :=
            (ηD.naturality ((DerivedCategory.Q.commShiftIso m).hom.app K)).symm
    change (DerivedCategory.singleFunctor _ 0).map (η.app M) ≫ α.hom =
        α.hom ≫ ((DerivedCategory.singleFunctor _ 0).map (η.app N))⟦(n : ℤ)⟧'
    rw [hη_single M, hη_shift N (n : ℤ)]
    exact (ηD.naturality α.hom).symm
  rw [← hnat]
  have h0 : ModuleCat.ofHom (LinearMap.lsmul R M r) = 0 := by
    ext m; exact hM m
  rw [h0, Ext.mk₀_zero, Ext.zero_comp]

private lemma depth_of_linearEquiv {R : Type} [CommRing R] (I : Ideal R)
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) :
    I.depth (ModuleCat.of R M₁) = I.depth (ModuleCat.of R M₂) := by
  let N : ModuleCat.{0} R := ModuleCat.of R (R ⧸ I)
  let iso : ModuleCat.of R M₁ ≅ ModuleCat.of R M₂ := e.toModuleIso
  have hsub : ∀ i : ℕ,
      Subsingleton (Ext.{0} N (ModuleCat.of R M₁) i) ↔
      Subsingleton (Ext.{0} N (ModuleCat.of R M₂) i) := by
    intro i
    let eExt : Ext.{0} N (ModuleCat.of R M₁) i ≃ Ext.{0} N (ModuleCat.of R M₂) i :=
      { toFun := fun α => α.comp (Ext.mk₀ iso.hom) (add_zero i)
        invFun := fun β => β.comp (Ext.mk₀ iso.inv) (add_zero i)
        left_inv := fun α => by
          dsimp
          rw [Ext.comp_assoc α (Ext.mk₀ iso.hom) (Ext.mk₀ iso.inv) (add_zero i) (zero_add 0) (add_zero i),
              Ext.mk₀_comp_mk₀, iso.hom_inv_id, Ext.comp_mk₀_id]
        right_inv := fun β => by
          dsimp
          rw [Ext.comp_assoc β (Ext.mk₀ iso.inv) (Ext.mk₀ iso.hom) (add_zero i) (zero_add 0) (add_zero i),
              Ext.mk₀_comp_mk₀, iso.inv_hom_id, Ext.comp_mk₀_id] }
    exact eExt.subsingleton_congr
  unfold Ideal.depth moduleDepth
  congr 1; ext n
  exact forall₂_congr fun i _ => hsub i

private lemma depth_eq_depth_quotSMulTop_add_one {R : Type} [CommRing R] (I : Ideal R)
    (M : ModuleCat.{0} R) (r : R) (hrI : r ∈ I) (hreg : IsSMulRegular M r) :
    I.depth M = I.depth (ModuleCat.of R (QuotSMulTop r M)) + 1 := by
  let N : ModuleCat.{0} R := ModuleCat.of R (R ⧸ I)
  let Q : ModuleCat.{0} R := ModuleCat.of R (QuotSMulTop r M)
  have hrN : ∀ x : N, r • x = 0 := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (r * a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right a I hrI)
  let f : M ⟶ M := ModuleCat.ofHom (LinearMap.lsmul R M r)
  let g : M ⟶ Q := ModuleCat.ofHom (Submodule.mkQ (r • (⊤ : Submodule R M)))
  have hfg : f ≫ g = 0 := by
    ext m
    change Submodule.Quotient.mk (r • m) = (0 : QuotSMulTop r M)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul m r (⊤ : Submodule R M) Submodule.mem_top
  let S : ShortComplex (ModuleCat.{0} R) := ShortComplex.mk f g hfg
  have hS : S.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      ext m
      simp only [S, f, g, LinearMap.mem_range, LinearMap.mem_ker, ModuleCat.hom_ofHom,
        LinearMap.lsmul_apply]
      constructor
      · rintro ⟨x, rfl⟩
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul x r (⊤ : Submodule R M) Submodule.mem_top
      · intro hm
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
        obtain ⟨x, _, hx⟩ := (Submodule.mem_smul_pointwise_iff_exists m r (⊤ : Submodule R M)).mp hm
        exact ⟨x, hx⟩
    · rw [ModuleCat.mono_iff_injective]
      exact hreg
    · rw [ModuleCat.epi_iff_surjective]
      exact Submodule.Quotient.mk_surjective _
  have hExt0 : Subsingleton (Ext.{0} N M 0) := by
    refine ⟨fun α β => ?_⟩
    apply Ext.homEquiv₀.injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro x
    apply hreg
    have h1 : r • (Ext.homEquiv₀ α).hom x = (Ext.homEquiv₀ α).hom (r • x) :=
      (map_smul (Ext.homEquiv₀ α).hom r x).symm
    have h2 : r • (Ext.homEquiv₀ β).hom x = (Ext.homEquiv₀ β).hom (r • x) :=
      (map_smul (Ext.homEquiv₀ β).hom r x).symm
    dsimp only
    rw [h1, h2, hrN x, map_zero, map_zero]
  have hstep : ∀ k : ℕ,
      (∀ i : ℕ, i < k + 1 → Subsingleton (Ext.{0} N M i)) ↔
      (∀ i : ℕ, i < k → Subsingleton (Ext.{0} N Q i)) := by
    intro k
    constructor
    · intro h i hi
      have hsub1 : Subsingleton (Ext.{0} N M i) := h i (by omega)
      have hsub2 : Subsingleton (Ext.{0} N M (i + 1)) := h (i + 1) (by omega)
      refine ⟨fun α β => ?_⟩
      have hdiff0 : (α - β).comp hS.extClass rfl = 0 := Subsingleton.elim _ _
      obtain ⟨γ, hγ⟩ := Ext.covariant_sequence_exact₃ hS (X := N) (α - β) rfl hdiff0
      have hγ0 : γ = 0 := Subsingleton.elim _ _
      rw [hγ0, Ext.zero_comp] at hγ
      exact sub_eq_zero.mp hγ.symm
    · intro h i hi
      cases i with
      | zero => exact hExt0
      | succ j =>
        have hsubQ : Subsingleton (Ext.{0} N Q j) := h j (by omega)
        refine ⟨fun α β => ?_⟩
        have hf0 : (α - β).comp (Ext.mk₀ S.f) (add_zero (j + 1)) = 0 :=
          mul_r_smul_ext r hrN (α - β)
        obtain ⟨γ, hγ⟩ := Ext.covariant_sequence_exact₁ hS (X := N) (α - β) hf0 (n₀ := j) rfl
        have hγ0 : γ = 0 := Subsingleton.elim _ _
        rw [hγ0, Ext.zero_comp] at hγ
        exact sub_eq_zero.mp hγ.symm
  have hmem_iff : ∀ n : ℕ∞,
      (∀ i : ℕ, (i : ℕ∞) < n + 1 → Subsingleton (Ext.{0} N M i)) ↔
      (∀ i : ℕ, (i : ℕ∞) < n → Subsingleton (Ext.{0} N Q i)) := by
    intro n
    cases n with
    | top =>
      simp only [top_add, ENat.coe_lt_top, true_implies]
      constructor
      · intro h i
        exact (hstep (i + 1)).mp (fun j _ => h j) i (by omega)
      · intro h i
        exact (hstep i).mpr (fun j _ => h j) i (by omega)
    | coe k =>
      have hcast : (k : ℕ∞) + 1 = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      rw [hcast]
      simpa only [Nat.cast_lt] using hstep k
  let S_Q : Set ℕ∞ := {n : ℕ∞ | ∀ i : ℕ, (i : ℕ∞) < n → Subsingleton (Ext.{0} N Q i)}
  let S_M : Set ℕ∞ := {n : ℕ∞ | ∀ i : ℕ, (i : ℕ∞) < n → Subsingleton (Ext.{0} N M i)}
  change sSup S_M = sSup S_Q + 1
  apply le_antisymm
  · refine sSup_le fun m hm => ?_
    cases m with
    | top =>
      have htop : (⊤ : ℕ∞) ∈ S_Q := (hmem_iff ⊤).mp (by simpa [S_M, top_add] using hm)
      have hle : (⊤ : ℕ∞) ≤ sSup S_Q := le_sSup htop
      rw [top_le_iff.mp hle, top_add]
    | coe k =>
      cases k with
      | zero => exact zero_le _
      | succ k =>
        have hk : (k : ℕ∞) ∈ S_Q := (hmem_iff k).mp (by
          intro i hi
          have hi' : (i : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by simpa [Nat.cast_add, Nat.cast_one] using hi
          exact hm i hi')
        have hle : (k : ℕ∞) ≤ sSup S_Q := le_sSup hk
        calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
          _ ≤ sSup S_Q + 1 := add_le_add_right hle 1
  · have hsup : ∀ a ∈ S_Q, a + 1 ≤ sSup S_M := fun a ha => le_sSup ((hmem_iff a).mpr ha)
    cases hsq : sSup S_Q with
    | top =>
      have htop_M : ∀ i : ℕ, Subsingleton (Ext.{0} N M i) := by
        intro i
        have hj : ((i : ℕ) : ℕ∞) ∈ S_Q := by
          intro j hj
          have : ∃ a ∈ S_Q, (j : ℕ∞) < a := by
            apply Classical.byContradiction; intro h; push_neg at h
            have hle := sSup_le h; rw [hsq] at hle
            exact absurd (top_le_iff.mp hle) (ENat.coe_ne_top j)
          obtain ⟨a, ha, hja⟩ := this
          exact ha j hja
        exact ((hmem_iff i).mpr hj) i (by exact_mod_cast Nat.lt_succ_self i)
      have htop_mem : (⊤ : ℕ∞) ∈ S_M := fun i _ => htop_M i
      rw [top_add]
      exact le_sSup htop_mem
    | coe k =>
      have hk_mem : (k : ℕ∞) ∈ S_Q := by
        intro j hj
        have : ∃ a ∈ S_Q, (j : ℕ∞) < a := by
          apply Classical.byContradiction; intro h; push_neg at h
          have hle := sSup_le h; rw [hsq] at hle
          exact not_le_of_gt hj hle
        obtain ⟨a, ha, hja⟩ := this
        exact ha j hja
      exact hsup k hk_mem

private lemma depth_eq_depth_quot_ofList_add_length_aux {R : Type} [CommRing R] (I : Ideal R)
    (rs : List R) :
    ∀ (M : Type) [AddCommGroup M] [Module R M],
      RingTheory.Sequence.IsWeaklyRegular M rs → (∀ r ∈ rs, r ∈ I) →
      I.depth (ModuleCat.of R M) =
        I.depth (ModuleCat.of R (M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M)))) + rs.length := by
  induction rs with
  | nil =>
    intro M _ _ _ _
    have hnil : Ideal.ofList ([] : List R) • (⊤ : Submodule R M) = ⊥ := by
      rw [Ideal.ofList_nil, Submodule.bot_smul]
    rw [List.length_nil, Nat.cast_zero, add_zero]
    exact depth_of_linearEquiv I (Submodule.quotEquivOfEqBot _ hnil).symm
  | cons r rs' ih =>
    intro M _ _ hreg' hmem'
    have hrI : r ∈ I := hmem' r List.mem_cons_self
    have hrs'I : ∀ x ∈ rs', x ∈ I := fun x hx => hmem' x (List.mem_cons_of_mem r hx)
    have hreg_r : IsSMulRegular M r := by
      have h0 := hreg'.regular_mod_prev 0 (by simp)
      simp only [List.take_zero, Ideal.ofList_nil, Submodule.bot_smul, List.getElem_cons_zero] at h0
      intro x y hxy
      dsimp only at hxy
      have hq : (fun z : M ⧸ (Ideal.ofList ([] : List R) • (⊤ : Submodule R M)) => r • z)
          (Submodule.Quotient.mk x) =
          (fun z : M ⧸ (Ideal.ofList ([] : List R) • (⊤ : Submodule R M)) => r • z)
          (Submodule.Quotient.mk y) := by
        change Submodule.Quotient.mk (r • x) = Submodule.Quotient.mk (r • y)
        rw [hxy]
      have hq' := h0 hq
      rw [Submodule.Quotient.eq, Ideal.ofList_nil, Submodule.bot_smul, Submodule.mem_bot] at hq'
      exact sub_eq_zero.mp hq'
    have hreg_tail : RingTheory.Sequence.IsWeaklyRegular (QuotSMulTop r M) rs' := by
      rw [RingTheory.Sequence.isWeaklyRegular_iff]
      intro i hi
      have h1 := hreg'.regular_mod_prev (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simp only [List.take_succ_cons, List.getElem_cons_succ] at h1
      let e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r (rs'.take i)
      intro x y hxy
      dsimp only at hxy
      apply e.symm.injective
      apply h1
      dsimp only
      rw [← map_smul, ← map_smul, hxy]
    rw [depth_eq_depth_quotSMulTop_add_one I (ModuleCat.of R M) r hrI hreg_r]
    rw [ih (QuotSMulTop r M) hreg_tail hrs'I]
    rw [depth_of_linearEquiv I (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs').symm]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma depth_eq_depth_quot_ofList_add_length {R : Type} [CommRing R] (I : Ideal R)
    (rs : List R) (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) (hmem : ∀ r ∈ rs, r ∈ I) :
    I.depth (ModuleCat.of R R) =
      I.depth (ModuleCat.of R (R ⧸ (Ideal.ofList rs • (⊤ : Submodule R R)))) + rs.length :=
  depth_eq_depth_quot_ofList_add_length_aux I rs R hreg hmem

private lemma depth_zero_of_zeroDim_quot {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (J : Ideal R) (hJ_le : J ≤ IsLocalRing.maximalIdeal R)
    (huniq : ∀ p : Ideal R, p.IsPrime → J ≤ p → p = IsLocalRing.maximalIdeal R) :
    IsLocalRing.depth (ModuleCat.of R (R ⧸ (J • (⊤ : Submodule R R)))) = 0 := by
  classical
  let m := IsLocalRing.maximalIdeal R
  have hrad : J.radical = m := by
    rw [Ideal.radical_eq_sInf]
    apply le_antisymm
    · exact sInf_le ⟨hJ_le, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
    · refine le_sInf fun p ⟨hJp, hp⟩ => ?_
      rw [huniq p hp hJp]
  have hm_fg : m.FG := IsNoetherian.noetherian m
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (by rw [hrad]) hm_fg
  have hex : ∃ k : ℕ, m ^ k ≤ J := ⟨N, hN⟩
  let k := Nat.find hex
  have hk_le : m ^ k ≤ J := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hnp
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hnp
    rw [hk0, pow_zero] at hk_le
    have h1 : (1 : R) ∈ m := hJ_le (hk_le (by simp))
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  have hprev : ¬ m ^ (k - 1) ≤ J := Nat.find_min hex (by omega)
  obtain ⟨z, hz_mem, hz_not⟩ : ∃ z ∈ m ^ (k - 1), z ∉ J := SetLike.not_le_iff_exists.mp hprev
  have hz_ann : ∀ r ∈ m, r * z ∈ J := by
    intro r hr
    apply hk_le
    rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    exact Ideal.mul_mem_mul hr hz_mem
  have hJsmul : (J • (⊤ : Submodule R R)) = J := by
    rw [smul_eq_mul, Ideal.mul_top]
  let φ0 : R →ₗ[R] (R ⧸ (J • (⊤ : Submodule R R))) :=
    (Submodule.mkQ (J • (⊤ : Submodule R R))).comp (LinearMap.lsmul R R z)
  have hker : m ≤ LinearMap.ker φ0 := by
    intro r hr
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (z * r) = 0
    rw [Submodule.Quotient.mk_eq_zero, hJsmul, mul_comm]
    exact hz_ann r hr
  let φ : (R ⧸ m) →ₗ[R] (R ⧸ (J • (⊤ : Submodule R R))) := Submodule.liftQ m φ0 hker
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 : φ (Ideal.Quotient.mk m 1) = 0 := by rw [h0]; rfl
    change Submodule.Quotient.mk (z * 1) = 0 at h1
    rw [mul_one, Submodule.Quotient.mk_eq_zero, hJsmul] at h1
    exact hz_not h1
  have hnot_sub : ¬ Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ m))
      (ModuleCat.of R (R ⧸ (J • (⊤ : Submodule R R)))) 0) := by
    intro hsub
    have hEq : Ext.mk₀ (ModuleCat.ofHom φ) = Ext.mk₀ (0 : ModuleCat.of R (R ⧸ m) ⟶ _) :=
      Subsingleton.elim _ _
    have hEq' := (Ext.mk₀_bijective _ _).1 hEq
    apply hφ_ne
    apply LinearMap.ext; intro y
    exact congr_arg (fun f : ModuleCat.of R (R ⧸ m) ⟶ _ => f y) hEq'
  rw [IsLocalRing.depth, Ideal.depth, moduleDepth]
  apply le_antisymm _ (zero_le _)
  refine sSup_le fun n hn => ?_
  apply Classical.byContradiction; intro hle
  have hpos : (0 : ℕ∞) < n := pos_iff_ne_zero.mpr (fun h0 => hle (h0 ▸ le_rfl))
  exact hnot_sub (hn 0 hpos)

/-! ### Part 5: Explicit Regular Sequences in `MvPolynomial (Fin 3) k` for Heights 0, 1, 2, 3 -/

private noncomputable def mvPolySuccEquiv (n : ℕ) (K : Type) [Field K] :
    MvPolynomial (Fin (n + 1)) K ≃+* MvPolynomial (Fin n) (Polynomial K) :=
  let ι0 : Polynomial K →+* MvPolynomial (Fin (n + 1)) K :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  let fwd : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) (Polynomial K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
      (Fin.cases (MvPolynomial.C Polynomial.X) (fun i => MvPolynomial.X i))
  let bwd : MvPolynomial (Fin n) (Polynomial K) →+* MvPolynomial (Fin (n + 1)) K :=
    MvPolynomial.eval₂Hom ι0 (fun i => MvPolynomial.X i.succ)
  RingEquiv.ofHomInv fwd bwd
    (by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [fwd, bwd, ι0]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [fwd, bwd, ι0]
        · simp [fwd, bwd])
    (by
      apply MvPolynomial.ringHom_ext
      · intro q
        simp only [RingHom.comp_apply, RingHom.id_apply, bwd, MvPolynomial.eval₂Hom_C]
        induction q using Polynomial.induction_on' with
        | add q1 q2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
        | monomial d c =>
          simp only [ι0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
            map_mul, map_pow, fwd, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
            RingHom.comp_apply, Fin.cases_zero, ← Polynomial.C_mul_X_pow_eq_monomial]
          simp [fwd, bwd, ι0]
      · intro i; simp [fwd, bwd])

private lemma lift_regSeq_of_surj {R S : Type} [CommRing R] [CommRing S] [IsDomain R]
    (ψ : R →+* S) (hψ_surj : Function.Surjective ψ) {f : R} (hf_ne : f ≠ 0)
    (hψ_ker : RingHom.ker ψ = Ideal.span {f})
    (ys : List S) (hys_reg : RingTheory.Sequence.IsWeaklyRegular S ys)
    (p : Ideal R) (hker_le : RingHom.ker ψ ≤ p) (hys_eq : Ideal.ofList ys = p.map ψ) :
    ∃ rs : List R, rs.length = ys.length + 1 ∧
      RingTheory.Sequence.IsWeaklyRegular R rs ∧ Ideal.ofList rs = p := by
  have hlift : ∀ y : S, ∃ x : R, ψ x = y := fun y => hψ_surj y
  choose lift hlift_eq using hlift
  let xs' : List R := ys.map lift
  refine ⟨f :: xs', by simp [xs'], ?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_iff]
    intro i hi
    cases i with
    | zero =>
      simp only [List.take_zero, Ideal.ofList_nil, Submodule.bot_smul, List.getElem_cons_zero]
      intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      change Submodule.Quotient.mk (f • a) = Submodule.Quotient.mk (f • b) at hab
      rw [Submodule.Quotient.eq, Ideal.ofList_nil, Submodule.bot_smul, Submodule.mem_bot] at hab ⊢
      have hmul : f * (a - b) = 0 := by simpa [smul_eq_mul, mul_sub] using hab
      exact (mul_eq_zero.mp hmul).resolve_left hf_ne
    | succ j =>
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      have hj : j < ys.length := by simpa [xs'] using Nat.lt_of_succ_lt_succ hi
      have hjx : j < xs'.length := by simpa [xs'] using hj
      have hys_j := hys_reg.regular_mod_prev j hj
      have hmap_xs : (xs'.take j).map ψ = ys.take j := by
        simp [xs', ← List.map_take, List.map_map, Function.comp_def, hlift_eq]
      intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      change Submodule.Quotient.mk (xs'[j] • a) = Submodule.Quotient.mk (xs'[j] • b) at hab
      rw [Submodule.Quotient.eq] at hab ⊢
      change xs'[j] * a - xs'[j] * b ∈ Ideal.ofList (f :: xs'.take j) • (⊤ : Ideal R) at hab
      change a - b ∈ Ideal.ofList (f :: xs'.take j) • (⊤ : Ideal R)
      rw [smul_eq_mul, Ideal.mul_top] at hab ⊢
      have hmem_iff : ∀ z : R, z ∈ Ideal.ofList (f :: xs'.take j) ↔ ψ z ∈ Ideal.ofList (ys.take j) := by
        intro z
        rw [Ideal.ofList_cons, ← hψ_ker]
        constructor
        · intro hz
          rw [Submodule.mem_sup] at hz
          obtain ⟨z1, hz1, z2, hz2, rfl⟩ := hz
          rw [map_add, RingHom.mem_ker.mp hz1, zero_add, ← hmap_xs, ← Ideal.map_ofList]
          exact Ideal.mem_map_of_mem ψ hz2
        · intro hψz
          rw [← hmap_xs, ← Ideal.map_ofList] at hψz
          have hz_mem : z ∈ ((Ideal.ofList (xs'.take j)).map ψ).comap ψ := hψz
          rw [Ideal.comap_map_of_surjective ψ hψ_surj] at hz_mem
          rwa [sup_comm]
      rw [hmem_iff] at hab ⊢
      let Ij : Submodule S S := Ideal.ofList (ys.take j) • (⊤ : Submodule S S)
      have hq : ys[j] • Submodule.Quotient.mk (p := Ij) (ψ a) =
          ys[j] • Submodule.Quotient.mk (p := Ij) (ψ b) := by
        change Submodule.Quotient.mk (p := Ij) (ys[j] • ψ a) =
            Submodule.Quotient.mk (p := Ij) (ys[j] • ψ b)
        rw [Submodule.Quotient.eq]
        change ys[j] * ψ a - ys[j] * ψ b ∈ Ideal.ofList (ys.take j) • (⊤ : Ideal S)
        rw [smul_eq_mul, Ideal.mul_top]
        have hget : ψ xs'[j] = ys[j] := by simp [xs', hlift_eq]
        simpa [map_sub, map_mul, hget] using hab
      have hq' := hys_j hq
      rw [Submodule.Quotient.eq] at hq'
      change ψ a - ψ b ∈ Ideal.ofList (ys.take j) • (⊤ : Ideal S) at hq'
      rw [smul_eq_mul, Ideal.mul_top] at hq'
      simpa [map_sub] using hq'
  · rw [Ideal.ofList_cons, ← hψ_ker]
    have hmap_all : Ideal.map ψ (Ideal.ofList xs') = p.map ψ := by
      rw [Ideal.map_ofList, ← hys_eq]
      congr 1
      simp [xs', List.map_map, Function.comp_def, hlift_eq]
    have h1 : ((Ideal.ofList xs').map ψ).comap ψ = Ideal.ofList xs' ⊔ RingHom.ker ψ :=
      Ideal.comap_map_of_surjective ψ hψ_surj (Ideal.ofList xs')
    rw [sup_comm, ← h1, hmap_all, Ideal.comap_map_of_surjective ψ hψ_surj p]
    exact sup_eq_left.mpr hker_le

private lemma exists_regSeq_maximal_mvPoly :
    ∀ (n : ℕ) (K : Type) [Field K] (p : Ideal (MvPolynomial (Fin n) K)) [p.IsMaximal],
      ∃ rs : List (MvPolynomial (Fin n) K),
        rs.length = n ∧ RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) K) rs ∧
        Ideal.ofList rs = p := by
  intro n
  induction n with
  | zero =>
    intro K _ p hp
    refine ⟨[], rfl, ⟨fun i hi => by simp at hi⟩, ?_⟩
    rw [Ideal.ofList_nil]
    let e := MvPolynomial.isEmptyRingEquiv K (Fin 0)
    symm
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    by_contra hne
    have hu : IsUnit (e a) := isUnit_iff_ne_zero.mpr (fun h0 => hne (e.injective (by simpa using h0)))
    have ha_u : IsUnit a := by
      have : IsUnit (e.symm (e a)) := hu.map e.symm.toRingHom
      simpa using this
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p ha ha_u)
  | succ n ih =>
    intro K _ p hp
    let ι0 : Polynomial K →+* MvPolynomial (Fin (n + 1)) K :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    have hι0_inj : Function.Injective ι0 := by
      let π0 : MvPolynomial (Fin (n + 1)) K →+* Polynomial K :=
        MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun _ => 0))
      have hcomp : π0.comp ι0 = RingHom.id _ := by
        apply Polynomial.ringHom_ext
        · intro c; simp [π0, ι0]
        · simp [π0, ι0]
      exact Function.HasLeftInverse.injective ⟨π0, fun q => RingHom.congr_fun hcomp q⟩
    let p0 : Ideal (Polynomial K) := p.comap ι0
    have hp0_prime : p0.IsPrime := Ideal.IsPrime.comap ι0
    have hp0_ne_bot : p0 ≠ ⊥ := by
      have hint := MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing (R := K) p
        (Ideal.Quotient.mk p (MvPolynomial.X 0))
      obtain ⟨q, hq_monic, hq_eval⟩ := hint
      intro hbot
      have hq_mem : q ∈ p0 := by
        rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        have hcomp : (Ideal.Quotient.mk p).comp ι0 =
            Polynomial.eval₂RingHom ((Ideal.Quotient.mk p).comp MvPolynomial.C)
              (Ideal.Quotient.mk p (MvPolynomial.X 0)) := by
          apply Polynomial.ringHom_ext
          · intro c; simp [ι0]
          · simp [ι0]
        change ((Ideal.Quotient.mk p).comp ι0) q = 0
        rw [hcomp]
        exact hq_eval
      rw [hbot, Ideal.mem_bot] at hq_mem
      exact hq_monic.ne_zero hq_mem
    obtain ⟨f0, hf0_eq⟩ := IsPrincipalIdealRing.principal p0
    have hf0_ne : f0 ≠ 0 := by
      intro h0; subst h0
      have : p0 = ⊥ := by rw [hf0_eq]; exact Ideal.span_singleton_eq_bot.mpr rfl
      exact hp0_ne_bot this
    haveI hp0_max : p0.IsMaximal := hp0_prime.isMaximal hp0_ne_bot
    let K' := Polynomial K ⧸ p0
    letI : Field K' := Ideal.Quotient.field p0
    let f : MvPolynomial (Fin (n + 1)) K := ι0 f0
    have hf_ne : f ≠ 0 := fun h0 => hf0_ne (hι0_inj (by simpa [f] using h0))
    have hf_mem : f ∈ p := by
      have : f0 ∈ p0 := by rw [hf0_eq]; exact Ideal.subset_span rfl
      exact this
    let e1 := mvPolySuccEquiv n K
    let ψ : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) K' :=
      (MvPolynomial.map (Ideal.Quotient.mk p0)).comp e1.toRingHom
    have hψ_surj : Function.Surjective ψ :=
      (MvPolynomial.map_surjective (Ideal.Quotient.mk p0) Ideal.Quotient.mk_surjective).comp
        e1.surjective
    have he1_f : e1 f = MvPolynomial.C f0 := by
      change e1 (ι0 f0) = MvPolynomial.C f0
      have hcomp : e1.toRingHom.comp ι0 = MvPolynomial.C := by
        apply Polynomial.ringHom_ext
        · intro c; simp [e1, mvPolySuccEquiv, ι0]
        · simp [e1, mvPolySuccEquiv, ι0]
      exact RingHom.congr_fun hcomp f0
    have hψ_ker : RingHom.ker ψ = Ideal.span {f} := by
      ext g
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      change MvPolynomial.map (Ideal.Quotient.mk p0) (e1 g) = 0 ↔ f ∣ g
      constructor
      · intro hg
        have hcoeff : ∀ d : Fin n →₀ ℕ, f0 ∣ MvPolynomial.coeff d (e1 g) := by
          intro d
          have hc := congr_arg (MvPolynomial.coeff d) hg
          rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem,
              hf0_eq] at hc
          exact Ideal.mem_span_singleton.mp hc
        choose q hq using hcoeff
        let qPoly : MvPolynomial (Fin n) (Polynomial K) :=
          ∑ d ∈ (e1 g).support, MvPolynomial.monomial d (q d)
        refine ⟨e1.symm qPoly, ?_⟩
        apply e1.injective
        rw [map_mul, he1_f, RingEquiv.apply_symm_apply]
        refine MvPolynomial.ext _ _ fun d => ?_
        rw [MvPolynomial.coeff_C_mul]
        simp only [qPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hd : d ∈ (e1 g).support
        · rw [Finset.sum_eq_single d]
          · simp [hq d]
          · intro e _ hed; simp [hed]
          · intro hn; exact absurd hd hn
        · rw [Finset.sum_eq_zero, mul_zero]
          · exact MvPolynomial.not_mem_support_iff.mp hd
          · intro e he; simp [show e ≠ d from fun h => hd (h ▸ he)]
      · rintro ⟨a, rfl⟩
        rw [map_mul, he1_f, map_mul, MvPolynomial.map_C]
        have : Ideal.Quotient.mk p0 f0 = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hf0_eq]; exact Ideal.subset_span rfl)
        rw [this, map_zero, zero_mul]
    have hker_le : RingHom.ker ψ ≤ p := by
      rw [hψ_ker, Ideal.span_singleton_le_iff_mem]; exact hf_mem
    let p' : Ideal (MvPolynomial (Fin n) K') := p.map ψ
    haveI hp'_max : p'.IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => ?_, fun J y hle hy hyJ => ?_⟩
      · have hmem : (1 : MvPolynomial (Fin (n + 1)) K) ∈ p'.comap ψ := by
          change ψ 1 ∈ p'; rw [map_one]; exact h1
        have hcm : p'.comap ψ = p ⊔ RingHom.ker ψ := Ideal.comap_map_of_surjective ψ hψ_surj p
        rw [hcm, sup_eq_left.mpr hker_le] at hmem
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hmem isUnit_one)
      · obtain ⟨x, rfl⟩ := hψ_surj y
        have hx : x ∉ p := fun hxp => hy (Ideal.mem_map_of_mem ψ hxp)
        have htop : p ⊔ Ideal.span {x} = ⊤ := by
          apply Classical.byContradiction; intro hne
          have heq : p = p ⊔ Ideal.span {x} := hp.eq_of_le hne le_sup_left
          exact hx (heq.symm ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
        have h1mem : (1 : MvPolynomial (Fin (n + 1)) K) ∈ p ⊔ Ideal.span {x} := htop ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at h1mem
        obtain ⟨a, ha, b, hb, hab⟩ := h1mem
        rw [Ideal.mem_span_singleton] at hb
        obtain ⟨c, rfl⟩ := hb
        have hψ1 : ψ a + ψ x * ψ c = 1 := by
          have := congr_arg ψ hab; simpa [map_add, map_mul] using this
        rw [← hψ1]
        exact Ideal.add_mem J (hle (Ideal.mem_map_of_mem ψ ha)) (Ideal.mul_mem_right _ _ hyJ)
    obtain ⟨ys, hys_len, hys_reg, hys_eq⟩ := ih K' p'
    obtain ⟨rs, hrs_len, hrs_reg, hrs_eq⟩ :=
      lift_regSeq_of_surj ψ hψ_surj hf_ne hψ_ker ys hys_reg p hker_le hys_eq
    exact ⟨rs, by omega, hrs_reg, hrs_eq⟩

private lemma exists_mem_of_multiset_prod_mem {A : Type} [CommRing A] {p : Ideal A} [hp : p.IsPrime]
    {s : Multiset A} (hs : s.prod ∈ p) : ∃ g ∈ s, g ∈ p := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso; exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hs isUnit_one)
  | cons a t ih =>
    rw [Multiset.prod_cons] at hs
    rcases hp.mem_or_mem hs with ha | ht
    · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
    · obtain ⟨g, hg_in, hg_mem⟩ := ih ht
      exact ⟨g, Multiset.mem_cons_of_mem hg_in, hg_mem⟩

private lemma primeHeight_span_irreducible_eq_one {A : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {f : A} (hf : Irreducible f)
    [hp : (Ideal.span ({f} : Set A)).IsPrime] :
    (Ideal.span ({f} : Set A)).primeHeight = 1 := by
  haveI hbot : (⊥ : Ideal A).IsPrime := Ideal.bot_prime
  apply le_antisymm
  · change Order.height (⟨Ideal.span {f}, hp⟩ : PrimeSpectrum A) ≤ 1
    rw [Order.height_le_iff']
    intro l hlast
    by_contra hgt
    have hlen : 2 ≤ l.length := by
      have : ¬ l.length ≤ 1 := by exact_mod_cast hgt
      omega
    have hlt01 : (l ⟨0, by omega⟩).asIdeal < (l ⟨1, by omega⟩).asIdeal :=
      l.strictMono (by simp [Fin.lt_def])
    have hlt12 : (l ⟨1, by omega⟩).asIdeal < (l ⟨2, by omega⟩).asIdeal :=
      l.strictMono (by simp [Fin.lt_def])
    have hle2 : (l ⟨2, by omega⟩).asIdeal ≤ Ideal.span {f} := by
      have h2last : l ⟨2, by omega⟩ ≤ l.last := l.monotone (by simp [Fin.le_def]; omega)
      exact h2last.trans (by rw [hlast])
    have h1_ne_bot : (l ⟨1, by omega⟩).asIdeal ≠ ⊥ := ne_bot_of_gt hlt01
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1_ne_bot
    obtain ⟨g, hg_irr, hg_mem⟩ : ∃ g : A, Irreducible g ∧ g ∈ (l ⟨1, by omega⟩).asIdeal := by
      obtain ⟨s, hs_irr, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha_ne
      obtain ⟨u, hu⟩ := hs_assoc
      have hprod_mem : s.prod ∈ (l ⟨1, by omega⟩).asIdeal := by
        have : s.prod = a * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
        rw [this]; exact Ideal.mul_mem_right _ _ ha_mem
      haveI := (l ⟨1, by omega⟩).isPrime
      obtain ⟨g, hg_in, hg_mem⟩ := exists_mem_of_multiset_prod_mem hprod_mem
      exact ⟨g, (hs_irr g hg_in).irreducible, hg_mem⟩
    have hg_span : g ∈ Ideal.span ({f} : Set A) := hle2 (hlt12.le hg_mem)
    rw [Ideal.mem_span_singleton] at hg_span
    obtain ⟨c, rfl⟩ := hg_span
    rcases hg_irr.isUnit_or_isUnit rfl with hf_u | hc_u
    · exact hf.not_isUnit hf_u
    · have hf_in_l1 : f ∈ (l ⟨1, by omega⟩).asIdeal := by
        obtain ⟨uc, rfl⟩ := hc_u
        have : f = f * uc * ↑uc⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
        rw [this]; exact Ideal.mul_mem_right _ _ hg_mem
      have hf_le_l1 : Ideal.span {f} ≤ (l ⟨1, by omega⟩).asIdeal := by
        rw [Ideal.span_singleton_le_iff_mem]; exact hf_in_l1
      exact not_le_of_gt (lt_of_lt_of_le hlt12 hle2) hf_le_l1
  · have hlt : (⊥ : Ideal A) < Ideal.span {f} := by
      rw [bot_lt_iff_ne_bot]
      intro hbot0
      have : f ∈ (⊥ : Ideal A) := hbot0 ▸ Ideal.subset_span rfl
      exact hf.ne_zero (Ideal.mem_bot.mp this)
    have hbot0 : (⊥ : Ideal A).primeHeight = 0 := by
      rw [Ideal.primeHeight_eq_zero_iff]
      exact ⟨⟨hbot, bot_le⟩, fun _ _ _ => bot_le⟩
    have := Ideal.primeHeight_add_one_le_of_lt (I := (⊥ : Ideal A)) (J := Ideal.span {f}) hlt
    rw [hbot0, zero_add] at this
    exact this

private lemma exists_regSeq_zeroDim_poly3 (k : Type) [Field k] (p : Ideal (Poly3 k)) [p.IsPrime] :
    ∃ rs : List (Poly3 k),
      (rs.length : ℕ∞) = p.primeHeight ∧
      RingTheory.Sequence.IsWeaklyRegular (Poly3 k) rs ∧
      (∀ r ∈ rs, r ∈ p) ∧
      (∀ q : Ideal (Poly3 k), q.IsPrime → Ideal.ofList rs ≤ q → q ≤ p → q = p) := by
  classical
  haveI hbot_prime : (⊥ : Ideal (Poly3 k)).IsPrime := Ideal.bot_prime
  have hbot_ht : (⊥ : Ideal (Poly3 k)).primeHeight = 0 := by
    rw [Ideal.primeHeight_eq_zero_iff]
    exact ⟨⟨hbot_prime, bot_le⟩, fun _ _ _ => bot_le⟩
  have hdim3 : ringKrullDim (Poly3 k) = (3 : ℕ) := ringKrullDim_mvPoly_eq k 3
  haveI : FiniteRingKrullDim (Poly3 k) := finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨by rw [hdim3]; exact WithBot.coe_ne_bot,
     by rw [hdim3]; intro h; exact ENat.coe_ne_top 3 (WithBot.coe_injective h)⟩
  have hle3 : (p.primeHeight : WithBot ℕ∞) ≤ (3 : ℕ) := by
    rw [← hdim3]
    exact Ideal.primeHeight_le_ringKrullDim
  have hle3' : p.primeHeight ≤ (3 : ℕ) := WithBot.coe_le_coe.mp hle3
  have hne_top : p.primeHeight ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top 3) hle3'
  lift p.primeHeight to ℕ using hne_top with d hd
  have hd_le : d ≤ 3 := by
    have : (d : ℕ∞) ≤ (3 : ℕ) := hd.symm ▸ hle3'
    exact_mod_cast this
  interval_cases d
  · have hp_bot : p = ⊥ := by
      have h0 : p.primeHeight = 0 := hd.symm
      rw [Ideal.primeHeight_eq_zero_iff] at h0
      exact le_antisymm (h0.2 ⟨hbot_prime, bot_le⟩ bot_le) bot_le
    refine ⟨[], by simp [← hd], ⟨fun i hi => by simp at hi⟩, by simp, ?_⟩
    intro q _ _ hqp
    exact le_antisymm hqp (hp_bot ▸ bot_le)
  · have hp_ne : p ≠ ⊥ := by
      intro hbot0
      have h0 : p.primeHeight = 0 := by subst hbot0; exact hbot_ht
      rw [← hd] at h0; exact absurd h0 (by simp)
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_ne
    refine ⟨[f], by simp [← hd], ?_, by simp [hf_mem], ?_⟩
    · rw [RingTheory.Sequence.isWeaklyRegular_iff]
      intro i hi
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp only [List.take_zero, Ideal.ofList_nil, Submodule.bot_smul, List.getElem_cons_zero]
      intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      change Submodule.Quotient.mk (f • a) = Submodule.Quotient.mk (f • b) at hab
      rw [Submodule.Quotient.eq, Ideal.ofList_nil, Submodule.bot_smul, Submodule.mem_bot] at hab ⊢
      have hmul : f * (a - b) = 0 := by simpa [smul_eq_mul, mul_sub] using hab
      exact (mul_eq_zero.mp hmul).resolve_left hf_ne
    · intro q hq hfq hqp
      apply Classical.byContradiction; intro hne
      have hlt : q < p := lt_of_le_of_ne hqp hne
      have hq_ne : q ≠ ⊥ := by
        intro hbot0
        have : f ∈ (⊥ : Ideal (Poly3 k)) :=
          hbot0 ▸ hfq (Ideal.subset_span (by simp))
        exact hf_ne (Ideal.mem_bot.mp this)
      have h1 : (1 : ℕ∞) ≤ q.primeHeight := by
        have := Ideal.primeHeight_add_one_le_of_lt (I := (⊥ : Ideal (Poly3 k))) (J := q)
          (bot_lt_iff_ne_bot.mpr hq_ne)
        rw [hbot_ht, zero_add] at this
        exact this
      have h2 := Ideal.primeHeight_add_one_le_of_lt hlt
      rw [← hd] at h2
      have hcontra : (2 : ℕ∞) ≤ 1 := le_trans (add_le_add_right h1 1) h2
      exact absurd hcontra (by norm_num)
  · have hp_ne : p ≠ ⊥ := by
      intro hbot0
      have h0 : p.primeHeight = 0 := by subst hbot0; exact hbot_ht
      rw [← hd] at h0; exact absurd h0 (by simp)
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_ne
    obtain ⟨s, hs_irr, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha_ne
    obtain ⟨u, hu⟩ := hs_assoc
    have hprod_mem : s.prod ∈ p := by
      have : s.prod = a * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [this]; exact Ideal.mul_mem_right _ _ ha_mem
    obtain ⟨f, hf_in, hf_mem⟩ := exists_mem_of_multiset_prod_mem hprod_mem
    have hf_irr : Irreducible f := (hs_irr f hf_in).irreducible
    haveI hf_prime : (Ideal.span ({f} : Set (Poly3 k))).IsPrime :=
      (Ideal.span_singleton_prime hf_irr.ne_zero).mpr (hs_irr f hf_in)
    have hf_le_p : Ideal.span ({f} : Set (Poly3 k)) ≤ p := by
      rw [Ideal.span_singleton_le_iff_mem]; exact hf_mem
    have hf_lt_p : Ideal.span ({f} : Set (Poly3 k)) < p := by
      refine lt_of_le_of_ne hf_le_p fun hEq => ?_
      have h1 := primeHeight_span_irreducible_eq_one hf_irr
      have h2 : p.primeHeight = 1 := by
        subst hEq; exact h1
      rw [← hd] at h2
      exact absurd h2 (by simp)
    obtain ⟨g, hg_mem, hg_not⟩ := SetLike.exists_of_lt hf_lt_p
    refine ⟨[f, g], by simp [← hd], ?_, by simp [hf_mem, hg_mem], ?_⟩
    · rw [RingTheory.Sequence.isWeaklyRegular_iff]
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simp only [List.take_zero, Ideal.ofList_nil, Submodule.bot_smul, List.getElem_cons_zero]
        intro x y hxy
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change Submodule.Quotient.mk (f • x) = Submodule.Quotient.mk (f • y) at hxy
        rw [Submodule.Quotient.eq, Ideal.ofList_nil, Submodule.bot_smul, Submodule.mem_bot] at hxy ⊢
        have hmul : f * (x - y) = 0 := by simpa [smul_eq_mul, mul_sub] using hxy
        exact (mul_eq_zero.mp hmul).resolve_left hf_irr.ne_zero
      · simp only [List.take_succ_cons, List.take_zero, Ideal.ofList_singleton,
          List.getElem_cons_succ, List.getElem_cons_zero]
        intro x y hxy
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change Submodule.Quotient.mk (g • x) = Submodule.Quotient.mk (g • y) at hxy
        rw [Submodule.Quotient.eq, Ideal.ofList_singleton, smul_eq_mul, Ideal.mul_top] at hxy ⊢
        have hmul : g * (x - y) ∈ Ideal.span ({f} : Set (Poly3 k)) := by
          simpa [smul_eq_mul, mul_sub] using hxy
        exact (hf_prime.mem_or_mem hmul).resolve_left hg_not
    · intro q hq hfgq hqp
      apply Classical.byContradiction; intro hne
      have hlt_qp : q < p := lt_of_le_of_ne hqp hne
      have hf_le_q : Ideal.span ({f} : Set (Poly3 k)) ≤ q := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact hfgq (Ideal.subset_span (by simp))
      have hg_in_q : g ∈ q := hfgq (Ideal.subset_span (by simp))
      have hlt_fq : Ideal.span ({f} : Set (Poly3 k)) < q :=
        lt_of_le_of_ne hf_le_q (fun hEq => hg_not (hEq ▸ hg_in_q))
      have h1 := primeHeight_span_irreducible_eq_one hf_irr
      have h2 := Ideal.primeHeight_add_one_le_of_lt hlt_fq
      have h3 := Ideal.primeHeight_add_one_le_of_lt hlt_qp
      rw [h1] at h2
      rw [← hd] at h3
      have hcontra : (3 : ℕ∞) ≤ 2 := le_trans (add_le_add_right h2 1) h3
      exact absurd hcontra (by norm_num)
  · haveI hp_max : p.IsMaximal := Ideal.isMaximal_of_primeHeight_eq_ringKrullDim (by
      rw [hdim3, ← hd]; rfl)
    obtain ⟨rs, hrs_len, hrs_reg, hrs_eq⟩ := exists_regSeq_maximal_mvPoly 3 k p
    refine ⟨rs, by simp [hrs_len, ← hd], hrs_reg, ?_, ?_⟩
    · intro r hr; rw [← hrs_eq]; exact Ideal.subset_span hr
    · intro q _ hrsq hqp; exact le_antisymm hqp (hrs_eq ▸ hrsq)

/-! ### Part 6: Free Rank-4 Algebra over `Poly3 k` is Cohen-Macaulay of Dimension 3 -/

private lemma isWeaklyRegular_of_free_basis {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (b : Basis (Fin 4) A B) (rs : List A) (hreg : RingTheory.Sequence.IsWeaklyRegular A rs) :
    RingTheory.Sequence.IsWeaklyRegular B (rs.map (algebraMap A B)) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro i hi
  have hi' : i < rs.length := by simpa using hi
  have hA := hreg.regular_mod_prev i hi'
  simp only [List.getElem_map]
  intro x y hxy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change Submodule.Quotient.mk ((algebraMap A B rs[i]) • x) =
      Submodule.Quotient.mk ((algebraMap A B rs[i]) • y) at hxy
  rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top, ← List.map_take, ← Ideal.map_ofList] at hxy ⊢
  have hmem_iff : ∀ (I : Ideal A) (z : B),
      z ∈ I.map (algebraMap A B) ↔ ∀ j : Fin 4, b.repr z j ∈ I := by
    intro I z
    constructor
    · intro hz
      refine Submodule.span_induction (fun w hw => ?_) (by simp)
        (fun w1 w2 _ _ h1 h2 j => by simp [map_add, Ideal.add_mem, h1 j, h2 j])
        (fun c w _ hw j => ?_) hz
      · rcases hw with ⟨a, ha, rfl⟩
        intro j
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ ha
      · have hw_sum : w = ∑ l : Fin 4, b.repr w l • b l := (b.sum_repr w).symm
        rw [smul_eq_mul, hw_sum, Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
        apply Ideal.sum_mem
        intro l _
        rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ (hw l)
    · intro hcoords
      rw [← b.sum_repr z]
      apply Ideal.sum_mem
      intro j _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hcoords j))
  rw [hmem_iff] at hxy ⊢
  intro j
  have hxy_j := hxy j
  have hsmul : (algebraMap A B rs[i]) • x - (algebraMap A B rs[i]) • y =
      rs[i] • (x - y) := by
    rw [smul_eq_mul, smul_eq_mul, Algebra.smul_def, mul_sub]
  rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul] at hxy_j
  let Ii : Submodule A A := Ideal.ofList (rs.take i) • (⊤ : Submodule A A)
  have hq : rs[i] • Submodule.Quotient.mk (p := Ii) (b.repr (x - y) j) =
      rs[i] • Submodule.Quotient.mk (p := Ii) 0 := by
    change Submodule.Quotient.mk (p := Ii) (rs[i] • b.repr (x - y) j) =
        Submodule.Quotient.mk (p := Ii) (rs[i] • 0)
    rw [Submodule.Quotient.eq]
    change rs[i] * b.repr (x - y) j - rs[i] * 0 ∈ Ideal.ofList (rs.take i) • (⊤ : Ideal A)
    rw [smul_eq_mul, Ideal.mul_top]
    simpa using hxy_j
  have hq' := hA hq
  rw [Submodule.Quotient.eq] at hq'
  change b.repr (x - y) j - 0 ∈ Ideal.ofList (rs.take i) • (⊤ : Ideal A) at hq'
  rw [smul_eq_mul, Ideal.mul_top, sub_zero] at hq'
  exact hq'

private lemma isWeaklyRegular_localization {B : Type} [CommRing B] (q : Ideal B) [q.IsPrime]
    (rs : List B) (hreg : RingTheory.Sequence.IsWeaklyRegular B rs) :
    RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime q)
      (rs.map (algebraMap B (Localization.AtPrime q))) := by
  let Bq := Localization.AtPrime q
  let toBq := algebraMap B Bq
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro i hi
  have hi' : i < rs.length := by simpa using hi
  have hB := hreg.regular_mod_prev i hi'
  simp only [List.getElem_map]
  intro x y hxy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change Submodule.Quotient.mk ((toBq rs[i]) • x) =
      Submodule.Quotient.mk ((toBq rs[i]) • y) at hxy
  rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top, ← List.map_take, ← Ideal.map_ofList] at hxy ⊢
  obtain ⟨z, s, hzs⟩ := IsLocalization.mk'_surjective q.primeCompl (x - y)
  rw [← hzs]
  have hxy' : toBq rs[i] * IsLocalization.mk' Bq z s ∈ (Ideal.ofList (rs.take i)).map toBq := by
    convert hxy using 1
    rw [hzs]; simp [smul_eq_mul, mul_sub]
  have h1 : toBq (rs[i] * z) ∈ (Ideal.ofList (rs.take i)).map toBq := by
    have : toBq s.1 * (toBq rs[i] * IsLocalization.mk' Bq z s) = toBq (rs[i] * z) := by
      rw [mul_left_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
          IsLocalization.mk'_mul_cancel_left, map_mul]
    rw [← this]
    exact Ideal.mul_mem_left _ _ hxy'
  obtain ⟨⟨⟨w, hw⟩, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl Bq).mp h1
  have heq : toBq (t.1 * (rs[i] * z)) = toBq w := by
    rw [map_mul, mul_comm]; exact ht.symm.symm
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q.primeCompl Bq).mp heq
  have hmem0 : rs[i] * ((u.1 * t.1) * z) ∈ Ideal.ofList (rs.take i) := by
    rw [show rs[i] * ((u.1 * t.1) * z) = u.1 * (t.1 * (rs[i] * z)) by ring, hu]
    exact Ideal.mul_mem_left _ _ hw
  let Ii : Submodule B B := Ideal.ofList (rs.take i) • (⊤ : Submodule B B)
  have hq : rs[i] • Submodule.Quotient.mk (p := Ii) ((u.1 * t.1) * z) =
      rs[i] • Submodule.Quotient.mk (p := Ii) 0 := by
    change Submodule.Quotient.mk (p := Ii) (rs[i] • ((u.1 * t.1) * z)) =
        Submodule.Quotient.mk (p := Ii) (rs[i] • 0)
    rw [Submodule.Quotient.eq]
    change rs[i] * ((u.1 * t.1) * z) - rs[i] * 0 ∈ Ideal.ofList (rs.take i) • (⊤ : Ideal B)
    rw [smul_eq_mul, Ideal.mul_top]
    simpa using hmem0
  have hq' := hB hq
  rw [Submodule.Quotient.eq] at hq'
  change (u.1 * t.1) * z - 0 ∈ Ideal.ofList (rs.take i) • (⊤ : Ideal B) at hq'
  rw [smul_eq_mul, Ideal.mul_top, sub_zero] at hq'
  let ut : q.primeCompl := u * t
  have hmk_eq : IsLocalization.mk' Bq z s = IsLocalization.mk' Bq ((u.1 * t.1) * z) (ut * s) := by
    rw [IsLocalization.mk'_eq_iff_eq]
    simp [ut, map_mul]; ring
  rw [hmk_eq, IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem toBq hq')

private theorem cm_and_dim_of_free4 (k : Type) [Field k] (B : Type) [CommRing B]
    [Algebra (Poly3 k) B] (b : Basis (Fin 4) (Poly3 k) B) :
    IsCohenMacaulayRing B ∧ ringKrullDim B = 3 := by
  classical
  let A := Poly3 k
  haveI : Module.Free A B := Module.Free.of_basis b
  haveI : Module.Finite A B := Module.Finite.of_basis b
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  haveI : Module.Flat A B := Module.Flat.of_free
  haveI : Algebra.HasGoingDown A B := Algebra.HasGoingDown.of_flat
  haveI : IsNoetherianRing A := MvPolynomial.isNoetherianRing
  haveI : IsNoetherianRing B := isNoetherian_of_tower A (inferInstanceAs (IsNoetherian A B))
  haveI : Nontrivial B := by
    refine ⟨⟨b 0, 0, b.ne_zero 0⟩⟩
  have hinj : Function.Injective (algebraMap A B) := by
    intro a1 a2 h
    have h1 : a1 • (1 : B) = a2 • (1 : B) := by simpa [Algebra.smul_def] using h
    have hne : (1 : B) ≠ 0 := one_ne_zero
    have hsub : (a1 - a2) • (1 : B) = 0 := by rw [sub_smul, h1, sub_self]
    have hrepr := congr_arg b.repr hsub
    rw [map_smul, map_zero] at hrepr
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, b.repr 1 j ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hne; apply b.repr.injective
      exact Finsupp.ext fun j => by simpa using hall j
    have hj0 : (a1 - a2) * b.repr 1 j = 0 := by
      have := DFunLike.congr_fun hrepr j
      simpa [smul_eq_mul] using this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_right hj)
  have hheight_eq : ∀ (q : Ideal B) [q.IsPrime],
      q.primeHeight = (q.comap (algebraMap A B)).primeHeight := by
    intro q hq
    let p := q.comap (algebraMap A B)
    haveI : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
    haveI : q.LiesOver p := ⟨rfl⟩
    apply le_antisymm
    · change Order.height (⟨q, hq⟩ : PrimeSpectrum B) ≤ Order.height (⟨p, inferInstance⟩ : PrimeSpectrum A)
      rw [Order.height_le_iff']
      intro l hlast
      let lA : LTSeries (PrimeSpectrum A) :=
        { length := l.length
          toFun := fun i => PrimeSpectrum.comap (algebraMap A B) (l i)
          step := fun i => by
            have hstep := l.step i
            haveI := (l i.castSucc).isPrime
            change (l i.castSucc).asIdeal.comap (algebraMap A B) <
                (l i.succ).asIdeal.comap (algebraMap A B)
            obtain ⟨x, hx_mem, hx_not⟩ := SetLike.exists_of_lt hstep
            exact Ideal.comap_lt_comap_of_integral_mem_sdiff (R := A) hstep.le ⟨hx_mem, hx_not⟩
              (Algebra.IsIntegral.isIntegral x) }
      have hle := Order.length_le_height (p := lA) (x := ⟨p, inferInstance⟩) (by
        change l.last.asIdeal.comap (algebraMap A B) ≤ p
        rw [hlast])
      exact hle
    · change Order.height (⟨p, inferInstance⟩ : PrimeSpectrum A) ≤ Order.height (⟨q, hq⟩ : PrimeSpectrum B)
      rw [Order.height_le_iff']
      intro lA hlastA
      suffices ∀ (m : ℕ) (l : LTSeries (PrimeSpectrum A)) (Q : Ideal B) [Q.IsPrime],
          l.length = m → Q.comap (algebraMap A B) = l.last.asIdeal →
          (m : ℕ∞) ≤ Q.primeHeight from
        this lA.length lA q rfl (by rw [hlastA])
      intro m
      induction m with
      | zero => intro _ _ _ _ _; exact zero_le _
      | succ m ih =>
        intro l Q hQ hlen hQover
        let l' := l.eraseLast
        have hl'_len : l'.length = m := by simp [l', hlen]
        have hlt : l'.last.asIdeal < l.last.asIdeal := by
          have hstep := l.step ⟨m, by omega⟩
          have h1 : l'.last = l ⟨m, by omega⟩ := by
            dsimp [l', RelSeries.last, RelSeries.eraseLast]
            congr 1; ext; simp [hlen]
          have h2 : l.last = l ⟨m + 1, by omega⟩ := by
            dsimp [RelSeries.last]
            congr 1; ext; simp [hlen]
          rw [h1, h2]
          exact hstep
        haveI : Q.LiesOver l.last.asIdeal := ⟨hQover.symm⟩
        obtain ⟨Q', hQ'_lt, hQ'_prime, hQ'_over⟩ :=
          Ideal.exists_ideal_lt_liesOver_of_lt (R := A) (S := B) Q hlt
        have hm := ih l' Q' hl'_len hQ'_over.over.symm
        have hstep := Ideal.primeHeight_add_one_le_of_lt hQ'_lt
        calc ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 := by push_cast; rfl
          _ ≤ Q'.primeHeight + 1 := add_le_add_right hm 1
          _ ≤ Q.primeHeight := hstep
  constructor
  · refine ⟨fun q hq => ?_⟩
    let p := q.comap (algebraMap A B)
    haveI : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
    obtain ⟨rs, hrs_len, hrs_reg, hrs_mem, hrs_uniq⟩ := exists_regSeq_zeroDim_poly3 k p
    let Bq := Localization.AtPrime q
    haveI : IsNoetherianRing Bq :=
      IsLocalization.isNoetherianRing q.primeCompl Bq (inferInstanceAs (IsNoetherianRing B))
    let toBq := algebraMap B Bq
    let rsB : List B := rs.map (algebraMap A B)
    let rsBq : List Bq := rsB.map toBq
    have hrsB_reg : RingTheory.Sequence.IsWeaklyRegular B rsB :=
      isWeaklyRegular_of_free_basis b rs hrs_reg
    have hrsBq_reg : RingTheory.Sequence.IsWeaklyRegular Bq rsBq :=
      isWeaklyRegular_localization q rsB hrsB_reg
    have hrsBq_mem : ∀ r ∈ rsBq, r ∈ IsLocalRing.maximalIdeal Bq := by
      intro r hr
      simp only [rsBq, rsB, List.mem_map] at hr
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hr
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem toBq (hrs_mem a ha)
    have hdepth_step := depth_eq_depth_quot_ofList_add_length (IsLocalRing.maximalIdeal Bq)
      rsBq hrsBq_reg hrsBq_mem
    have hJ_le : Ideal.ofList rsBq ≤ IsLocalRing.maximalIdeal Bq := by
      rw [Ideal.ofList, Ideal.span_le]; exact hrsBq_mem
    have hJ_uniq : ∀ P : Ideal Bq, P.IsPrime → Ideal.ofList rsBq ≤ P →
        P = IsLocalRing.maximalIdeal Bq := by
      intro P hP hleP
      let P0 := P.comap toBq
      haveI : P0.IsPrime := Ideal.IsPrime.comap toBq
      have hP0_le_q : P0 ≤ q := by
        intro x hx
        apply Classical.byContradiction; intro hnot
        have hu : IsUnit (toBq x) := IsLocalization.map_units Bq (⟨x, hnot⟩ : q.primeCompl)
        exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hx hu)
      have hrs_le_P0 : Ideal.ofList rs ≤ P0.comap (algebraMap A B) := by
        rw [Ideal.ofList, Ideal.span_le]
        intro a ha
        change toBq (algebraMap A B a) ∈ P
        exact hleP (Ideal.subset_span (by simp [rsBq, rsB]; exact ⟨a, ha, rfl⟩))
      have hcomap_le : P0.comap (algebraMap A B) ≤ p := Ideal.comap_mono hP0_le_q
      have hcomap_eq : P0.comap (algebraMap A B) = p :=
        hrs_uniq (P0.comap (algebraMap A B)) (Ideal.IsPrime.comap _) hrs_le_P0 hcomap_le
      have hP0_eq_q : P0 = q := by
        apply Classical.byContradiction; intro hne
        have hlt : P0 < q := lt_of_le_of_ne hP0_le_q hne
        obtain ⟨x, hx_mem, hx_not⟩ := SetLike.exists_of_lt hlt
        have hltA := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := A) hlt.le ⟨hx_mem, hx_not⟩
          (Algebra.IsIntegral.isIntegral x)
        rw [hcomap_eq] at hltA
        exact lt_irrefl p hltA
      have hmap_comap : P0.map toBq = P := IsLocalization.map_comap q.primeCompl Bq P
      rw [← hmap_comap, hP0_eq_q]
      exact Localization.AtPrime.map_eq_maximalIdeal
    have hdepth0 := depth_zero_of_zeroDim_quot (Ideal.ofList rsBq) hJ_le hJ_uniq
    refine ⟨?_⟩
    rw [IsLocalRing.depth, hdepth_step, show (IsLocalRing.maximalIdeal Bq).depth
        (ModuleCat.of Bq (Bq ⧸ (Ideal.ofList rsBq • (⊤ : Submodule Bq Bq)))) = 0 from hdepth0,
        zero_add]
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q Bq, Ideal.height_eq_primeHeight,
        hheight_eq q]
    have hlen_eq : (rsBq.length : ℕ∞) = p.primeHeight := by
      simp [rsBq, rsB, hrs_len]
    rw [hlen_eq]
  · change ringKrullDim B = ((3 : ℕ) : WithBot ℕ∞)
    rw [← ringKrullDim_mvPoly_eq k 3]
    apply le_antisymm
    · have hdimB : ringKrullDim B = ↑(⨆ l : LTSeries (PrimeSpectrum B), (l.length : ℕ∞)) :=
        Order.krullDim_eq_iSup_length
      have hdimA : ringKrullDim A = ↑(⨆ l : LTSeries (PrimeSpectrum A), (l.length : ℕ∞)) :=
        Order.krullDim_eq_iSup_length
      rw [hdimB, hdimA]
      refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
      have h1 : (l.length : ℕ∞) ≤ l.last.asIdeal.primeHeight :=
        Order.length_le_height_last
      have h2 : (l.last.asIdeal.primeHeight : WithBot ℕ∞) ≤ ringKrullDim A := by
        rw [hheight_eq l.last.asIdeal]
        exact Ideal.primeHeight_le_ringKrullDim
      rw [hdimA] at h2
      exact le_trans h1 (WithBot.coe_le_coe.mp h2)
    · have hdimB : ringKrullDim B = ↑(⨆ l : LTSeries (PrimeSpectrum B), (l.length : ℕ∞)) :=
        Order.krullDim_eq_iSup_length
      have hdimA : ringKrullDim A = ↑(⨆ l : LTSeries (PrimeSpectrum A), (l.length : ℕ∞)) :=
        Order.krullDim_eq_iSup_length
      rw [hdimB, hdimA]
      refine WithBot.coe_le_coe.mpr (iSup_le fun lA => ?_)
      have hbot_comap : (⊥ : Ideal B).comap (algebraMap A B) = ⊥ := by
        ext a; simp only [Ideal.mem_comap, Ideal.mem_bot]
        exact map_eq_zero_iff (algebraMap A B) hinj
      obtain ⟨q, _, hq_prime, hq_over⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (R := A) (S := B) lA.last.asIdeal
          (⊥ : Ideal B) (by rw [hbot_comap]; exact bot_le)
      have h1 : (lA.length : ℕ∞) ≤ lA.last.asIdeal.primeHeight :=
        Order.length_le_height_last
      have hpeq : (q.comap (algebraMap A B)).primeHeight = lA.last.asIdeal.primeHeight := by
        congr 1
      have h1' : (lA.length : ℕ∞) ≤ q.primeHeight := by
        rw [hheight_eq q, hpeq]; exact h1
      have h2 : (q.primeHeight : WithBot ℕ∞) ≤ ringKrullDim B := Ideal.primeHeight_le_ringKrullDim
      rw [hdimB] at h2
      exact le_trans h1' (WithBot.coe_le_coe.mp h2)

end FATE_X_80_Aux

/--
Consider the ideal \( I \subset k[x_1, \dots, x_6] \) generated by the following polynomials:
\[
\begin{aligned}
f_1 &= x_2x_4 + x_3x_6, \\
f_2 &= x_3x_5 + x_1x_6, \\
f_3 &= x_1x_2 - x_2x_5 + x_3x_5 - x_5x_6, \\
f_4 &= x_2x_3 + x_2x_4 + x_2x_6 + x_6^2, \\
f_5 &= x_3^2 + x_3x_4 + x_3x_6 - x_4x_6, \\
f_6 &= x_1x_3 + x_1x_4 + x_4x_5 + x_1x_6.
\end{aligned}
\]
Prove that \( R/I \) is Cohen–Macaulay of dimension \( 3 \).
-/
theorem isCohenMacaulayRing_of_dimension_three (k : Type) [Field k] :
    IsCohenMacaulayRing (target_ring_aux k) ∧ (ringKrullDim (target_ring_aux k) = 3) := by
  let e := FATE_X_80_Aux.targetEquivAlg4 k
  letI : Algebra (FATE_X_80_Aux.Poly3 k) (target_ring_aux k) :=
    (e.symm.toRingHom.comp (algebraMap (FATE_X_80_Aux.Poly3 k) (FATE_X_80_Aux.Alg4 k))).toAlgebra
  let eLin : FATE_X_80_Aux.Alg4 k ≃ₗ[FATE_X_80_Aux.Poly3 k] target_ring_aux k :=
    { toEquiv := e.symm.toEquiv
      map_add' := map_add e.symm
      map_smul' := fun a x => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        change e.symm (algebraMap _ _ a * x) = e.symm (algebraMap _ _ a) * e.symm x
        exact map_mul e.symm _ _ }
  let b : Basis (Fin 4) (FATE_X_80_Aux.Poly3 k) (target_ring_aux k) :=
    (FATE_X_80_Aux.Alg4.basis k).map eLin
  exact FATE_X_80_Aux.cm_and_dim_of_free4 k (target_ring_aux k) b
