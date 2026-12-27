import Mathlib

open MvPolynomial

/-- Let $k$ be a field. Let $S$ be a finite type $k$-algebra. We say that $S$ is a
  \textit{global complete intersection over $k$} if there exists a presentation
  $S = k[x_1, \dots, x_n]/(f_1, \dots, f_c)$ such that $\dim(S) = n - c$. -/
class IsGlobalCompleteIntersection (k : Type) [Field k] (S : Type) [CommRing S] [Algebra k S] :
    Prop extends Algebra.FiniteType k S where
  isGlobalCompleteIntersection : ∃ n : ℕ, ∃ rs : List (MvPolynomial (Fin n) k),
    Nonempty (S ≃ₐ[k] (MvPolynomial (Fin n) k) ⧸ Ideal.ofList rs) ∧ ringKrullDim S + rs.length = n

namespace FateX44

private structure Alg5 (k : Type) where
  c0 : k
  c1 : k
  c2 : k
  c3 : k
  c4 : k

@[ext]
private lemma Alg5.ext {k : Type} {a b : Alg5 k}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; congr

private instance (k : Type) [Field k] : Zero (Alg5 k) := ⟨⟨0, 0, 0, 0, 0⟩⟩
private instance (k : Type) [Field k] : One (Alg5 k) := ⟨⟨1, 0, 0, 0, 0⟩⟩
private instance (k : Type) [Field k] : Add (Alg5 k) :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩⟩
private instance (k : Type) [Field k] : Neg (Alg5 k) :=
  ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩⟩
private instance (k : Type) [Field k] : Sub (Alg5 k) :=
  ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩⟩
private instance (k : Type) [Field k] : Mul (Alg5 k) :=
  ⟨fun a b => ⟨a.c0 * b.c0,
    a.c0 * b.c1 + a.c1 * b.c0,
    a.c0 * b.c2 + a.c2 * b.c0,
    a.c0 * b.c3 + a.c3 * b.c0,
    a.c0 * b.c4 + a.c4 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3⟩⟩
private instance (k : Type) [Field k] : SMul k (Alg5 k) :=
  ⟨fun r a => ⟨r * a.c0, r * a.c1, r * a.c2, r * a.c3, r * a.c4⟩⟩

@[simp] private lemma Alg5.zero_c0 {k : Type} [Field k] : (0 : Alg5 k).c0 = 0 := rfl
@[simp] private lemma Alg5.zero_c1 {k : Type} [Field k] : (0 : Alg5 k).c1 = 0 := rfl
@[simp] private lemma Alg5.zero_c2 {k : Type} [Field k] : (0 : Alg5 k).c2 = 0 := rfl
@[simp] private lemma Alg5.zero_c3 {k : Type} [Field k] : (0 : Alg5 k).c3 = 0 := rfl
@[simp] private lemma Alg5.zero_c4 {k : Type} [Field k] : (0 : Alg5 k).c4 = 0 := rfl
@[simp] private lemma Alg5.one_c0 {k : Type} [Field k] : (1 : Alg5 k).c0 = 1 := rfl
@[simp] private lemma Alg5.one_c1 {k : Type} [Field k] : (1 : Alg5 k).c1 = 0 := rfl
@[simp] private lemma Alg5.one_c2 {k : Type} [Field k] : (1 : Alg5 k).c2 = 0 := rfl
@[simp] private lemma Alg5.one_c3 {k : Type} [Field k] : (1 : Alg5 k).c3 = 0 := rfl
@[simp] private lemma Alg5.one_c4 {k : Type} [Field k] : (1 : Alg5 k).c4 = 0 := rfl
@[simp] private lemma Alg5.add_c0 {k : Type} [Field k] (a b : Alg5 k) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private lemma Alg5.add_c1 {k : Type} [Field k] (a b : Alg5 k) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private lemma Alg5.add_c2 {k : Type} [Field k] (a b : Alg5 k) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] private lemma Alg5.add_c3 {k : Type} [Field k] (a b : Alg5 k) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] private lemma Alg5.add_c4 {k : Type} [Field k] (a b : Alg5 k) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] private lemma Alg5.neg_c0 {k : Type} [Field k] (a : Alg5 k) : (-a).c0 = -a.c0 := rfl
@[simp] private lemma Alg5.neg_c1 {k : Type} [Field k] (a : Alg5 k) : (-a).c1 = -a.c1 := rfl
@[simp] private lemma Alg5.neg_c2 {k : Type} [Field k] (a : Alg5 k) : (-a).c2 = -a.c2 := rfl
@[simp] private lemma Alg5.neg_c3 {k : Type} [Field k] (a : Alg5 k) : (-a).c3 = -a.c3 := rfl
@[simp] private lemma Alg5.neg_c4 {k : Type} [Field k] (a : Alg5 k) : (-a).c4 = -a.c4 := rfl
@[simp] private lemma Alg5.sub_c0 {k : Type} [Field k] (a b : Alg5 k) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] private lemma Alg5.sub_c1 {k : Type} [Field k] (a b : Alg5 k) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] private lemma Alg5.sub_c2 {k : Type} [Field k] (a b : Alg5 k) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] private lemma Alg5.sub_c3 {k : Type} [Field k] (a b : Alg5 k) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] private lemma Alg5.sub_c4 {k : Type} [Field k] (a b : Alg5 k) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] private lemma Alg5.mul_c0 {k : Type} [Field k] (a b : Alg5 k) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] private lemma Alg5.mul_c1 {k : Type} [Field k] (a b : Alg5 k) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] private lemma Alg5.mul_c2 {k : Type} [Field k] (a b : Alg5 k) :
    (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 := rfl
@[simp] private lemma Alg5.mul_c3 {k : Type} [Field k] (a b : Alg5 k) :
    (a * b).c3 = a.c0 * b.c3 + a.c3 * b.c0 := rfl
@[simp] private lemma Alg5.mul_c4 {k : Type} [Field k] (a b : Alg5 k) :
    (a * b).c4 = a.c0 * b.c4 + a.c4 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 := rfl
@[simp] private lemma Alg5.smul_c0 {k : Type} [Field k] (r : k) (a : Alg5 k) : (r • a).c0 = r * a.c0 := rfl
@[simp] private lemma Alg5.smul_c1 {k : Type} [Field k] (r : k) (a : Alg5 k) : (r • a).c1 = r * a.c1 := rfl
@[simp] private lemma Alg5.smul_c2 {k : Type} [Field k] (r : k) (a : Alg5 k) : (r • a).c2 = r * a.c2 := rfl
@[simp] private lemma Alg5.smul_c3 {k : Type} [Field k] (r : k) (a : Alg5 k) : (r • a).c3 = r * a.c3 := rfl
@[simp] private lemma Alg5.smul_c4 {k : Type} [Field k] (r : k) (a : Alg5 k) : (r • a).c4 = r * a.c4 := rfl

private instance (k : Type) [Field k] : CommRing (Alg5 k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp only [Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4] <;> ring
  zero_add a := by ext <;> simp only [Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4, Alg5.zero_c0, Alg5.zero_c1, Alg5.zero_c2, Alg5.zero_c3, Alg5.zero_c4, zero_add]
  add_zero a := by ext <;> simp only [Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4, Alg5.zero_c0, Alg5.zero_c1, Alg5.zero_c2, Alg5.zero_c3, Alg5.zero_c4, add_zero]
  add_comm a b := by ext <;> simp only [Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4] <;> ring
  neg_add_cancel a := by ext <;> simp only [Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4, Alg5.neg_c0, Alg5.neg_c1, Alg5.neg_c2, Alg5.neg_c3, Alg5.neg_c4, Alg5.zero_c0, Alg5.zero_c1, Alg5.zero_c2, Alg5.zero_c3, Alg5.zero_c4, neg_add_cancel]
  sub_eq_add_neg a b := by ext <;> simp only [Alg5.sub_c0, Alg5.sub_c1, Alg5.sub_c2, Alg5.sub_c3, Alg5.sub_c4, Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4, Alg5.neg_c0, Alg5.neg_c1, Alg5.neg_c2, Alg5.neg_c3, Alg5.neg_c4] <;> ring
  mul_assoc a b c := by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4] <;> ring
  one_mul a := by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4, Alg5.one_c0, Alg5.one_c1, Alg5.one_c2, Alg5.one_c3, Alg5.one_c4] <;> ring
  mul_one a := by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4, Alg5.one_c0, Alg5.one_c1, Alg5.one_c2, Alg5.one_c3, Alg5.one_c4] <;> ring
  mul_comm a b := by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4] <;> ring
  left_distrib a b c := by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4, Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4] <;> ring
  right_distrib a b c := by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4, Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4] <;> ring
  zero_mul a := by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4, Alg5.zero_c0, Alg5.zero_c1, Alg5.zero_c2, Alg5.zero_c3, Alg5.zero_c4] <;> ring
  mul_zero a := by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4, Alg5.zero_c0, Alg5.zero_c1, Alg5.zero_c2, Alg5.zero_c3, Alg5.zero_c4] <;> ring

private instance (k : Type) [Field k] : Algebra k (Alg5 k) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4] <;> ring
      map_zero' := rfl
      map_add' := fun x y => by ext <;> simp only [Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4] <;> ring }
  commutes' r a := by ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4] <;> ring
  smul_def' r a := by ext <;> simp only [Alg5.smul_c0, Alg5.smul_c1, Alg5.smul_c2, Alg5.smul_c3, Alg5.smul_c4, Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4] <;> dsimp <;> ring

private lemma alg5_nontrivial (k : Type) [Field k] : Nontrivial (Alg5 k) :=
  ⟨⟨1, 0, fun h => one_ne_zero (congrArg Alg5.c0 h)⟩⟩

private lemma alg5_prime_unique (k : Type) [Field k] (P : Ideal (Alg5 k)) [hP : P.IsPrime] :
    ∀ a : Alg5 k, a ∈ P ↔ a.c0 = 0 := by
  intro a
  constructor
  · intro ha
    by_contra h0
    let inv : Alg5 k := ⟨1 / a.c0, -a.c1 / a.c0 ^ 2, -a.c2 / a.c0 ^ 2, -a.c3 / a.c0 ^ 2,
      (-a.c4 * a.c0 + a.c1 ^ 2 + a.c2 ^ 2 + a.c3 ^ 2) / a.c0 ^ 3⟩
    have hmul : a * inv = 1 := by
      ext <;> simp only [inv, Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4,
        Alg5.one_c0, Alg5.one_c1, Alg5.one_c2, Alg5.one_c3, Alg5.one_c4] <;>
        field_simp [h0] <;> ring
    have h1 : (1 : Alg5 k) ∈ P := hmul ▸ P.mul_mem_right inv ha
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  · intro hc0
    have hcube : a ^ 3 = 0 := by
      rw [pow_succ, pow_succ, pow_one]
      ext <;> simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4,
        Alg5.zero_c0, Alg5.zero_c1, Alg5.zero_c2, Alg5.zero_c3, Alg5.zero_c4, hc0] <;> ring
    have hmem : a ^ 3 ∈ P := hcube ▸ P.zero_mem
    exact hP.mem_of_pow_mem 3 hmem

private lemma alg5_ringKrullDim (k : Type) [Field k] : ringKrullDim (Alg5 k) = 0 := by
  haveI : Nontrivial (Alg5 k) := alg5_nontrivial k
  haveI : Subsingleton (PrimeSpectrum (Alg5 k)) := by
    refine ⟨fun P Q => ?_⟩
    ext a
    exact (alg5_prime_unique k P.asIdeal a).trans (alg5_prime_unique k Q.asIdeal a).symm
  refine le_antisymm ?_ ringKrullDim_nonneg_of_nontrivial
  exact Order.krullDim_nonpos_of_subsingleton

private abbrev targetIdeal (k : Type) [Field k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span ({(X 0)^2 - (X 1)^2, (X 1)^2 - (X 2)^2, (X 0) * (X 1), (X 1) * (X 2), (X 2) * (X 0)} :
    Set (MvPolynomial (Fin 3) k))

private lemma bwd_mul_abstract {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (x0 x1 x2 : A)
    (h01 : x0 * x1 = 0) (h12 : x1 * x2 = 0) (h20 : x2 * x0 = 0)
    (hsq01 : x0 ^ 2 = x1 ^ 2) (hsq02 : x0 ^ 2 = x2 ^ 2)
    (a b : Alg5 k) :
    (algebraMap k A (a * b).c0 + algebraMap k A (a * b).c1 * x0 + algebraMap k A (a * b).c2 * x1 +
      algebraMap k A (a * b).c3 * x2 + algebraMap k A (a * b).c4 * x0 ^ 2) =
    (algebraMap k A a.c0 + algebraMap k A a.c1 * x0 + algebraMap k A a.c2 * x1 +
      algebraMap k A a.c3 * x2 + algebraMap k A a.c4 * x0 ^ 2) *
    (algebraMap k A b.c0 + algebraMap k A b.c1 * x0 + algebraMap k A b.c2 * x1 +
      algebraMap k A b.c3 * x2 + algebraMap k A b.c4 * x0 ^ 2) := by
  have h10 : x1 * x0 = 0 := by rw [mul_comm]; exact h01
  have h02 : x0 * x2 = 0 := by rw [mul_comm]; exact h20
  have hx0_3 : x0 ^ 2 * x0 = 0 := by rw [hsq01, sq, mul_assoc, h10, mul_zero]
  have hx0_2_1 : x0 ^ 2 * x1 = 0 := by rw [sq, mul_assoc, h01, mul_zero]
  have hx0_2_2 : x0 ^ 2 * x2 = 0 := by rw [sq, mul_assoc, h02, mul_zero]
  have hx0_4 : x0 ^ 2 * x0 ^ 2 = 0 := by
    calc x0 ^ 2 * x0 ^ 2 = (x0 ^ 2 * x0) * x0 := by ring
      _ = 0 := by rw [hx0_3, zero_mul]
  simp only [Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, Alg5.mul_c4, map_add, map_mul]
  let s : k → A := algebraMap k A
  linear_combination
    -(s a.c1 * s b.c2 + s a.c2 * s b.c1) * h01
    -(s a.c2 * s b.c3 + s a.c3 * s b.c2) * h12
    -(s a.c3 * s b.c1 + s a.c1 * s b.c3) * h20
    +(s a.c2 * s b.c2) * hsq01
    +(s a.c3 * s b.c3) * hsq02
    -(s a.c1 * s b.c4 + s a.c4 * s b.c1) * hx0_3
    -(s a.c2 * s b.c4 + s a.c4 * s b.c2) * hx0_2_1
    -(s a.c3 * s b.c4 + s a.c4 * s b.c3) * hx0_2_2
    -(s a.c4 * s b.c4) * hx0_4

private noncomputable def bwd_hom_abstract {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (x0 x1 x2 : A)
    (h01 : x0 * x1 = 0) (h12 : x1 * x2 = 0) (h20 : x2 * x0 = 0)
    (hsq01 : x0 ^ 2 = x1 ^ 2) (hsq02 : x0 ^ 2 = x2 ^ 2) :
    Alg5 k →ₐ[k] A where
  toFun a := algebraMap k A a.c0 + algebraMap k A a.c1 * x0 + algebraMap k A a.c2 * x1 +
    algebraMap k A a.c3 * x2 + algebraMap k A a.c4 * x0 ^ 2
  map_one' := by
    simp only [Alg5.one_c0, Alg5.one_c1, Alg5.one_c2, Alg5.one_c3, Alg5.one_c4,
      map_one, map_zero, zero_mul, add_zero]
  map_zero' := by
    simp only [Alg5.zero_c0, Alg5.zero_c1, Alg5.zero_c2, Alg5.zero_c3, Alg5.zero_c4,
      map_zero, zero_mul, add_zero]
  map_add' a b := by
    simp only [Alg5.add_c0, Alg5.add_c1, Alg5.add_c2, Alg5.add_c3, Alg5.add_c4, map_add]
    ring
  map_mul' a b := bwd_mul_abstract x0 x1 x2 h01 h12 h20 hsq01 hsq02 a b
  commutes' r := by
    have h0 : (algebraMap k (Alg5 k) r).c0 = r := rfl
    have h1 : (algebraMap k (Alg5 k) r).c1 = 0 := rfl
    have h2 : (algebraMap k (Alg5 k) r).c2 = 0 := rfl
    have h3 : (algebraMap k (Alg5 k) r).c3 = 0 := rfl
    have h4 : (algebraMap k (Alg5 k) r).c4 = 0 := rfl
    rw [h0, h1, h2, h3, h4]
    simp only [map_zero, zero_mul, add_zero]

private lemma bwd_hom_abstract_e1 {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (x0 x1 x2 : A)
    (h01 : x0 * x1 = 0) (h12 : x1 * x2 = 0) (h20 : x2 * x0 = 0)
    (hsq01 : x0 ^ 2 = x1 ^ 2) (hsq02 : x0 ^ 2 = x2 ^ 2) :
    bwd_hom_abstract (k := k) x0 x1 x2 h01 h12 h20 hsq01 hsq02 ⟨0, 1, 0, 0, 0⟩ = x0 := by
  change algebraMap k A 0 + algebraMap k A 1 * x0 + algebraMap k A 0 * x1 +
    algebraMap k A 0 * x2 + algebraMap k A 0 * x0 ^ 2 = x0
  simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]

private lemma bwd_hom_abstract_e2 {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (x0 x1 x2 : A)
    (h01 : x0 * x1 = 0) (h12 : x1 * x2 = 0) (h20 : x2 * x0 = 0)
    (hsq01 : x0 ^ 2 = x1 ^ 2) (hsq02 : x0 ^ 2 = x2 ^ 2) :
    bwd_hom_abstract (k := k) x0 x1 x2 h01 h12 h20 hsq01 hsq02 ⟨0, 0, 1, 0, 0⟩ = x1 := by
  change algebraMap k A 0 + algebraMap k A 0 * x0 + algebraMap k A 1 * x1 +
    algebraMap k A 0 * x2 + algebraMap k A 0 * x0 ^ 2 = x1
  simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]

private lemma bwd_hom_abstract_e3 {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (x0 x1 x2 : A)
    (h01 : x0 * x1 = 0) (h12 : x1 * x2 = 0) (h20 : x2 * x0 = 0)
    (hsq01 : x0 ^ 2 = x1 ^ 2) (hsq02 : x0 ^ 2 = x2 ^ 2) :
    bwd_hom_abstract (k := k) x0 x1 x2 h01 h12 h20 hsq01 hsq02 ⟨0, 0, 0, 1, 0⟩ = x2 := by
  change algebraMap k A 0 + algebraMap k A 0 * x0 + algebraMap k A 0 * x1 +
    algebraMap k A 1 * x2 + algebraMap k A 0 * x0 ^ 2 = x2
  simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]

private noncomputable def targetEquivAlg5 (k : Type) [Field k] :
    (MvPolynomial (Fin 3) k ⧸ targetIdeal k) ≃ₐ[k] Alg5 k := by
  let e1 : Alg5 k := ⟨0, 1, 0, 0, 0⟩
  let e2 : Alg5 k := ⟨0, 0, 1, 0, 0⟩
  let e3 : Alg5 k := ⟨0, 0, 0, 1, 0⟩
  let toA : MvPolynomial (Fin 3) k →ₐ[k] Alg5 k := MvPolynomial.aeval ![e1, e2, e3]
  have hker : ∀ p ∈ targetIdeal k, toA p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro x hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · simp only [toA, map_sub, map_pow, sq, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
        ext <;> simp [e1, e2]
      · simp only [toA, map_sub, map_pow, sq, aeval_X, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        ext <;> simp [e2, e3]
      · simp only [toA, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
        ext <;> simp [e1, e2]
      · simp only [toA, map_mul, aeval_X, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        ext <;> simp [e2, e3]
      · simp only [toA, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ext <;> simp [e1, e3]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  let fwd : (MvPolynomial (Fin 3) k ⧸ targetIdeal k) →ₐ[k] Alg5 k :=
    Ideal.Quotient.liftₐ (targetIdeal k) toA hker
  let mk := Ideal.Quotient.mkₐ k (targetIdeal k)
  let x0 := mk (X 0)
  let x1 := mk (X 1)
  let x2 := mk (X 2)
  have hmem : ∀ p, p ∈ ({(X 0)^2 - (X 1)^2, (X 1)^2 - (X 2)^2, (X 0) * (X 1), (X 1) * (X 2),
      (X 2) * (X 0)} : Set (MvPolynomial (Fin 3) k)) → mk p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
  have h01 : x0 * x1 = 0 := by
    change mk (X 0) * mk (X 1) = 0; rw [← map_mul]; exact hmem _ (by simp)
  have h12 : x1 * x2 = 0 := by
    change mk (X 1) * mk (X 2) = 0; rw [← map_mul]; exact hmem _ (by simp)
  have h20 : x2 * x0 = 0 := by
    change mk (X 2) * mk (X 0) = 0; rw [← map_mul]; exact hmem _ (by simp)
  have hsq01 : x0 ^ 2 = x1 ^ 2 := sub_eq_zero.mp (by
    change mk (X 0) ^ 2 - mk (X 1) ^ 2 = 0; rw [← map_pow, ← map_pow, ← map_sub]; exact hmem _ (by simp))
  have hsq12 : x1 ^ 2 = x2 ^ 2 := sub_eq_zero.mp (by
    change mk (X 1) ^ 2 - mk (X 2) ^ 2 = 0; rw [← map_pow, ← map_pow, ← map_sub]; exact hmem _ (by simp))
  have hsq02 : x0 ^ 2 = x2 ^ 2 := hsq01.trans hsq12
  let bwd : Alg5 k →ₐ[k] (MvPolynomial (Fin 3) k ⧸ targetIdeal k) :=
    bwd_hom_abstract x0 x1 x2 h01 h12 h20 hsq01 hsq02
  have hfx0 : fwd x0 = e1 := by
    change toA (X 0) = e1; simp [toA]
  have hfx1 : fwd x1 = e2 := by
    change toA (X 1) = e2; simp [toA]
  have hfx2 : fwd x2 = e3 := by
    change toA (X 2) = e3; simp [toA]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext
    intro a
    change fwd (bwd a) = a
    have hb : bwd a = algebraMap k _ a.c0 + algebraMap k _ a.c1 * x0 + algebraMap k _ a.c2 * x1 +
        algebraMap k _ a.c3 * x2 + algebraMap k _ a.c4 * x0 ^ 2 := rfl
    rw [hb, map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow,
      AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      hfx0, hfx1, hfx2]
    ext
    · simp only [Alg5.add_c0, Alg5.mul_c0, sq, e1, e2, e3]; change a.c0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 0 + a.c4 * (0 * 0) = a.c0; ring
    · simp only [Alg5.add_c1, Alg5.mul_c1, Alg5.mul_c0, sq, e1, e2, e3]; change 0 + (a.c1 * 1 + 0 * 0) + (a.c2 * 0 + 0 * 0) + (a.c3 * 0 + 0 * 0) + (a.c4 * (0 * 1 + 1 * 0) + 0 * (0 * 0)) = a.c1; ring
    · simp only [Alg5.add_c2, Alg5.mul_c2, Alg5.mul_c0, sq, e1, e2, e3]; change 0 + (a.c1 * 0 + 0 * 0) + (a.c2 * 1 + 0 * 0) + (a.c3 * 0 + 0 * 0) + (a.c4 * (0 * 0 + 0 * 0) + 0 * (0 * 0)) = a.c2; ring
    · simp only [Alg5.add_c3, Alg5.mul_c3, Alg5.mul_c0, sq, e1, e2, e3]; change 0 + (a.c1 * 0 + 0 * 0) + (a.c2 * 0 + 0 * 0) + (a.c3 * 1 + 0 * 0) + (a.c4 * (0 * 0 + 0 * 0) + 0 * (0 * 0)) = a.c3; ring
    · simp only [Alg5.add_c4, Alg5.mul_c4, Alg5.mul_c0, Alg5.mul_c1, Alg5.mul_c2, Alg5.mul_c3, sq, e1, e2, e3]
      change 0 + (a.c1 * 0 + 0 * 0 + 0 * 1 + 0 * 0 + 0 * 0) +
        (a.c2 * 0 + 0 * 0 + 0 * 0 + 0 * 1 + 0 * 0) +
        (a.c3 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 1) +
        (a.c4 * (0 * 0 + 0 * 0 + 1 * 1 + 0 * 0 + 0 * 0) + 0 * (0 * 0) + 0 * (0 * 1 + 1 * 0) +
          0 * (0 * 0 + 0 * 0) + 0 * (0 * 0 + 0 * 0)) = a.c4; ring
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change bwd (fwd x0) = x0
      rw [hfx0]
      exact bwd_hom_abstract_e1 x0 x1 x2 h01 h12 h20 hsq01 hsq02
    · change bwd (fwd x1) = x1
      rw [hfx1]
      exact bwd_hom_abstract_e2 x0 x1 x2 h01 h12 h20 hsq01 hsq02
    · change bwd (fwd x2) = x2
      rw [hfx2]
      exact bwd_hom_abstract_e3 x0 x1 x2 h01 h12 h20 hsq01 hsq02

private lemma coeff_single_mul {k : Type} [Field k] {n : ℕ}
    (p q : MvPolynomial (Fin n) k) (i : Fin n) :
    coeff (Finsupp.single i 1) (p * q) =
      eval 0 p * coeff (Finsupp.single i 1) q + coeff (Finsupp.single i 1) p * eval 0 q := by
  classical
  rw [coeff_mul]
  have hanti : Finset.antidiagonal (Finsupp.single i 1) =
      {(0, Finsupp.single i 1), (Finsupp.single i 1, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hab
      have hsum : ∀ j, a j + b j = (Finsupp.single i 1) j := fun j => congrArg (fun f => f j) hab
      have hi := hsum i
      simp only [Finsupp.single_eq_same] at hi
      have hne : ∀ j, j ≠ i → a j = 0 ∧ b j = 0 := by
        intro j hj
        have h := hsum j
        simp only [Finsupp.single_eq_of_ne (Ne.symm hj)] at h
        omega
      by_cases ha : a i = 0
      · left
        constructor
        · ext j
          by_cases hj : j = i
          · subst hj; exact ha
          · exact (hne j hj).1
        · ext j
          by_cases hj : j = i
          · subst hj; simp only [Finsupp.single_eq_same]; omega
          · simp only [Finsupp.single_eq_of_ne (Ne.symm hj)]; exact (hne j hj).2
      · right
        constructor
        · ext j
          by_cases hj : j = i
          · subst hj; simp only [Finsupp.single_eq_same]; omega
          · simp only [Finsupp.single_eq_of_ne (Ne.symm hj)]; exact (hne j hj).1
        · ext j
          by_cases hj : j = i
          · subst hj; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          · exact (hne j hj).2
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hanti, Finset.sum_pair]
  · simp [eval_zero, constantCoeff_eq]
  · intro h
    have := congrArg (fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => x.1 i) h
    simp at this

private lemma coeff_deg2_mul_of_deg01_zero {k : Type} [Field k] {m : ℕ}
    (a f : MvPolynomial (Fin m) k) (d : Fin m →₀ ℕ)
    (hd : d.sum (fun _ v => v) = 2)
    (hf0 : coeff 0 f = 0)
    (hf1 : ∀ u : Fin m, coeff (Finsupp.single u 1) f = 0) :
    coeff d (a * f) = eval 0 a * coeff d f := by
  classical
  rw [coeff_mul]
  have hmem : (0, d) ∈ Finset.antidiagonal d := by simp
  rw [Finset.sum_eq_single (0, d)]
  · simp [eval_zero, constantCoeff_eq]
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.mem_antidiagonal] at hxy
    have hsum : x.sum (fun _ v => v) + y.sum (fun _ v => v) = 2 := by
      rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hxy, hd]
    have hx0 : x ≠ 0 := by
      intro hx0
      apply hne
      subst hx0
      simp only [zero_add] at hxy
      exact Prod.ext rfl hxy
    have hxpos : 1 ≤ x.sum (fun _ v => v) := by
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx0
      have h1 : 1 ≤ x i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have h2 : x i ≤ x.sum (fun _ v => v) :=
        Finset.single_le_sum (f := fun j => x j) (fun _ _ => Nat.zero_le _) hi
      omega
    have hyle : y.sum (fun _ v => v) ≤ 1 := by omega
    by_cases hy0 : y = 0
    · rw [hy0, hf0, mul_zero]
    · obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hy0
      have hu1 : 1 ≤ y u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
      have hysingle : y = Finsupp.single u 1 := by
        ext j
        by_cases hj : j = u
        · subst hj
          have hle : y j ≤ y.sum (fun _ v => v) :=
            Finset.single_le_sum (f := fun t => y t) (fun _ _ => Nat.zero_le _) hu
          simp only [Finsupp.single_eq_same]
          omega
        · simp only [Finsupp.single_eq_of_ne (Ne.symm hj)]
          by_contra hnz
          have hjmem : j ∈ y.support := Finsupp.mem_support_iff.mpr hnz
          have hsub : ({u, j} : Finset (Fin m)) ⊆ y.support := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hu
            · exact hjmem
          have hpair : y u + y j ≤ y.sum (fun _ v => v) := by
            have h1 := Finset.sum_le_sum_of_subset (f := fun t => y t) hsub
            rw [Finset.sum_pair (Ne.symm hj)] at h1
            exact h1
          have : 1 ≤ y j := Nat.pos_of_ne_zero hnz
          omega
      rw [hysingle, hf1 u, mul_zero]
  · intro h; exact absurd hmem h

private noncomputable def mons6 : Fin 6 → (Fin 3 →₀ ℕ)
  | ⟨0, _⟩ => Finsupp.single 0 2
  | ⟨1, _⟩ => Finsupp.single 1 2
  | ⟨2, _⟩ => Finsupp.single 2 2
  | ⟨3, _⟩ => Finsupp.single 0 1 + Finsupp.single 1 1
  | ⟨4, _⟩ => Finsupp.single 1 1 + Finsupp.single 2 1
  | ⟨5, _⟩ => Finsupp.single 2 1 + Finsupp.single 0 1

private lemma mons6_deg (idx : Fin 6) : (mons6 idx).sum (fun _ v => v) = 2 := by
  fin_cases idx
  · simp [mons6]
  · simp [mons6]
  · simp [mons6]
  · simp [mons6, Finsupp.sum_add_index']
  · simp [mons6, Finsupp.sum_add_index']
  · simp [mons6, Finsupp.sum_add_index']

private noncomputable def quadVec {k : Type} [Field k] (q : MvPolynomial (Fin 3) k) : Fin 6 → k :=
  fun idx => coeff (mons6 idx) q

private noncomputable def gen5 (k : Type) [Field k] : Fin 5 → MvPolynomial (Fin 3) k
  | ⟨0, _⟩ => (X 0)^2 - (X 1)^2
  | ⟨1, _⟩ => (X 1)^2 - (X 2)^2
  | ⟨2, _⟩ => (X 0) * (X 1)
  | ⟨3, _⟩ => (X 1) * (X 2)
  | ⟨4, _⟩ => (X 2) * (X 0)

private lemma quadVec_gen5_linIndep (k : Type) [Field k] :
    LinearIndependent k (fun r : Fin 5 => quadVec (gen5 k r)) := by
  classical
  have hXpow : ∀ (u : Fin 3) (d : Fin 3 →₀ ℕ), coeff d ((X u : MvPolynomial (Fin 3) k) ^ 2) =
      if Finsupp.single u 2 = d then 1 else 0 := fun u d => by
    rw [X_pow_eq_monomial, coeff_monomial]
  have hXmul : ∀ (u v : Fin 3) (d : Fin 3 →₀ ℕ),
      coeff d ((X u : MvPolynomial (Fin 3) k) * X v) =
      if Finsupp.single u 1 + Finsupp.single v 1 = d then 1 else 0 := fun u v d => by
    rw [X, X, monomial_mul, one_mul, coeff_monomial]
  have h00 : quadVec (gen5 k 0) 0 = 1 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow, ite_true]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
    ring
  have h10 : quadVec (gen5 k 1) 0 = 0 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this),
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
    ring
  have h20 : quadVec (gen5 k 2) 0 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
  have h30 : quadVec (gen5 k 3) 0 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
  have h40 : quadVec (gen5 k 4) 0 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
  have h01 : quadVec (gen5 k 0) 1 = -1 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow, ite_true]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
    ring
  have h11 : quadVec (gen5 k 1) 1 = 1 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow, ite_true]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this)]
    ring
  have h21 : quadVec (gen5 k 2) 1 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
  have h31 : quadVec (gen5 k 3) 1 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this)]
  have h41 : quadVec (gen5 k 4) 1 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this)]
  have h03 : quadVec (gen5 k 0) 3 = 0 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this),
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
    ring
  have h13 : quadVec (gen5 k 1) 3 = 0 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this),
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
    ring
  have h23 : quadVec (gen5 k 2) 3 = 1 := by
    simp only [quadVec, gen5, mons6, hXmul, ite_true]
  have h33 : quadVec (gen5 k 3) 3 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
  have h43 : quadVec (gen5 k 4) 3 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this)]
  have h04 : quadVec (gen5 k 0) 4 = 0 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this),
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this)]
    ring
  have h14 : quadVec (gen5 k 1) 4 = 0 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this),
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this)]
    ring
  have h24 : quadVec (gen5 k 2) 4 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
  have h34 : quadVec (gen5 k 3) 4 = 1 := by
    simp only [quadVec, gen5, mons6, hXmul, ite_true]
  have h44 : quadVec (gen5 k 4) 4 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
  have h05 : quadVec (gen5 k 0) 5 = 0 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this),
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
    ring
  have h15 : quadVec (gen5 k 1) 5 = 0 := by
    simp only [quadVec, gen5, mons6, coeff_sub, hXpow]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this),
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
    ring
  have h25 : quadVec (gen5 k 2) 5 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this)]
  have h35 : quadVec (gen5 k 3) 5 = 0 := by
    simp only [quadVec, gen5, mons6, hXmul]
    rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]
  have h45 : quadVec (gen5 k 4) 5 = 1 := by
    simp only [quadVec, gen5, mons6, hXmul, ite_true]
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have hsum : ∀ idx : Fin 6, (∑ i : Fin 5, g i * quadVec (gen5 k i) idx) = 0 := by
    intro idx
    have := congrFun hg idx
    simpa [Finset.sum_apply, smul_eq_mul] using this
  have e0 := hsum 0; rw [Fin.sum_univ_five, h00, h10, h20, h30, h40] at e0
  have e1 := hsum 1; rw [Fin.sum_univ_five, h01, h11, h21, h31, h41] at e1
  have e3 := hsum 3; rw [Fin.sum_univ_five, h03, h13, h23, h33, h43] at e3
  have e4 := hsum 4; rw [Fin.sum_univ_five, h04, h14, h24, h34, h44] at e4
  have e5 := hsum 5; rw [Fin.sum_univ_five, h05, h15, h25, h35, h45] at e5
  have hg0 : g 0 = 0 := by linear_combination e0
  have hg1 : g 1 = 0 := by linear_combination e1 + hg0
  have hg2 : g 2 = 0 := by linear_combination e3
  have hg3 : g 3 = 0 := by linear_combination e4
  have hg4 : g 4 = 0 := by linear_combination e5
  fin_cases r
  · exact hg0
  · exact hg1
  · exact hg2
  · exact hg3
  · exact hg4

private noncomputable def linPart {k : Type} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) : Fin n → k :=
  fun i => coeff (Finsupp.single i 1) p

private lemma linPart_C {k : Type} [Field k] {n : ℕ} (r : k) :
    linPart (n := n) (C r) = 0 := by
  ext i
  simp only [linPart, Pi.zero_apply, coeff_C]
  split_ifs with h
  · exfalso
    have := congrArg (fun f : Fin n →₀ ℕ => f i) h
    simp at this
  · rfl

private lemma linPart_add {k : Type} [Field k] {n : ℕ}
    (p q : MvPolynomial (Fin n) k) :
    linPart (p + q) = linPart p + linPart q := by
  ext i; simp [linPart]

private lemma linPart_mul_X {k : Type} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (i : Fin n) :
    linPart (p * X i) = eval 0 p • (Pi.single i (1 : k) : Fin n → k) := by
  classical
  ext j
  simp only [linPart, Pi.smul_apply, smul_eq_mul]
  rw [coeff_single_mul]
  have hX0 : eval 0 (X i : MvPolynomial (Fin n) k) = 0 := by simp
  rw [hX0, mul_zero, add_zero]
  by_cases hj : j = i
  · subst hj
    rw [coeff_X', if_pos rfl, Pi.single_eq_same, mul_one]
  · rw [coeff_X', if_neg (fun h => hj (Finsupp.single_left_injective one_ne_zero h).symm),
      Pi.single_eq_of_ne hj, mul_zero]

private lemma eval_zero_aeval_lin {k : Type} [Field k] {n : ℕ}
    (vX : Fin n → Fin 3 → k) (p : MvPolynomial (Fin n) k) :
    coeff (0 : Fin 3 →₀ ℕ)
      (MvPolynomial.aeval (fun i => C (vX i 0) * X (0 : Fin 3) + C (vX i 1) * X 1 + C (vX i 2) * X 2) p) =
      eval 0 p := by
  let γ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (fun i => C (vX i 0) * X 0 + C (vX i 1) * X 1 + C (vX i 2) * X 2)
  change coeff 0 (γ p) = eval 0 p
  rw [← constantCoeff_eq, ← eval_zero]
  have hγX0 : ∀ i : Fin n, eval 0 (γ (X i)) = 0 := fun i => by
    have hγX : γ (X i) = C (vX i 0) * X 0 + C (vX i 1) * X 1 + C (vX i 2) * X 2 := aeval_X _ i
    rw [hγX, map_add, map_add, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X]
    simp only [Pi.zero_apply, mul_zero, add_zero]
  induction p using MvPolynomial.induction_on with
  | C r =>
    have : γ (C r) = C r := AlgHom.commutes γ r
    rw [this, eval_C, eval_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hγX0 i, eval_X, Pi.zero_apply, mul_zero, mul_zero]

private lemma coeff_single_aeval_lin {k : Type} [Field k] {n : ℕ}
    (vX : Fin n → Fin 3 → k) (p : MvPolynomial (Fin n) k) (u : Fin 3) :
    coeff (Finsupp.single u 1)
      (MvPolynomial.aeval (fun i => C (vX i 0) * X 0 + C (vX i 1) * X 1 + C (vX i 2) * X 2) p) =
      ∑ i : Fin n, linPart p i * vX i u := by
  classical
  let γ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (fun i => C (vX i 0) * X 0 + C (vX i 1) * X 1 + C (vX i 2) * X 2)
  change coeff (Finsupp.single u 1) (γ p) = ∑ i : Fin n, linPart p i * vX i u
  have hγX0 : ∀ i : Fin n, eval 0 (γ (X i)) = 0 := fun i => by
    have hγX : γ (X i) = C (vX i 0) * X 0 + C (vX i 1) * X 1 + C (vX i 2) * X 2 := aeval_X _ i
    rw [hγX, map_add, map_add, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X]
    simp only [Pi.zero_apply, mul_zero, add_zero]
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [linPart_C]
    have : γ (C r) = C r := AlgHom.commutes γ r
    rw [this, coeff_C]
    split_ifs with h
    · exfalso; have := congrArg (fun f : Fin 3 →₀ ℕ => f u) h; simp at this
    · simp
  | add p q hp hq =>
    rw [linPart_add, map_add, coeff_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [add_mul]
  | mul_X p i hp =>
    rw [linPart_mul_X, map_mul, coeff_single_mul, hγX0 i, mul_zero, add_zero]
    have hγp0 : eval 0 (γ p) = eval 0 p := by
      rw [eval_zero, constantCoeff_eq]
      exact eval_zero_aeval_lin vX p
    rw [hγp0]
    have hsum : ∑ j : Fin n, (eval 0 p • (Pi.single i (1 : k) : Fin n → k)) j * vX j u =
        eval 0 p * vX i u := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    congr 1
    have hγX : γ (X i) = C (vX i 0) * X 0 + C (vX i 1) * X 1 + C (vX i 2) * X 2 := aeval_X _ i
    rw [hγX, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_X', coeff_X', coeff_X']
    fin_cases u
    · change vX i 0 * (if Finsupp.single 0 1 = Finsupp.single (0 : Fin 3) 1 then 1 else 0) +
        vX i 1 * (if Finsupp.single 1 1 = Finsupp.single (0 : Fin 3) 1 then 1 else 0) +
        vX i 2 * (if Finsupp.single 2 1 = Finsupp.single (0 : Fin 3) 1 then 1 else 0) = vX i 0
      rw [if_pos rfl, if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this),
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this)]; ring
    · change vX i 0 * (if Finsupp.single 0 1 = Finsupp.single (1 : Fin 3) 1 then 1 else 0) +
        vX i 1 * (if Finsupp.single 1 1 = Finsupp.single (1 : Fin 3) 1 then 1 else 0) +
        vX i 2 * (if Finsupp.single 2 1 = Finsupp.single (1 : Fin 3) 1 then 1 else 0) = vX i 1
      rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this),
        if_pos rfl,
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this)]; ring
    · change vX i 0 * (if Finsupp.single 0 1 = Finsupp.single (2 : Fin 3) 1 then 1 else 0) +
        vX i 1 * (if Finsupp.single 1 1 = Finsupp.single (2 : Fin 3) 1 then 1 else 0) +
        vX i 2 * (if Finsupp.single 2 1 = Finsupp.single (2 : Fin 3) 1 then 1 else 0) = vX i 2
      rw [if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this),
        if_neg (fun h => by have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this),
        if_pos rfl]; ring

private lemma alg5_mul_basis {k : Type} [Field k] (a b : Alg5 k) (u v : Fin 3)
    (ha0 : a.c0 = 0) (hb0 : b.c0 = 0)
    (ha : ![a.c1, a.c2, a.c3] = (Pi.single u (1 : k) : Fin 3 → k))
    (hb : ![b.c1, b.c2, b.c3] = (Pi.single v (1 : k) : Fin 3 → k)) :
    a * b = if u = v then ⟨0, 0, 0, 0, 1⟩ else 0 := by
  have ha1 : a.c1 = (Pi.single u (1 : k) : Fin 3 → k) 0 := congrFun ha 0
  have ha2 : a.c2 = (Pi.single u (1 : k) : Fin 3 → k) 1 := congrFun ha 1
  have ha3 : a.c3 = (Pi.single u (1 : k) : Fin 3 → k) 2 := congrFun ha 2
  have hb1 : b.c1 = (Pi.single v (1 : k) : Fin 3 → k) 0 := congrFun hb 0
  have hb2 : b.c2 = (Pi.single v (1 : k) : Fin 3 → k) 1 := congrFun hb 1
  have hb3 : b.c3 = (Pi.single v (1 : k) : Fin 3 → k) 2 := congrFun hb 2
  fin_cases u <;> fin_cases v <;>
    (ext <;> simp [ha0, hb0, ha1, ha2, ha3, hb1, hb2, hb3])

private lemma no_presentation_len_n {k : Type} [Field k] (n : ℕ)
    (π : MvPolynomial (Fin n) k →ₐ[k] Alg5 k)
    (fs : Fin n → MvPolynomial (Fin n) k)
    (hπ_surj : Function.Surjective π)
    (hπX0 : ∀ i : Fin n, (π (X i)).c0 = 0)
    (hπ_ker : ∀ p, π p = 0 ↔ p ∈ Ideal.span (Set.range fs)) : False := by
  classical
  -- Constant term of π p equals eval 0 p
  have hπ_c0 : ∀ p, (π p).c0 = eval 0 p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      have : π (C r) = algebraMap k (Alg5 k) r := AlgHom.commutes π r
      rw [this, eval_C]; rfl
    | add p q hp hq =>
      rw [map_add, map_add, Alg5.add_c0, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Alg5.mul_c0, hπX0 i, eval_X, Pi.zero_apply, mul_zero, mul_zero]
  -- Linear part map and φ : (Fin n → k) →ₗ[k] (Fin 3 → k)
  let vX (i : Fin n) : Fin 3 → k := ![(π (X i)).c1, (π (X i)).c2, (π (X i)).c3]
  let φ : (Fin n → k) →ₗ[k] (Fin 3 → k) :=
    { toFun := fun v => ∑ i : Fin n, v i • vX i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_smul, Finset.smul_sum] }
  have hπ_lin : ∀ p, ![(π p).c1, (π p).c2, (π p).c3] = φ (linPart p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [linPart_C, map_zero]
      have : π (C r) = algebraMap k (Alg5 k) r := AlgHom.commutes π r
      rw [this]
      ext u; fin_cases u <;> rfl
    | add p q hp hq =>
      rw [linPart_add, map_add, map_add, ← hp, ← hq]
      ext u; fin_cases u <;> rfl
    | mul_X p i hp =>
      rw [linPart_mul_X, map_smul, map_mul]
      have hφi : φ (Pi.single i (1 : k) : Fin n → k) = vX i := by
        simp [φ, Pi.single_apply]
      rw [hφi]
      ext u
      fin_cases u
      · change (π p).c0 * (π (X i)).c1 + (π p).c1 * (π (X i)).c0 = eval 0 p * (π (X i)).c1
        rw [hπ_c0 p, hπX0 i, mul_zero, add_zero]
      · change (π p).c0 * (π (X i)).c2 + (π p).c2 * (π (X i)).c0 = eval 0 p * (π (X i)).c2
        rw [hπ_c0 p, hπX0 i, mul_zero, add_zero]
      · change (π p).c0 * (π (X i)).c3 + (π p).c3 * (π (X i)).c0 = eval 0 p * (π (X i)).c3
        rw [hπ_c0 p, hπX0 i, mul_zero, add_zero]
  -- φ is surjective
  have hφ_surj : Function.Surjective φ := by
    intro w
    obtain ⟨p, hp⟩ := hπ_surj ⟨0, w 0, w 1, w 2, 0⟩
    refine ⟨linPart p, ?_⟩
    rw [← hπ_lin p, hp]
    ext u; fin_cases u <;> rfl
  have hker_φ_dim : Module.finrank k (LinearMap.ker φ) + 3 = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top] at h1
    simp only [Module.finrank_fin_fun] at h1
    omega
  -- Section s : Fin 3 → (Fin n → k) of φ
  have hs_ex : ∀ u : Fin 3, ∃ v : Fin n → k, φ v = (Pi.single u (1 : k) : Fin 3 → k) := fun u =>
    hφ_surj (Pi.single u (1 : k) : Fin 3 → k)
  choose s hs using hs_ex
  -- Define α : k[X,Y,Z] → k[t_1..t_n] and γ : k[t_1..t_n] → k[X,Y,Z]
  let α : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval (fun u => ∑ i : Fin n, C (s u i) * X i)
  let γ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (fun i => C (vX i 0) * X 0 + C (vX i 1) * X 1 + C (vX i 2) * X 2)
  have hγα : ∀ q, γ (α q) = q := by
    have hcomp : γ.comp α = AlgHom.id k _ := by
      apply MvPolynomial.algHom_ext
      intro u
      simp only [AlgHom.comp_apply, AlgHom.id_apply, α, aeval_X, map_sum, map_mul,
        AlgHom.commutes, γ, aeval_C, MvPolynomial.algebraMap_eq]
      have h0 : ∑ i : Fin n, s u i * vX i 0 = (Pi.single u (1 : k) : Fin 3 → k) 0 := by
        simpa [φ, smul_eq_mul] using congrFun (hs u) 0
      have h1 : ∑ i : Fin n, s u i * vX i 1 = (Pi.single u (1 : k) : Fin 3 → k) 1 := by
        simpa [φ, smul_eq_mul] using congrFun (hs u) 1
      have h2 : ∑ i : Fin n, s u i * vX i 2 = (Pi.single u (1 : k) : Fin 3 → k) 2 := by
        simpa [φ, smul_eq_mul] using congrFun (hs u) 2
      have hexp : ∑ i : Fin n, C (s u i) * (C (vX i 0) * X (0 : Fin 3) + C (vX i 1) * X 1 + C (vX i 2) * X 2) =
          C (∑ i : Fin n, s u i * vX i 0) * X (0 : Fin 3) +
          C (∑ i : Fin n, s u i * vX i 1) * X 1 +
          C (∑ i : Fin n, s u i * vX i 2) * X 2 := by
        simp only [map_sum, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hexp, h0, h1, h2]
      fin_cases u
      · change C ((Pi.single (0 : Fin 3) (1 : k) : Fin 3 → k) 0) * X 0 +
          C ((Pi.single (0 : Fin 3) (1 : k) : Fin 3 → k) 1) * X 1 +
          C ((Pi.single (0 : Fin 3) (1 : k) : Fin 3 → k) 2) * X 2 = X (0 : Fin 3)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), map_one, map_zero, one_mul,
          zero_mul, add_zero]
      · change C ((Pi.single (1 : Fin 3) (1 : k) : Fin 3 → k) 0) * X 0 +
          C ((Pi.single (1 : Fin 3) (1 : k) : Fin 3 → k) 1) * X 1 +
          C ((Pi.single (1 : Fin 3) (1 : k) : Fin 3 → k) 2) * X 2 = X (1 : Fin 3)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), map_one, map_zero, one_mul,
          zero_mul, zero_add, add_zero]
      · change C ((Pi.single (2 : Fin 3) (1 : k) : Fin 3 → k) 0) * X 0 +
          C ((Pi.single (2 : Fin 3) (1 : k) : Fin 3 → k) 1) * X 1 +
          C ((Pi.single (2 : Fin 3) (1 : k) : Fin 3 → k) 2) * X 2 = X (2 : Fin 3)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), map_one, map_zero, one_mul,
          zero_mul, zero_add]
    intro q
    exact congrArg (fun f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k => f q) hcomp
  have hαX_eval0 : ∀ u : Fin 3, eval 0 (α (X u)) = 0 := by
    intro u
    rw [show α (X u) = ∑ i : Fin n, C (s u i) * X i from aeval_X _ u, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, eval_X, Pi.zero_apply, mul_zero]
  -- Check π (α (X u))
  have hπαX : ∀ u : Fin 3,
      (π (α (X u))).c0 = 0 ∧
      ![(π (α (X u))).c1, (π (α (X u))).c2, (π (α (X u))).c3] =
        (Pi.single u (1 : k) : Fin 3 → k) := by
    intro u
    have hlinα : linPart (α (X u)) = s u := by
      ext j
      simp only [linPart, α, aeval_X, coeff_sum]
      rw [Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X']; simp
      · intro i _ hij
        rw [coeff_C_mul, coeff_X']
        simp [Finsupp.single_eq_single_iff, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    constructor
    · rw [hπ_c0, hαX_eval0 u]
    · rw [hπ_lin, hlinα, hs u]
  -- Define T_L : (Fin n → k) →ₗ[k] (Fin n → k)
  let T_L : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun v => ∑ j : Fin n, v j • linPart (fs j)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_smul, Finset.smul_sum] }
  have hfs_ker : ∀ j : Fin n, π (fs j) = 0 := fun j =>
    (hπ_ker (fs j)).mpr (Ideal.subset_span ⟨j, rfl⟩)
  have hfs_c0 : ∀ j : Fin n, eval 0 (fs j) = 0 := fun j => by
    rw [← hπ_c0, hfs_ker j]; rfl
  have hlin_sum_fs : ∀ a : Fin n → MvPolynomial (Fin n) k,
      linPart (∑ j : Fin n, a j * fs j) = T_L (fun j => eval 0 (a j)) := by
    intro a
    ext i
    simp only [linPart, coeff_sum, T_L, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_single_mul, hfs_c0 j, mul_zero, add_zero]
  -- Show range T_L = ker φ
  have hrange_TL : LinearMap.range T_L = LinearMap.ker φ := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [T_L, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : φ (linPart (fs j)) = 0 := by
        rw [← hπ_lin, hfs_ker j]; ext u; fin_cases u <;> rfl
      rw [h0, smul_zero]
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      let p : MvPolynomial (Fin n) k := ∑ i : Fin n, C (v i) * X i
      have hlinp : linPart p = v := by
        ext j
        simp only [linPart, p, coeff_sum]
        rw [Finset.sum_eq_single j]
        · rw [coeff_C_mul, coeff_X']; simp
        · intro i _ hij
          rw [coeff_C_mul, coeff_X']
          simp [Finsupp.single_eq_single_iff, hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hpc0 : (π p).c0 = 0 := by
        rw [hπ_c0]
        rw [show p = ∑ i : Fin n, C (v i) * X i from rfl, map_sum]
        refine Finset.sum_eq_zero fun i _ => by rw [map_mul, eval_X, Pi.zero_apply, mul_zero]
      have hpc123 : ![(π p).c1, (π p).c2, (π p).c3] = 0 := by rw [hπ_lin, hlinp, hv]
      let μ : k := (π p).c4
      have hαX0_sq : π (α (X 0 ^ 2)) = ⟨0, 0, 0, 0, 1⟩ := by
        rw [sq, map_mul, map_mul]
        simpa using alg5_mul_basis _ _ 0 0 (hπαX 0).1 (hπαX 0).1 (hπαX 0).2 (hπαX 0).2
      have hsub_ker : π (p - C μ * α (X 0 ^ 2)) = 0 := by
        rw [map_sub, map_mul, hαX0_sq]
        have hCμ : π (C μ) = algebraMap k (Alg5 k) μ := AlgHom.commutes π μ
        rw [hCμ]
        have hc1 : (π p).c1 = 0 := congrFun hpc123 0
        have hc2 : (π p).c2 = 0 := congrFun hpc123 1
        have hc3 : (π p).c3 = 0 := congrFun hpc123 2
        ext
        · change (π p).c0 - μ * 0 = 0; rw [hpc0]; ring
        · change (π p).c1 - (μ * 0 + 0 * 0) = 0; rw [hc1]; ring
        · change (π p).c2 - (μ * 0 + 0 * 0) = 0; rw [hc2]; ring
        · change (π p).c3 - (μ * 0 + 0 * 0) = 0; rw [hc3]; ring
        · change (π p).c4 - (μ * 1 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0; dsimp [μ]; ring
      have hmem : p - C μ * α (X 0 ^ 2) ∈ Ideal.span (Set.range fs) :=
        (hπ_ker _).mp hsub_ker
      rw [Ideal.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨a, ha⟩
      have hlin_sq : linPart (C μ * α (X 0 ^ 2)) = 0 := by
        ext i
        have h2 : eval 0 (α (X 0 ^ 2)) = 0 := by rw [map_pow, map_pow, hαX_eval0 0]; ring
        have h3 : coeff (Finsupp.single i 1) (α (X 0 ^ 2)) = 0 := by
          rw [map_pow, sq, coeff_single_mul, hαX_eval0 0]
          ring
        simp only [linPart, Pi.zero_apply]
        rw [coeff_single_mul, h2, h3]
        ring
      have hlin_eq : v = T_L (fun j => eval 0 (a j)) := by
        have hlin_lhs : linPart (p - C μ * α (X 0 ^ 2)) = v := by
          ext i
          simp only [linPart, coeff_sub]
          have h1 := congrFun hlinp i
          have h2 := congrFun hlin_sq i
          simp only [linPart, Pi.zero_apply] at h1 h2
          rw [h1, h2, sub_zero]
        rw [← hlin_lhs, ← ha, ← hlin_sum_fs a]
      exact ⟨fun j => eval 0 (a j), hlin_eq.symm⟩
  have hker_TL_dim : Module.finrank k (LinearMap.ker T_L) = 3 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T_L
    rw [hrange_TL, Module.finrank_fin_fun] at h1
    omega
  -- Check γ (fs j) has zero degree-0 and degree-1 terms
  have hγ_c0 : ∀ p, coeff 0 (γ p) = eval 0 p := eval_zero_aeval_lin vX
  have hγ_lin : ∀ p (u : Fin 3), coeff (Finsupp.single u 1) (γ p) = (φ (linPart p)) u := fun p u => by
    rw [coeff_single_aeval_lin vX p u]
    simp [φ, smul_eq_mul]
  -- Define T_Q : (Fin n → k) →ₗ[k] (Fin 6 → k)
  let T_Q : (Fin n → k) →ₗ[k] (Fin 6 → k) :=
    { toFun := fun v => ∑ j : Fin n, v j • quadVec (γ (fs j))
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_smul, Finset.smul_sum] }
  have hquad_mem : ∀ q : MvPolynomial (Fin 3) k,
      π (α q) = 0 → linPart (α q) = 0 →
      quadVec q ∈ Submodule.map T_Q (LinearMap.ker T_L) := by
    intro q hπq hlinq
    have hmem : α q ∈ Ideal.span (Set.range fs) := (hπ_ker _).mp hπq
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨a, ha⟩
    have ha' : α q = ∑ j : Fin n, a j * fs j := ha.symm
    let cvec : Fin n → k := fun j => eval 0 (a j)
    have hc_ker : cvec ∈ LinearMap.ker T_L := by
      rw [LinearMap.mem_ker, ← hlin_sum_fs a, ← ha', hlinq]
    refine ⟨cvec, hc_ker, ?_⟩
    ext idx
    have hq_eq : q = ∑ j : Fin n, γ (a j) * γ (fs j) := by
      rw [← hγα q, ha', map_sum]
      refine Finset.sum_congr rfl fun j _ => map_mul γ _ _
    simp only [T_Q, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, quadVec]
    rw [hq_eq, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf0 : coeff 0 (γ (fs j)) = 0 := by rw [hγ_c0, hfs_c0 j]
    have hf1 : ∀ u : Fin 3, coeff (Finsupp.single u 1) (γ (fs j)) = 0 := by
      intro u
      rw [hγ_lin, ← hπ_lin, hfs_ker j]; fin_cases u <;> rfl
    rw [coeff_deg2_mul_of_deg01_zero (γ (a j)) (γ (fs j)) (mons6 idx)
      (mons6_deg idx) hf0 hf1]
    have h0 : eval 0 (γ (a j)) = eval 0 (a j) := by rw [eval_zero, constantCoeff_eq, hγ_c0]
    rw [h0]
  have hlin_mul_αX : ∀ u v : Fin 3, linPart (α (X u * X v)) = 0 := by
    intro u v
    ext i
    simp only [linPart, Pi.zero_apply, map_mul]
    rw [coeff_single_mul, hαX_eval0 u, hαX_eval0 v]
    ring
  have hπ_α_mul : ∀ u v : Fin 3,
      π (α (X u * X v)) = if u = v then ⟨0, 0, 0, 0, 1⟩ else 0 := by
    intro u v
    rw [map_mul, map_mul]
    exact alg5_mul_basis _ _ u v (hπαX u).1 (hπαX v).1 (hπαX u).2 (hπαX v).2
  have hqs_mem : ∀ r : Fin 5,
      quadVec (gen5 k r) ∈ Submodule.map T_Q (LinearMap.ker T_L) := by
    intro r
    have hlin_sub : ∀ (u v : Fin 3), linPart (α ((X u)^2 - (X v)^2)) = 0 := by
      intro u v
      rw [sq, sq, map_sub]
      ext i
      simp only [linPart, Pi.zero_apply, coeff_sub]
      have hu := congrFun (hlin_mul_αX u u) i
      have hv := congrFun (hlin_mul_αX v v) i
      simp only [linPart, Pi.zero_apply] at hu hv
      rw [hu, hv, sub_zero]
    have hπ_sub : ∀ (u v : Fin 3), π (α ((X u)^2 - (X v)^2)) = 0 := by
      intro u v
      rw [sq, sq, map_sub, map_sub, hπ_α_mul u u, hπ_α_mul v v]
      simp
    fin_cases r
    · exact hquad_mem _ (hπ_sub 0 1) (hlin_sub 0 1)
    · exact hquad_mem _ (hπ_sub 1 2) (hlin_sub 1 2)
    · exact hquad_mem _ (by change π (α (X 0 * X 1)) = 0; rw [hπ_α_mul 0 1]; simp) (hlin_mul_αX 0 1)
    · exact hquad_mem _ (by change π (α (X 1 * X 2)) = 0; rw [hπ_α_mul 1 2]; simp) (hlin_mul_αX 1 2)
    · exact hquad_mem _ (by change π (α (X 2 * X 0)) = 0; rw [hπ_α_mul 2 0]; simp) (hlin_mul_αX 2 0)
  let W := Submodule.map T_Q (LinearMap.ker T_L)
  let vecs : Fin 5 → W := fun r => ⟨quadVec (gen5 k r), hqs_mem r⟩
  have hlin_ind : LinearIndependent k vecs := by
    have hcomp : (W.subtype ∘ vecs) = (fun r : Fin 5 => quadVec (gen5 k r)) := rfl
    have hli := quadVec_gen5_linIndep k
    rw [← hcomp] at hli
    exact hli.of_comp W.subtype
  have h5_le : 5 ≤ Module.finrank k W := by
    have := hlin_ind.fintype_card_le_finrank
    simpa using this
  have hW_le : Module.finrank k W ≤ Module.finrank k (LinearMap.ker T_L) :=
    Submodule.finrank_map_le T_Q (LinearMap.ker T_L)
  omega

end FateX44

/--
Let \( k \) be a field, and set \( A = k[X, Y, Z]/(X^2 - Y^2, Y^2 - Z^2, XY, YZ, ZX) \).
Show that \( A \) is not a global complete intersection. -/
theorem quot_x2_sub_y2_y2_sub_z2_xy_yz_zx_not_global_complete_intersection (k : Type) [Field k] :
    ¬ IsGlobalCompleteIntersection k (MvPolynomial (Fin 3) k ⧸ Ideal.span
    ({(X 0)^ 2 - (X 1)^2, (X 1)^2 - (X 2)^2, (X 0) * (X 1), (X 1) * (X 2), (X 2) * (X 0)} :
    Set (MvPolynomial (Fin 3) k))) := by
  classical
  intro hci
  rcases hci.isGlobalCompleteIntersection with ⟨n, rs, ⟨eA⟩, hdim⟩
  have heq : FateX44.Alg5 k ≃ₐ[k] (MvPolynomial (Fin n) k ⧸ Ideal.ofList rs) :=
    (FateX44.targetEquivAlg5 k).symm.trans eA
  have hdimA : ringKrullDim (MvPolynomial (Fin 3) k ⧸ FateX44.targetIdeal k) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv (FateX44.targetEquivAlg5 k).toRingEquiv]
    exact FateX44.alg5_ringKrullDim k
  change ringKrullDim (MvPolynomial (Fin 3) k ⧸ FateX44.targetIdeal k) + (rs.length : WithBot ℕ∞) = n at hdim
  rw [hdimA, zero_add] at hdim
  have hlen : rs.length = n := by exact_mod_cast hdim
  -- Surjective k-algebra hom π₀ : k[t_1..t_n] → Alg5 k with ker π₀ = Ideal.ofList rs
  let π₀ : MvPolynomial (Fin n) k →ₐ[k] FateX44.Alg5 k :=
    heq.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.ofList rs))
  have hπ₀_surj : Function.Surjective π₀ :=
    heq.symm.surjective.comp Ideal.Quotient.mk_surjective
  have hπ₀_ker : ∀ p, π₀ p = 0 ↔ p ∈ Ideal.ofList rs := fun p => by
    simp only [π₀, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
      map_eq_zero_iff _ heq.symm.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  -- Shift variables so that (π (X i)).c0 = 0
  let c : Fin n → k := fun i => (π₀ (X i)).c0
  let shiftFwd : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval (fun i => X i - C (c i))
  let shiftInv : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval (fun i => X i + C (c i))
  have hshift_lr : shiftFwd.comp shiftInv = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [shiftFwd, shiftInv]
  have hshift_rl : shiftInv.comp shiftFwd = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [shiftFwd, shiftInv]
  let shift : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k :=
    AlgEquiv.ofAlgHom shiftFwd shiftInv hshift_lr hshift_rl
  let π : MvPolynomial (Fin n) k →ₐ[k] FateX44.Alg5 k := π₀.comp shift.toAlgHom
  have hπ_surj : Function.Surjective π := hπ₀_surj.comp shift.surjective
  have hπX0 : ∀ i : Fin n, (π (X i)).c0 = 0 := by
    intro i
    have hsh : shift (X i) = X i - C (c i) := by
      change shiftFwd (X i) = X i - C (c i); simp [shiftFwd]
    change (π₀ (shift (X i))).c0 = 0
    rw [hsh, map_sub]
    have hCc : π₀ (C (c i)) = algebraMap k (FateX44.Alg5 k) (c i) := AlgHom.commutes π₀ (c i)
    rw [hCc, FateX44.Alg5.sub_c0]
    change (π₀ (X i)).c0 - c i = 0
    simp [c]
  let fs : Fin n → MvPolynomial (Fin n) k := fun j => shift.symm (rs.get (j.cast hlen.symm))
  have hπ_ker : ∀ p, π p = 0 ↔ p ∈ Ideal.span (Set.range fs) := by
    intro p
    change π₀ (shift p) = 0 ↔ p ∈ Ideal.span (Set.range fs)
    rw [hπ₀_ker]
    have hset : Set.range fs = shift.symm '' {r | r ∈ rs} := by
      ext q
      simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq, fs]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨rs.get (j.cast hlen.symm), List.get_mem _ _, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hr
        exact ⟨idx.cast hlen, by simp⟩
    rw [hset, Ideal.ofList]
    have himg : Ideal.map shift.symm.toRingHom (Ideal.span {r | r ∈ rs}) =
        Ideal.span (shift.symm '' {r | r ∈ rs}) := Ideal.map_span _ _
    rw [← himg]
    constructor
    · intro hmem
      have : shift.symm (shift p) ∈ Ideal.map shift.symm.toRingHom (Ideal.span {r | r ∈ rs}) :=
        Ideal.mem_map_of_mem _ hmem
      simpa using this
    · intro hmem
      have h1 : shift p ∈ Ideal.map shift.toRingHom
          (Ideal.map shift.symm.toRingHom (Ideal.span {r | r ∈ rs})) :=
        Ideal.mem_map_of_mem _ hmem
      rw [Ideal.map_map] at h1
      have hcomp : shift.toRingHom.comp shift.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => shift.apply_symm_apply x
      rw [hcomp, Ideal.map_id] at h1
      exact h1
  exact FateX44.no_presentation_len_n n π fs hπ_surj hπX0 hπ_ker
