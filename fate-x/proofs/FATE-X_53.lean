import Mathlib

open IsLocalRing ModuleCat CategoryTheory MvPolynomial

instance (R : Type) [CommRing R] : CategoryTheory.HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)

/-- A Noetherian local ring $R$ is a Gorenstein ring if $\mathrm{inj}.\dim_R R < +\infty$. -/
class IsGorensteinLocalRing (R : Type) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R where
  injDim_le_infity :
    ∃ n : ℕ, ∀ i : ℕ, n ≤ i →
    Subsingleton (Abelian.Ext.{0} (of.{0} R (ResidueField R)) (of.{0} R R) i)

/-- A Noetherian ring is a Gorenstein ring if its localization at every maximal ideal is a
  Gorenstein local ring. -/
class IsGorensteinRing (R : Type) [CommRing R] : Prop extends IsNoetherianRing R where
  localization_maximal_isGorensteinLocalRing :
    ∀ m : Ideal R, (_ : m.IsMaximal) → IsGorensteinLocalRing (Localization.AtPrime m)

namespace FATE53

@[ext]
private structure A5 (k : Type) where
  c0 : k
  c1 : k
  c2 : k
  c3 : k
  c4 : k

noncomputable section RingInst
variable {k : Type} [Field k]

private instance : Zero (A5 k) := ⟨⟨0, 0, 0, 0, 0⟩⟩
private instance : One (A5 k) := ⟨⟨1, 0, 0, 0, 0⟩⟩
private instance : Add (A5 k) :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩⟩
private instance : Neg (A5 k) :=
  ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩⟩
private instance : Sub (A5 k) :=
  ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩⟩
private instance : Mul (A5 k) :=
  ⟨fun a b => ⟨
    a.c0 * b.c0,
    a.c0 * b.c1 + a.c1 * b.c0,
    a.c0 * b.c2 + a.c2 * b.c0,
    a.c0 * b.c3 + a.c3 * b.c0,
    a.c0 * b.c4 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 + a.c4 * b.c0⟩⟩

@[simp] private lemma zero_c0 : (0 : A5 k).c0 = 0 := rfl
@[simp] private lemma zero_c1 : (0 : A5 k).c1 = 0 := rfl
@[simp] private lemma zero_c2 : (0 : A5 k).c2 = 0 := rfl
@[simp] private lemma zero_c3 : (0 : A5 k).c3 = 0 := rfl
@[simp] private lemma zero_c4 : (0 : A5 k).c4 = 0 := rfl
@[simp] private lemma one_c0 : (1 : A5 k).c0 = 1 := rfl
@[simp] private lemma one_c1 : (1 : A5 k).c1 = 0 := rfl
@[simp] private lemma one_c2 : (1 : A5 k).c2 = 0 := rfl
@[simp] private lemma one_c3 : (1 : A5 k).c3 = 0 := rfl
@[simp] private lemma one_c4 : (1 : A5 k).c4 = 0 := rfl
@[simp] private lemma add_c0 (a b : A5 k) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private lemma add_c1 (a b : A5 k) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private lemma add_c2 (a b : A5 k) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] private lemma add_c3 (a b : A5 k) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] private lemma add_c4 (a b : A5 k) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] private lemma neg_c0 (a : A5 k) : (-a).c0 = -a.c0 := rfl
@[simp] private lemma neg_c1 (a : A5 k) : (-a).c1 = -a.c1 := rfl
@[simp] private lemma neg_c2 (a : A5 k) : (-a).c2 = -a.c2 := rfl
@[simp] private lemma neg_c3 (a : A5 k) : (-a).c3 = -a.c3 := rfl
@[simp] private lemma neg_c4 (a : A5 k) : (-a).c4 = -a.c4 := rfl
@[simp] private lemma sub_c0 (a b : A5 k) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] private lemma sub_c1 (a b : A5 k) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] private lemma sub_c2 (a b : A5 k) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] private lemma sub_c3 (a b : A5 k) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] private lemma sub_c4 (a b : A5 k) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] private lemma mul_c0 (a b : A5 k) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] private lemma mul_c1 (a b : A5 k) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] private lemma mul_c2 (a b : A5 k) : (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 := rfl
@[simp] private lemma mul_c3 (a b : A5 k) : (a * b).c3 = a.c0 * b.c3 + a.c3 * b.c0 := rfl
@[simp] private lemma mul_c4 (a b : A5 k) :
    (a * b).c4 = a.c0 * b.c4 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 + a.c4 * b.c0 := rfl

private instance : CommRing (A5 k) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4] <;> ring
  one_mul a := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4,
      one_c0, one_c1, one_c2, one_c3, one_c4] <;> ring
  mul_one a := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4,
      one_c0, one_c1, one_c2, one_c3, one_c4] <;> ring
  left_distrib a b c := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4,
      add_c0, add_c1, add_c2, add_c3, add_c4] <;> ring
  right_distrib a b c := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4,
      add_c0, add_c1, add_c2, add_c3, add_c4] <;> ring
  zero_mul a := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4,
      zero_c0, zero_c1, zero_c2, zero_c3, zero_c4] <;> ring
  mul_zero a := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4,
      zero_c0, zero_c1, zero_c2, zero_c3, zero_c4] <;> ring
  mul_comm a b := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4] <;> ring

private instance : SMul k (A5 k) :=
  ⟨fun r a => ⟨r * a.c0, r * a.c1, r * a.c2, r * a.c3, r * a.c4⟩⟩

@[simp] private lemma smul_c0 (r : k) (a : A5 k) : (r • a).c0 = r * a.c0 := rfl
@[simp] private lemma smul_c1 (r : k) (a : A5 k) : (r • a).c1 = r * a.c1 := rfl
@[simp] private lemma smul_c2 (r : k) (a : A5 k) : (r • a).c2 = r * a.c2 := rfl
@[simp] private lemma smul_c3 (r : k) (a : A5 k) : (r • a).c3 = r * a.c3 := rfl
@[simp] private lemma smul_c4 (r : k) (a : A5 k) : (r • a).c4 = r * a.c4 := rfl

private instance : Algebra k (A5 k) where
  algebraMap := {
    toFun := fun r => ⟨r, 0, 0, 0, 0⟩
    map_one' := rfl
    map_mul' := fun x y => by ext <;> simp
    map_zero' := rfl
    map_add' := fun x y => by ext <;> simp
  }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by ext <;> simp

private def e1 : A5 k := ⟨0, 1, 0, 0, 0⟩
private def e2 : A5 k := ⟨0, 0, 1, 0, 0⟩
private def e3 : A5 k := ⟨0, 0, 0, 1, 0⟩
private def e4 : A5 k := ⟨0, 0, 0, 0, 1⟩

private lemma a5_decomp (a : A5 k) :
    a = a.c0 • (1 : A5 k) + a.c1 • e1 + a.c2 • e2 + a.c3 • e3 + a.c4 • e4 := by
  ext <;> simp [e1, e2, e3, e4]

private lemma a5_isUnit_iff (a : A5 k) : IsUnit a ↔ a.c0 ≠ 0 := by
  constructor
  · rintro ⟨⟨a, b, hab, _⟩, rfl⟩ h0
    have h0' : a.c0 = 0 := h0
    have h1 : (a * b).c0 = (1 : A5 k).c0 := congrArg A5.c0 hab
    rw [mul_c0, one_c0, h0', zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    let u := a.c0⁻¹
    let b : A5 k := ⟨u, -(u^2 * a.c1), -(u^2 * a.c2), -(u^2 * a.c3),
      -(u^2 * a.c4) + u^3 * (a.c1^2 + a.c2^2 + a.c3^2)⟩
    have hu : a.c0 * u = 1 := mul_inv_cancel₀ h0
    refine ⟨⟨a, b, ?_, ?_⟩, rfl⟩
    · ext
      · simp only [mul_c0, one_c0, b]; exact hu
      · simp only [mul_c1, one_c1, b]; linear_combination -a.c1 * u * hu
      · simp only [mul_c2, one_c2, b]; linear_combination -a.c2 * u * hu
      · simp only [mul_c3, one_c3, b]; linear_combination -a.c3 * u * hu
      · simp only [mul_c4, one_c4, b]
        linear_combination (-a.c4 * u + (a.c1 ^ 2 + a.c2 ^ 2 + a.c3 ^ 2) * u ^ 2) * hu
    · ext
      · simp only [mul_c0, one_c0, b]; rw [mul_comm]; exact hu
      · simp only [mul_c1, one_c1, b]; linear_combination -a.c1 * u * hu
      · simp only [mul_c2, one_c2, b]; linear_combination -a.c2 * u * hu
      · simp only [mul_c3, one_c3, b]; linear_combination -a.c3 * u * hu
      · simp only [mul_c4, one_c4, b]
        linear_combination (-a.c4 * u + (a.c1 ^ 2 + a.c2 ^ 2 + a.c3 ^ 2) * u ^ 2) * hu

private instance : Nontrivial (A5 k) :=
  ⟨⟨1, 0, fun h => one_ne_zero (congrArg A5.c0 h)⟩⟩

private instance : IsLocalRing (A5 k) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rw [a5_isUnit_iff, a5_isUnit_iff]
    by_cases h : a.c0 = 0
    · right; simp [h]
    · left; exact h

private lemma isLocalRing_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] (e : R ≃+* S) : IsLocalRing S := by
  haveI : Nontrivial S := ⟨⟨e 1, e 0, fun h => one_ne_zero (e.injective h)⟩⟩
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro s
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e.symm s) with h | h
  · left
    have h1 := h.map e.toMonoidHom
    simpa using h1
  · right
    have h1 := h.map e.toMonoidHom
    simpa [map_sub, map_one] using h1

private def toFin5 : A5 k ≃ₗ[k] (Fin 5 → k) where
  toFun a i := match i with
    | 0 => a.c0 | 1 => a.c1 | 2 => a.c2 | 3 => a.c3 | 4 => a.c4
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4⟩
  left_inv a := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' r a := by ext i; fin_cases i <;> rfl

private instance : IsNoetherian k (A5 k) :=
  isNoetherian_of_linearEquiv toFin5.symm

private instance : IsNoetherianRing (A5 k) :=
  isNoetherian_of_tower k (inferInstance : IsNoetherian k (A5 k))

private def lam : A5 k →ₗ[k] k where
  toFun a := a.c4
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma a5_baer : Module.Baer (A5 k) (A5 k) := by
  intro J g
  let Jk : Submodule k (A5 k) := J.restrictScalars k
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl Jk
  let proj : A5 k →ₗ[k] Jk := Jk.linearProjOfIsCompl K hK
  let gk : Jk →ₗ[k] A5 k := g.restrictScalars k
  let ψ : A5 k →ₗ[k] k := lam.comp (gk.comp proj)
  have hψ : ∀ (u : A5 k) (hu : u ∈ J), ψ u = (g ⟨u, hu⟩).c4 := by
    intro u hu
    change (g ⟨(proj u).1, (proj u).2⟩).c4 = (g ⟨u, hu⟩).c4
    have hp : proj u = ⟨u, hu⟩ := Submodule.linearProjOfIsCompl_apply_left hK ⟨u, hu⟩
    rw [hp]
  let a : A5 k := ⟨ψ e4, ψ e1, ψ e2, ψ e3, ψ 1⟩
  refine ⟨LinearMap.mulRight (A5 k) a, fun u hu => ?_⟩
  change u * a = g ⟨u, hu⟩
  set b := g ⟨u, hu⟩
  have hmul : ∀ v : A5 k, (v * b).c4 = ψ (v * u) := by
    intro v
    have hvu : v * u ∈ J := J.mul_mem_left v hu
    rw [hψ (v * u) hvu]
    have hgb : g ⟨v * u, hvu⟩ = v • g ⟨u, hu⟩ := by
      simpa [smul_eq_mul] using g.map_smul v ⟨u, hu⟩
    rw [hgb]
    rfl
  ext
  · have h := hmul e4
    have h1 : (e4 * b).c4 = b.c0 := by simp [e4]
    have h2 : e4 * u = u.c0 • e4 := by ext <;> simp [e4]
    rw [h1, h2, map_smul] at h
    simpa [a] using h.symm
  · have h := hmul e1
    have h1 : (e1 * b).c4 = b.c1 := by simp [e1]
    have h2 : e1 * u = u.c0 • e1 + u.c1 • e4 := by ext <;> simp [e1, e4]
    rw [h1, h2, map_add, map_smul, map_smul] at h
    simpa [a] using h.symm
  · have h := hmul e2
    have h1 : (e2 * b).c4 = b.c2 := by simp [e2]
    have h2 : e2 * u = u.c0 • e2 + u.c2 • e4 := by ext <;> simp [e2, e4]
    rw [h1, h2, map_add, map_smul, map_smul] at h
    simpa [a] using h.symm
  · have h := hmul e3
    have h1 : (e3 * b).c4 = b.c3 := by simp [e3]
    have h2 : e3 * u = u.c0 • e3 + u.c3 • e4 := by ext <;> simp [e3, e4]
    rw [h1, h2, map_add, map_smul, map_smul] at h
    simpa [a] using h.symm
  · have h := hmul 1
    have h1 : ((1 : A5 k) * b).c4 = b.c4 := by simp
    have h2 : (1 : A5 k) * u =
        u.c0 • (1 : A5 k) + u.c1 • e1 + u.c2 • e2 + u.c3 • e3 + u.c4 • e4 := by
      rw [one_mul]; exact a5_decomp u
    rw [h1, h2, map_add, map_add, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul, map_smul] at h
    simpa [a, mul_comm, add_assoc, add_left_comm, add_comm] using h.symm

private abbrev I5 (k : Type) [Field k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span ({(X 0)^2 - (X 1)^2, (X 1)^2 - (X 2)^2,
    (X 0) * (X 1), (X 1) * (X 2), (X 2) * (X 0)} : Set (MvPolynomial (Fin 3) k))

private abbrev Q5 (k : Type) [Field k] := MvPolynomial (Fin 3) k ⧸ I5 k

private def evalHom (k : Type) [Field k] : MvPolynomial (Fin 3) k →ₐ[k] A5 k :=
  MvPolynomial.aeval ![e1, e2, e3]

private lemma evalHom_ker_le : I5 k ≤ RingHom.ker (evalHom k).toRingHom := by
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    (change evalHom k _ = 0; simp [evalHom, e1, e2, e3]; ext <;> simp [pow_two])

private def quotToA5 (k : Type) [Field k] : Q5 k →+* A5 k :=
  Ideal.Quotient.lift (I5 k) (evalHom k).toRingHom (fun _ ha => evalHom_ker_le ha)

private def a5ToQuot (k : Type) [Field k] (a : A5 k) : Q5 k :=
  Ideal.Quotient.mk (I5 k)
    (C a.c0 + C a.c1 * X 0 + C a.c2 * X 1 + C a.c3 * X 2 + C a.c4 * (X 0) ^ 2)

private lemma a5ToQuot_add (a b : A5 k) : a5ToQuot k (a + b) = a5ToQuot k a + a5ToQuot k b := by
  unfold a5ToQuot
  rw [← (Ideal.Quotient.mk (I5 k)).map_add]
  congr 1
  simp only [add_c0, add_c1, add_c2, add_c3, add_c4, RingHom.map_add]
  ring

private lemma a5ToQuot_zero : a5ToQuot k 0 = 0 := by
  unfold a5ToQuot
  simp only [zero_c0, zero_c1, zero_c2, zero_c3, zero_c4, RingHom.map_zero, zero_mul, add_zero]

private lemma quotToA5_a5ToQuot (a : A5 k) : quotToA5 k (a5ToQuot k a) = a := by
  simp only [quotToA5, a5ToQuot, Ideal.Quotient.lift_mk]
  change evalHom k _ = a
  simp only [evalHom, map_add, map_mul, map_pow, aeval_C, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ext <;> simp [e1, e2, e3, pow_two, Algebra.algebraMap_eq_smul_one]

private lemma mk_eq_zero_of_mem {p : MvPolynomial (Fin 3) k} (hp : p ∈ I5 k) :
    Ideal.Quotient.mk (I5 k) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr hp

private lemma q_x0_x1 : Ideal.Quotient.mk (I5 k) (X 0) * Ideal.Quotient.mk (I5 k) (X 1) = 0 := by
  rw [← (Ideal.Quotient.mk (I5 k)).map_mul]; exact mk_eq_zero_of_mem (Ideal.subset_span (by simp))

private lemma q_x1_x2 : Ideal.Quotient.mk (I5 k) (X 1) * Ideal.Quotient.mk (I5 k) (X 2) = 0 := by
  rw [← (Ideal.Quotient.mk (I5 k)).map_mul]; exact mk_eq_zero_of_mem (Ideal.subset_span (by simp))

private lemma q_x2_x0 : Ideal.Quotient.mk (I5 k) (X 2) * Ideal.Quotient.mk (I5 k) (X 0) = 0 := by
  rw [← (Ideal.Quotient.mk (I5 k)).map_mul]; exact mk_eq_zero_of_mem (Ideal.subset_span (by simp))

private lemma q_x0_sq_eq_x1_sq :
    (Ideal.Quotient.mk (I5 k) (X 0)) ^ 2 = (Ideal.Quotient.mk (I5 k) (X 1)) ^ 2 := by
  rw [← sub_eq_zero, ← (Ideal.Quotient.mk (I5 k)).map_pow, ← (Ideal.Quotient.mk (I5 k)).map_pow,
    ← (Ideal.Quotient.mk (I5 k)).map_sub]
  exact mk_eq_zero_of_mem (Ideal.subset_span (by simp))

private lemma q_x1_sq_eq_x2_sq :
    (Ideal.Quotient.mk (I5 k) (X 1)) ^ 2 = (Ideal.Quotient.mk (I5 k) (X 2)) ^ 2 := by
  rw [← sub_eq_zero, ← (Ideal.Quotient.mk (I5 k)).map_pow, ← (Ideal.Quotient.mk (I5 k)).map_pow,
    ← (Ideal.Quotient.mk (I5 k)).map_sub]
  exact mk_eq_zero_of_mem (Ideal.subset_span (by simp))

private lemma q_x0_cube : (Ideal.Quotient.mk (I5 k) (X 0)) ^ 3 = 0 := by
  calc (Ideal.Quotient.mk (I5 k) (X 0)) ^ 3
      = Ideal.Quotient.mk (I5 k) (X 0) * (Ideal.Quotient.mk (I5 k) (X 0)) ^ 2 := by ring
    _ = Ideal.Quotient.mk (I5 k) (X 0) * (Ideal.Quotient.mk (I5 k) (X 1)) ^ 2 := by
        rw [q_x0_sq_eq_x1_sq]
    _ = (Ideal.Quotient.mk (I5 k) (X 0) * Ideal.Quotient.mk (I5 k) (X 1)) *
        Ideal.Quotient.mk (I5 k) (X 1) := by ring
    _ = 0 := by rw [q_x0_x1, zero_mul]

private lemma q_x1_cube : (Ideal.Quotient.mk (I5 k) (X 1)) ^ 3 = 0 := by
  calc (Ideal.Quotient.mk (I5 k) (X 1)) ^ 3
      = Ideal.Quotient.mk (I5 k) (X 1) * (Ideal.Quotient.mk (I5 k) (X 1)) ^ 2 := by ring
    _ = Ideal.Quotient.mk (I5 k) (X 1) * (Ideal.Quotient.mk (I5 k) (X 2)) ^ 2 := by
        rw [q_x1_sq_eq_x2_sq]
    _ = (Ideal.Quotient.mk (I5 k) (X 1) * Ideal.Quotient.mk (I5 k) (X 2)) *
        Ideal.Quotient.mk (I5 k) (X 2) := by ring
    _ = 0 := by rw [q_x1_x2, zero_mul]

private lemma q_x2_cube : (Ideal.Quotient.mk (I5 k) (X 2)) ^ 3 = 0 := by
  calc (Ideal.Quotient.mk (I5 k) (X 2)) ^ 3
      = Ideal.Quotient.mk (I5 k) (X 2) * (Ideal.Quotient.mk (I5 k) (X 2)) ^ 2 := by ring
    _ = Ideal.Quotient.mk (I5 k) (X 2) * (Ideal.Quotient.mk (I5 k) (X 0)) ^ 2 := by
        rw [← q_x1_sq_eq_x2_sq, ← q_x0_sq_eq_x1_sq]
    _ = (Ideal.Quotient.mk (I5 k) (X 2) * Ideal.Quotient.mk (I5 k) (X 0)) *
        Ideal.Quotient.mk (I5 k) (X 0) := by ring
    _ = 0 := by rw [q_x2_x0, zero_mul]

private lemma hevalC (c : k) :
    quotToA5 k (Ideal.Quotient.mk (I5 k) (C c)) = ⟨c, 0, 0, 0, 0⟩ := by
  simp only [quotToA5, Ideal.Quotient.lift_mk]; change evalHom k (C c) = _; simp [evalHom]; rfl

private lemma heval0 : quotToA5 k (Ideal.Quotient.mk (I5 k) (X 0)) = e1 := by
  simp only [quotToA5, Ideal.Quotient.lift_mk]; change evalHom k (X 0) = _; simp [evalHom]

private lemma heval1 : quotToA5 k (Ideal.Quotient.mk (I5 k) (X 1)) = e2 := by
  simp only [quotToA5, Ideal.Quotient.lift_mk]; change evalHom k (X 1) = _; simp [evalHom]

private lemma heval2 : quotToA5 k (Ideal.Quotient.mk (I5 k) (X 2)) = e3 := by
  simp only [quotToA5, Ideal.Quotient.lift_mk]; change evalHom k (X 2) = _; simp [evalHom]

private lemma rt_C (c : k) :
    a5ToQuot k (quotToA5 k (Ideal.Quotient.mk (I5 k) (C c))) = Ideal.Quotient.mk (I5 k) (C c) := by
  rw [hevalC]; unfold a5ToQuot; simp only [C_0, zero_mul, add_zero]

private lemma rt_X0 (c : k) :
    a5ToQuot k (quotToA5 k (Ideal.Quotient.mk (I5 k) (C c * X 0))) =
      Ideal.Quotient.mk (I5 k) (C c * X 0) := by
  rw [(Ideal.Quotient.mk (I5 k)).map_mul, (quotToA5 k).map_mul, hevalC, heval0]
  have hv : (⟨c, 0, 0, 0, 0⟩ : A5 k) * e1 = ⟨0, c, 0, 0, 0⟩ := by ext <;> simp [e1]
  rw [hv]; unfold a5ToQuot; simp only [C_0, zero_mul, zero_add, add_zero, (Ideal.Quotient.mk (I5 k)).map_mul]

private lemma rt_X0_sq (c : k) :
    a5ToQuot k (quotToA5 k (Ideal.Quotient.mk (I5 k) (C c * (X 0) ^ 2))) =
      Ideal.Quotient.mk (I5 k) (C c * (X 0) ^ 2) := by
  rw [(Ideal.Quotient.mk (I5 k)).map_mul, (Ideal.Quotient.mk (I5 k)).map_pow,
    (quotToA5 k).map_mul, (quotToA5 k).map_pow, hevalC, heval0]
  have hv : (⟨c, 0, 0, 0, 0⟩ : A5 k) * e1 ^ 2 = ⟨0, 0, 0, 0, c⟩ := by ext <;> simp [e1, pow_two]
  rw [hv]; unfold a5ToQuot
  simp only [C_0, zero_mul, zero_add, add_zero, (Ideal.Quotient.mk (I5 k)).map_mul,
    (Ideal.Quotient.mk (I5 k)).map_pow]

private lemma rt_X1 (c : k) :
    a5ToQuot k (quotToA5 k (Ideal.Quotient.mk (I5 k) (C c * X 1))) =
      Ideal.Quotient.mk (I5 k) (C c * X 1) := by
  rw [(Ideal.Quotient.mk (I5 k)).map_mul, (quotToA5 k).map_mul, hevalC, heval1]
  have hv : (⟨c, 0, 0, 0, 0⟩ : A5 k) * e2 = ⟨0, 0, c, 0, 0⟩ := by ext <;> simp [e2]
  rw [hv]; unfold a5ToQuot; simp only [C_0, zero_mul, zero_add, add_zero, (Ideal.Quotient.mk (I5 k)).map_mul]

private lemma rt_X1_sq (c : k) :
    a5ToQuot k (quotToA5 k (Ideal.Quotient.mk (I5 k) (C c * (X 1) ^ 2))) =
      Ideal.Quotient.mk (I5 k) (C c * (X 1) ^ 2) := by
  rw [(Ideal.Quotient.mk (I5 k)).map_mul, (Ideal.Quotient.mk (I5 k)).map_pow,
    (quotToA5 k).map_mul, (quotToA5 k).map_pow, hevalC, heval1]
  have hv : (⟨c, 0, 0, 0, 0⟩ : A5 k) * e2 ^ 2 = ⟨0, 0, 0, 0, c⟩ := by ext <;> simp [e2, pow_two]
  rw [hv]; unfold a5ToQuot
  simp only [C_0, zero_mul, zero_add, add_zero, (Ideal.Quotient.mk (I5 k)).map_mul,
    (Ideal.Quotient.mk (I5 k)).map_pow]
  exact congrArg (Ideal.Quotient.mk (I5 k) (C c) * ·) q_x0_sq_eq_x1_sq

private lemma rt_X2 (c : k) :
    a5ToQuot k (quotToA5 k (Ideal.Quotient.mk (I5 k) (C c * X 2))) =
      Ideal.Quotient.mk (I5 k) (C c * X 2) := by
  rw [(Ideal.Quotient.mk (I5 k)).map_mul, (quotToA5 k).map_mul, hevalC, heval2]
  have hv : (⟨c, 0, 0, 0, 0⟩ : A5 k) * e3 = ⟨0, 0, 0, c, 0⟩ := by ext <;> simp [e3]
  rw [hv]; unfold a5ToQuot; simp only [C_0, zero_mul, zero_add, add_zero, (Ideal.Quotient.mk (I5 k)).map_mul]

private lemma rt_X2_sq (c : k) :
    a5ToQuot k (quotToA5 k (Ideal.Quotient.mk (I5 k) (C c * (X 2) ^ 2))) =
      Ideal.Quotient.mk (I5 k) (C c * (X 2) ^ 2) := by
  rw [(Ideal.Quotient.mk (I5 k)).map_mul, (Ideal.Quotient.mk (I5 k)).map_pow,
    (quotToA5 k).map_mul, (quotToA5 k).map_pow, hevalC, heval2]
  have hv : (⟨c, 0, 0, 0, 0⟩ : A5 k) * e3 ^ 2 = ⟨0, 0, 0, 0, c⟩ := by ext <;> simp [e3, pow_two]
  rw [hv]; unfold a5ToQuot
  simp only [C_0, zero_mul, zero_add, add_zero, (Ideal.Quotient.mk (I5 k)).map_mul,
    (Ideal.Quotient.mk (I5 k)).map_pow]
  exact congrArg (Ideal.Quotient.mk (I5 k) (C c) * ·) (q_x0_sq_eq_x1_sq.trans q_x1_sq_eq_x2_sq)

private lemma a5ToQuot_quotToA5_monomial (d : Fin 3 →₀ ℕ) (c : k) :
    a5ToQuot k (quotToA5 k (Ideal.Quotient.mk (I5 k) (monomial d c))) =
      Ideal.Quotient.mk (I5 k) (monomial d c) := by
  let π := Ideal.Quotient.mk (I5 k)
  have hm : monomial d c = C c * (X 0) ^ (d 0) * (X 1) ^ (d 1) * (X 2) ^ (d 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_three, mul_assoc]
  change a5ToQuot k (quotToA5 k (π (monomial d c))) = π (monomial d c)
  rw [hm]
  set q0 := π (X 0)
  set q1 := π (X 1)
  set q2 := π (X 2)
  have hzero : ∀ (x : Q5 k), x = 0 → a5ToQuot k (quotToA5 k x) = x := fun x hx => by
    rw [hx, (quotToA5 k).map_zero, a5ToQuot_zero]
  by_cases h0 : 3 ≤ d 0
  · apply hzero
    obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le h0
    simp only [RingHom.map_mul, RingHom.map_pow, hm', pow_add]
    have hcube : q0 ^ 3 = 0 := q_x0_cube
    rw [hcube, zero_mul, mul_zero, zero_mul, zero_mul]
  by_cases h1 : 3 ≤ d 1
  · apply hzero
    obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le h1
    simp only [RingHom.map_mul, RingHom.map_pow, hm', pow_add]
    have hcube : q1 ^ 3 = 0 := q_x1_cube
    rw [hcube, zero_mul, mul_zero, zero_mul]
  by_cases h2 : 3 ≤ d 2
  · apply hzero
    obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le h2
    simp only [RingHom.map_mul, RingHom.map_pow, hm', pow_add]
    have hcube : q2 ^ 3 = 0 := q_x2_cube
    rw [hcube, zero_mul, mul_zero]
  by_cases h01 : 1 ≤ d 0 ∧ 1 ≤ d 1
  · apply hzero
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le h01.1
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le h01.2
    simp only [RingHom.map_mul, RingHom.map_pow, ha', hb']
    have hmul : q0 ^ (1 + a') * q1 ^ (1 + b') = 0 := by
      rw [pow_add, pow_add, pow_one, pow_one, mul_mul_mul_comm, q_x0_x1, zero_mul]
    rw [mul_assoc (π (C c)), hmul, mul_zero, zero_mul]
  by_cases h12 : 1 ≤ d 1 ∧ 1 ≤ d 2
  · apply hzero
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le h12.1
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le h12.2
    simp only [RingHom.map_mul, RingHom.map_pow, ha', hb']
    have hmul : q1 ^ (1 + a') * q2 ^ (1 + b') = 0 := by
      rw [pow_add, pow_add, pow_one, pow_one, mul_mul_mul_comm, q_x1_x2, zero_mul]
    rw [mul_assoc (π (C c) * q0 ^ d 0), hmul, mul_zero]
  by_cases h02 : 1 ≤ d 0 ∧ 1 ≤ d 2
  · apply hzero
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le h02.1
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le h02.2
    simp only [RingHom.map_mul, RingHom.map_pow, ha', hb']
    have hmul : q0 ^ (1 + a') * q2 ^ (1 + b') = 0 := by
      rw [pow_add, pow_add, pow_one, pow_one, mul_mul_mul_comm, mul_comm q0 q2, q_x2_x0, zero_mul]
    rw [mul_right_comm (π (C c) * q0 ^ (1 + a')) (q1 ^ d 1),
        mul_assoc (π (C c)), hmul, mul_zero, zero_mul]
  have hcases :
      (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) ∨
      (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨
      (d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 0) ∨
      (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
      (d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 0) ∨
      (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) ∨
      (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 2) := by
    match ha : d 0, hb : d 1, hc : d 2 with
    | 0, 0, 0 => exact Or.inl ⟨rfl, rfl, rfl⟩
    | 1, 0, 0 => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | 2, 0, 0 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | 0, 1, 0 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    | 0, 2, 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    | 0, 0, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
    | 0, 0, 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
    | n + 3, _, _ => exfalso; exact h0 (by omega)
    | _, n + 3, _ => exfalso; exact h1 (by omega)
    | _, _, n + 3 => exfalso; exact h2 (by omega)
    | a + 1, b + 1, _ => exfalso; exact h01 ⟨by omega, by omega⟩
    | _, b + 1, e + 1 => exfalso; exact h12 ⟨by omega, by omega⟩
    | a + 1, _, e + 1 => exfalso; exact h02 ⟨by omega, by omega⟩
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rw [ha, hb, hc, pow_zero, pow_zero, pow_zero, mul_one, mul_one, mul_one]; exact rt_C c
  · rw [ha, hb, hc, pow_one, pow_zero, pow_zero, mul_one, mul_one]; exact rt_X0 c
  · rw [ha, hb, hc, pow_zero, pow_zero, mul_one, mul_one]; exact rt_X0_sq c
  · rw [ha, hb, hc, pow_zero, pow_one, pow_zero, mul_one, mul_one]; exact rt_X1 c
  · rw [ha, hb, hc, pow_zero, pow_zero, mul_one, mul_one]; exact rt_X1_sq c
  · rw [ha, hb, hc, pow_zero, pow_zero, pow_one, mul_one, mul_one]; exact rt_X2 c
  · rw [ha, hb, hc, pow_zero, pow_zero, mul_one, mul_one]; exact rt_X2_sq c

private lemma a5ToQuot_quotToA5 (x : Q5 k) : a5ToQuot k (quotToA5 k x) = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on' with
  | monomial d c => exact a5ToQuot_quotToA5_monomial d c
  | add p q hp hq =>
    rw [(Ideal.Quotient.mk (I5 k)).map_add, (quotToA5 k).map_add, a5ToQuot_add, hp, hq]

private def quotEquivA5 (k : Type) [Field k] : Q5 k ≃+* A5 k :=
  RingEquiv.ofBijective (quotToA5 k)
    ⟨Function.LeftInverse.injective (a5ToQuot_quotToA5 (k := k)),
     Function.RightInverse.surjective (quotToA5_a5ToQuot (k := k))⟩

private lemma baer_of_ringEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (hR : Module.Baer R R) : Module.Baer S S := by
  intro J g
  let I : Ideal R := J.comap e.toRingHom
  let gR : I →ₗ[R] R := {
    toFun := fun x => e.symm (g ⟨e x.1, x.2⟩)
    map_add' := fun x y => by
      have h : (⟨e (x + y).1, (x + y).2⟩ : J) = ⟨e x.1, x.2⟩ + ⟨e y.1, y.2⟩ :=
        Subtype.ext (map_add e x.1 y.1)
      rw [h, map_add, map_add]
    map_smul' := fun r x => by
      have h : (⟨e (r • x).1, (r • x).2⟩ : J) = (e r) • ⟨e x.1, x.2⟩ :=
        Subtype.ext (map_mul e r x.1)
      change e.symm (g ⟨e (r • x).1, (r • x).2⟩) = r * e.symm (g ⟨e x.1, x.2⟩)
      rw [h, g.map_smul, smul_eq_mul, map_mul, e.symm_apply_apply]
  }
  obtain ⟨fR, hfR⟩ := hR I gR
  let a : S := e (fR 1)
  refine ⟨LinearMap.mulRight S a, fun s hs => ?_⟩
  change s * a = g ⟨s, hs⟩
  have h1 : e.symm s ∈ I := by
    change e (e.symm s) ∈ J
    simpa using hs
  have h2 := hfR (e.symm s) h1
  have h3 : fR (e.symm s) = e.symm s * fR 1 := by
    simpa [smul_eq_mul, mul_one] using fR.map_smul (e.symm s) (1 : R)
  have h4 : e.symm s * fR 1 = e.symm (g ⟨s, hs⟩) := by
    rw [← h3, h2]
    change e.symm (g ⟨e (e.symm s), _⟩) = e.symm (g ⟨s, hs⟩)
    rw [show (⟨e (e.symm s), h1⟩ : J) = ⟨s, hs⟩ from Subtype.ext (e.apply_symm_apply s)]
  calc s * a = e (e.symm s) * e (fR 1) := by rw [e.apply_symm_apply]
    _ = e (e.symm s * fR 1) := (map_mul e _ _).symm
    _ = e (e.symm (g ⟨s, hs⟩)) := by rw [h4]
    _ = g ⟨s, hs⟩ := e.apply_symm_apply _

private lemma isGorensteinLocalRing_of_ringEquiv_A5 {R : Type} [CommRing R] (e : A5 k ≃+* R) :
    IsGorensteinLocalRing R := by
  haveI : IsLocalRing R := isLocalRing_of_ringEquiv e
  haveI : IsNoetherianRing R := isNoetherianRing_of_ringEquiv (A5 k) e
  have hbaer : Module.Baer R R := baer_of_ringEquiv e a5_baer
  haveI : Module.Injective R R := hbaer.injective
  haveI : CategoryTheory.Injective (of.{0} R R) := Module.injective_object_of_injective_module R R
  refine { injDim_le_infity := ⟨1, fun i hi => ?_⟩ }
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact ⟨fun x y => by rw [Abelian.Ext.eq_zero_of_injective x, Abelian.Ext.eq_zero_of_injective y]⟩

private lemma isGorensteinRing_of_ringEquiv_A5 {R : Type} [CommRing R] (e : R ≃+* A5 k) :
    IsGorensteinRing R := by
  haveI : IsLocalRing R := isLocalRing_of_ringEquiv e.symm
  haveI : IsNoetherianRing R := isNoetherianRing_of_ringEquiv (A5 k) e.symm
  refine { localization_maximal_isGorensteinLocalRing := fun m hm => ?_ }
  have hm_eq : m = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hm
  have hunit : m.primeCompl ≤ IsUnit.submonoid R := by
    intro x hx
    change IsUnit x
    rw [← IsLocalRing.not_mem_maximalIdeal, ← hm_eq]
    exact hx
  let eloc : R ≃+* Localization.AtPrime m :=
    (IsLocalization.atUnits R m.primeCompl (S := Localization.AtPrime m) hunit).toRingEquiv
  exact isGorensteinLocalRing_of_ringEquiv_A5 (e.symm.trans eloc)

end RingInst

end FATE53

/--
Let \( k \) be a field, and set \( A = k[X, Y, Z]/(X^2 - Y^2, Y^2 - Z^2, XY, YZ, ZX) \).
Show that \( A \) is Gorenstein.-/
theorem isGorensteinRing_quot_x2_sub_y2_y2_sub_z2_xy_yz_zx (k : Type) [Field k] :
    IsGorensteinRing <| MvPolynomial (Fin 3) k ⧸ Ideal.span ({(X 0)^ 2 - (X 1)^2, (X 1)^2 - (X 2)^2,
    (X 0) * (X 1), (X 1) * (X 2), (X 2) * (X 0)} : Set (MvPolynomial (Fin 3) k)) :=
  FATE53.isGorensteinRing_of_ringEquiv_A5 (FATE53.quotEquivA5 k)
